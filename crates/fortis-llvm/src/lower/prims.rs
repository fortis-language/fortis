//! Standard-library primitives over the runtime exports.

use fortis_diagnostics::Span;
use fortis_graph::{Reg, Ty, UNPLACED};
use fortis_trap::Reason;

use super::body::Body;
use super::fun::{I64, i64v, yes};
use super::glue::header;
use super::types::{Val, plain};
use crate::Error;
use crate::writer::{AtomicOp, Binary, Cast, IntPred, LlvmTy, Ordering, Value};

const I32: LlvmTy = LlvmTy::Int(32);

impl Body<'_, '_> {
    pub fn primitive(&mut self, name: &str, args: &[Reg], span: Span) -> Result<(Ty, Val), Error> {
        let known = fortis_graph::primitive(name).ok_or_else(|| Error::new(format!("no primitive {name}")))?;
        let mut vals = Vec::new();
        for (reg, ty) in args.iter().zip((known.params)()) {
            let ty = ty.ok_or_else(|| Error::new(format!("primitive {name} has an open parameter")))?;
            // A borrowed text is read as its handle; no primitive keeps an argument.
            let val = self.value(*reg, plain(&ty))?;
            let Val::One(v) = val else { return Err(Error::new(format!("argument of {name} is not a scalar"))) };
            vals.push(v);
        }
        let result = (known.result)();
        let end = |body: &Self, reason| body.cause(span, reason);
        let val = match name {
            "read_line" => {
                let why = self.f.slot(4);
                let text = self.f.call(LlvmTy::Ptr, "@fortis_read_line", &[vals[0].clone(), why.clone()]);
                let none = self.f.is_null(&text);
                let some = self.f.not(&none);
                self.twice(&result, &some, &text, &why, span)?
            }
            "stdin_char" => {
                let why = self.f.slot(4);
                let c = self.f.call(I32, "@fortis_read_char", std::slice::from_ref(&why));
                let some = self.f.icmp(IntPred::Ne, &c, &Value::int(32, -1));
                self.twice(&result, &some, &c, &why, span)?
            }
            "stdin_byte" => {
                let b = self.f.call(I32, "@fortis_read_byte", &[]);
                let some = self.f.icmp(IntPred::Sge, &b, &Value::int(32, 0));
                let b = self.f.cast(Cast::Trunc, &b, LlvmTy::Int(8));
                self.answer(&result, &some, &b, &end(self, Reason::EndOfInput))?
            }
            "utf8_byte_len" => Val::One(self.f.call(I64, "@ft.text_len", &vals)),
            "utf8_byte_at" => {
                let len = self.f.call(I64, "@ft.text_len", &vals[..1]);
                let some = self.f.icmp(IntPred::Ult, &vals[1], &len);
                let cause = end(self, Reason::IndexOutOfBounds);
                self.maybe(&result, &some, &cause, |body, dest| {
                    let raw = body.f.call(LlvmTy::Ptr, "@ft.raw", &vals[..1]);
                    let from = body.f.at(&raw, 8);
                    let at = body.f.idx(&from, &vals[1]);
                    let byte = body.f.load(LlvmTy::Int(8), &at);
                    body.f.store(&byte, dest);
                    Ok(())
                })?
            }
            "utf8_char_at" => {
                let c = self.f.call(I32, "@fortis_utf8_char_at", &vals);
                let some = self.f.icmp(IntPred::Ne, &c, &Value::int(32, -1));
                self.answer(&result, &some, &c, &end(self, Reason::IndexOutOfBounds))?
            }
            "utf8_from_bytes" => {
                let (len, items) = header(&mut self.f, &vals[0]);
                let text = self.f.call(LlvmTy::Ptr, "@fortis_utf8_from_bytes", &[items, len]);
                let none = self.f.is_null(&text);
                let some = self.f.not(&none);
                self.answer(&result, &some, &text, &end(self, Reason::NotUtf8))?
            }
            "ieee_div_f64" => Val::One(self.f.bin(Binary::Fdiv, &vals[0], &vals[1])),
            "ieee_sqrt_f64" => Val::One(self.f.call(LlvmTy::F64, "@llvm.sqrt.f64", &vals)),
            "parse_f64" => {
                let out = self.f.slot(8);
                self.f.store(&i64v(0), &out);
                let code = self.f.call(I32, "@fortis_parse_f64", &[vals[0].clone(), out.clone()]);
                let some = self.f.icmp(IntPred::Eq, &code, &Value::int(32, 0));
                let number = self.f.load(LlvmTy::F64, &out);
                let cause = self.reason_cause(&code, span);
                self.answer(&result, &some, &number, &cause)?
            }
            "write_text" | "ewrite_text" => {
                let to = if name == "write_text" { "@fortis_write_text" } else { "@fortis_write_err" };
                self.f.call(LlvmTy::Void, to, &vals);
                Val::none()
            }
            "resource_bytes" => {
                let low = self.f.icmp(IntPred::Slt, &vals[0], &i64v(0));
                Val::One(self.f.pick(&low, &i64v(0), &vals[0]))
            }
            "pool_next_id" => {
                let next = Value::new(LlvmTy::Ptr, "@ft.pool_next");
                Val::One(self.f.w.atomicrmw(AtomicOp::Add, &next, &i64v(1), Ordering::Monotonic).into())
            }
            "stale_handle" => self.empty(&result, &end(self, Reason::StaleHandle))?,
            _ => return Err(Error::new(format!("primitive {name} is not lowered"))),
        };
        Ok((result, val))
    }

    fn answer(&mut self, ty: &Ty, present: &Value, value: &Value, cause: &Value) -> Result<Val, Error> {
        self.maybe(ty, present, cause, |body, out| {
            body.f.store(value, out);
            Ok(())
        })
    }

    /// `~(~T)`: the end of input empties the outer layer, a bad read the inner.
    fn twice(&mut self, ty: &Ty, present: &Value, value: &Value, why: &Value, span: Span) -> Result<Val, Error> {
        let size = self.cx.types.size(ty)?;
        let out = self.f.slot(size);
        self.f.zero(&out, size);
        let layer = self.f.at(&out, 1);
        let payload = self.f.at(&out, 2);
        self.f.when(present, |f| {
            f.store(&yes(), &out);
            f.store(&yes(), &layer);
            f.store(value, &payload);
        });
        let absent = self.f.not(present);
        let ended = Value::int(32, Reason::EndOfInput.code());
        let whole = self.cause(span, Reason::EndOfInput);
        let known = self.reasons_at(span);
        self.f.when(&absent, |f| {
            let code = f.load(I32, why);
            let over = f.icmp(IntPred::Eq, &code, &ended);
            let other = f.not(&over);
            f.when(&over, |f| f.store(&whole, &layer));
            f.when(&other, |f| {
                let cause = choose(f, &code, &known);
                f.store(&yes(), &out);
                f.store(&cause, &payload);
            });
        });
        Ok(Val::Mem(out))
    }

    fn reasons_at(&self, span: Span) -> Vec<(u16, Value)> {
        Reason::ALL.iter().filter(|r| self.cx.unit.sites.index_of(span, **r).is_some())
            .map(|r| (r.code(), self.cause(span, *r))).collect()
    }

    /// Cause for a reason code known only at run time.
    fn reason_cause(&mut self, code: &Value, span: Span) -> Value {
        let known = self.reasons_at(span);
        choose(&mut self.f, code, &known)
    }
}

fn choose(f: &mut super::fun::Fun, code: &Value, known: &[(u16, Value)]) -> Value {
    let wide = f.cast(Cast::Zext, code, I64);
    let shifted = f.bin(Binary::Shl, &wide, &i64v(48));
    let mut out = f.bin(
        Binary::Or,
        &shifted,
        &i64v((u64::from(UNPLACED) << 24) as i64),
    );
    for (reason, cause) in known {
        let same = f.icmp(IntPred::Eq, code, &Value::int(32, reason));
        out = f.pick(&same, cause, &out);
    }
    out
}
