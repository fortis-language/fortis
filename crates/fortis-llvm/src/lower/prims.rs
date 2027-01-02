//! Standard-library primitives over the runtime exports.

use fortis_diagnostics::Span;
use fortis_graph::{Reg, Ty, UNPLACED};
use fortis_trap::Reason;

use super::body::Body;
use super::fun::{I64, i64v, null, yes};
use super::glue::{header, show_text};
use super::types::{Val, plain};
use crate::Error;
use crate::writer::{AtomicOp, Binary, Cast, IntPred, LlvmTy, Ordering, Value};

const I32: LlvmTy = LlvmTy::Int(32);

impl Body<'_, '_> {
    pub fn primitive(&mut self, name: &str, args: &[Reg], span: Span) -> Result<(Ty, Val), Error> {
        let known = fortis_graph::primitive(name).ok_or_else(|| Error::new(format!("no primitive {name}")))?;
        let mut vals = Vec::new();
        for (reg, ty) in args.iter().zip((known.params)()) {
            // A borrowed text is read as its handle; no primitive keeps an argument.
            let val = self.value(*reg, plain(&ty))?;
            let Val::One(v) = val else { return Err(Error::new(format!("argument of {name} is not a scalar"))) };
            vals.push(v);
        }
        let result = (known.result)();
        let end = |body: &Self, reason| body.cause(span, reason);
        let val = match name {
            "fortis_print" => {
                show_text(&mut self.f, &null(), &vals[0]);
                self.cx.put(&mut self.f, &null(), "\n");
                Val::none()
            }
            "fortis_write" => {
                show_text(&mut self.f, &null(), &vals[0]);
                Val::none()
            }
            "fortis_print_error" | "fortis_write_error" => {
                use fortis_trap::line::Kind;
                let kind = Value::int(
                    32,
                    if name == "fortis_print_error" {
                        Kind::Print as i32
                    } else {
                        Kind::Write as i32
                    },
                );
                self.line_out(&kind, &null(), &vals[0]);
                Val::none()
            }
            "fortis_debug" => {
                use fortis_trap::line::Kind;
                let table = self.f.load(LlvmTy::Ptr, &vals[0]);
                let place_at = self.f.at(&table, 8);
                let place = self.f.load(LlvmTy::Ptr, &place_at);
                let kind = Value::int(32, Kind::Debug as i32);
                self.line_out(&kind, &place, &vals[0]);
                Val::none()
            }
            "fortis_log" => {
                use fortis_trap::line::Kind;
                let level = self.f.cast(Cast::Trunc, &vals[0], I32);
                let kind = self.f.bin(
                    Binary::Add,
                    &level,
                    &Value::int(32, Kind::Error as i32),
                );
                self.line_out(&kind, &null(), &vals[1]);
                Val::none()
            }
            "fortis_read_line" => {
                let why = self.f.slot(4);
                let text = self.f.call(LlvmTy::Ptr, "@fortis_read_line", &[vals[0].clone(), why.clone()]);
                let none = self.f.is_null(&text);
                let some = self.f.not(&none);
                self.twice(&result, &some, &text, &why, span)?
            }
            "fortis_stdin_char" => {
                let why = self.f.slot(4);
                let c = self.f.call(I32, "@fortis_read_char", std::slice::from_ref(&why));
                let some = self.f.icmp(IntPred::Ne, &c, &Value::int(32, -1));
                self.twice(&result, &some, &c, &why, span)?
            }
            "fortis_stdin_byte" => {
                let b = self.f.call(I32, "@fortis_read_byte", &[]);
                let some = self.f.icmp(IntPred::Sge, &b, &Value::int(32, 0));
                let b = self.f.cast(Cast::Trunc, &b, LlvmTy::Int(8));
                self.answer(&result, &some, &b, &end(self, Reason::EndOfInput))?
            }
            "fortis_utf8_byte_len" => Val::One(self.f.call(I64, "@ft.text_len", &vals)),
            "fortis_utf8_byte_at" => {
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
            "fortis_utf8_char_at" => {
                let c = self.f.call(I32, "@fortis_utf8_char_at", &vals);
                let some = self.f.icmp(IntPred::Ne, &c, &Value::int(32, -1));
                self.answer(&result, &some, &c, &end(self, Reason::IndexOutOfBounds))?
            }
            "fortis_utf8_from_bytes" => {
                let (len, items) = header(&mut self.f, &vals[0]);
                let text = self.f.call(LlvmTy::Ptr, "@fortis_utf8_from_bytes", &[items, len]);
                let none = self.f.is_null(&text);
                let some = self.f.not(&none);
                self.answer(&result, &some, &text, &end(self, Reason::NotUtf8))?
            }
            "fortis_ieee_div_f64" => Val::One(self.f.bin(Binary::Fdiv, &vals[0], &vals[1])),
            "fortis_ieee_sqrt_f64" => Val::One(self.f.call(LlvmTy::F64, "@llvm.sqrt.f64", &vals)),
            "fortis_parse_f64" => {
                let out = self.f.slot(8);
                self.f.store(&i64v(0), &out);
                let code = self.f.call(I32, "@fortis_parse_f64", &[vals[0].clone(), out.clone()]);
                let some = self.f.icmp(IntPred::Eq, &code, &Value::int(32, 0));
                let number = self.f.load(LlvmTy::F64, &out);
                let cause = self.reason_cause(&code, span);
                self.answer(&result, &some, &number, &cause)?
            }
            "fortis_resource_bytes" => {
                let low = self.f.icmp(IntPred::Slt, &vals[0], &i64v(0));
                Val::One(self.f.pick(&low, &i64v(0), &vals[0]))
            }
            "fortis_pool_next_id" => {
                let next = Value::new(LlvmTy::Ptr, "@ft.pool_next");
                Val::One(self.f.w.atomicrmw(AtomicOp::Add, &next, &i64v(1), Ordering::Monotonic).into())
            }
            "fortis_stale_handle" => self.empty(&result, &end(self, Reason::StaleHandle))?,
            _ => return Err(Error::new(format!("primitive {name} is not lowered"))),
        };
        Ok((result, val))
    }

    /// Opens a line, shows `record` into it while it is kept, and closes it.
    fn line_out(
        &mut self,
        kind: &Value,
        place: &Value,
        record: &Value,
    ) {
        let line = self.line_slot();
        let opened = self.f.call(
            I32,
            "@fortis_line_open",
            &[line.clone(), kind.clone(), place.clone()],
        );
        let written = self.f.icmp(
            IntPred::Ne,
            &opened,
            &Value::int(32, 0),
        );
        self.f.when(&written, |f| {
            show_text(f, &line, record);
            f.call(
                LlvmTy::Void,
                "@fortis_line_close",
                &[line.clone()],
            );
        });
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
