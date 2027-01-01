//! Conversions: declared types, references, optional layers, and `to_*` methods.

use fortis_diagnostics::Span;
use fortis_graph::{IntWidth, Ty};
use fortis_trap::Reason;
use fortis_tree::Numeric;

use super::body::Body;
use super::fun::{I1, I64, yes};
use super::release;
use super::scalar::{Failure, float_bits, to_float};
use super::types::{Val, plain};
use crate::Error;
use crate::writer::{Binary, Cast, FloatPred, IntPred, LlvmTy, Value};

/// Types with one machine form; function contracts do not affect it.
pub(super) fn alike(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Fn(_), Ty::Fn(_)) => release::key(a) == release::key(b),
        (Ty::List(x), Ty::List(y)) => alike(x, y),
        (Ty::Optional(x, from), Ty::Optional(y, to)) => from == to && alike(x, y),
        (Ty::Span(x) | Ty::MutSpan(x), Ty::Span(y) | Ty::MutSpan(y)) => alike(x, y),
        (Ty::Ptr(x) | Ty::MutPtr(x), Ty::Ptr(y) | Ty::MutPtr(y)) => alike(x, y),
        (Ty::Ref(x) | Ty::MutRef(x), Ty::Ref(y) | Ty::MutRef(y)) => alike(x, y),
        (Ty::Map(k, v, a), Ty::Map(l, w, b)) => a == b && alike(k, l) && alike(v, w),
        (Ty::Data(n, x), Ty::Data(m, y)) => {
            n == m && x.len() == y.len() && x.iter().zip(y).all(|(x, y)| alike(x, y))
        }
        _ => a == b,
    }
}

fn numeric(ty: &Ty) -> Option<Numeric> {
    Some(match ty {
        Ty::Int(w) => Numeric::Int { bits: w.bits, signed: w.signed },
        Ty::Float(bits) => Numeric::Float(*bits),
        Ty::Decimal => Numeric::Decimal,
        _ => return None,
    })
}

impl Body<'_, '_> {
    /// Re-types a value the checker already accepted for `want`.
    pub fn coerce(&mut self, from: &Ty, val: Val, want: &Ty) -> Result<Val, Error> {
        if alike(from, want) {
            return Ok(val);
        }
        let refused = || Error::new(format!("no conversion from {} to {}", from.name(), want.name()));
        Ok(match (from, want) {
            (Ty::Ref(_) | Ty::MutRef(_), _) => {
                let (ty, val) = self.follow(from.clone(), val)?;
                self.coerce(&ty, val, want)?
            }
            (_, Ty::Ref(inner) | Ty::MutRef(inner)) => {
                let val = self.coerce(from, val, inner)?;
                let held = self.snapshot(&val, inner)?;
                Val::One(self.mem(&held, inner)?)
            }
            (_, Ty::Unit) => Val::none(),
            (Ty::Optional(..), Ty::Cause) => {
                let at = self.mem(&val, from)?;
                let at = self.f.at(&at, 1);
                Val::One(self.f.load(I64, &at))
            }
            (Ty::Optional(x, held), Ty::Optional(y, kept))
                if !(held.is_unnamed_only() && kept.is_unnamed_only())
                    && held.is_subset_of(kept)
                    && alike(x, y) =>
            {
                self.widen(from, &val, want)?
            }
            (Ty::Optional(_, held), Ty::Optional(_, kept))
                if !(held.is_unnamed_only() && kept.is_unnamed_only()) => return Err(refused()),
            (Ty::Optional(inner, _), Ty::Optional(to, _)) => {
                let at = self.mem(&val, from)?;
                let present = self.f.load(I1, &at);
                let payload = self.f.at(&at, 1);
                let cause = self.f.load(I64, &payload);
                self.maybe(want, &present, &cause, |body, out| {
                    let inside = body.read(inner, &payload)?;
                    let inside = body.coerce(inner, inside, to)?;
                    body.write(&inside, to, out)
                })?
            }
            (_, Ty::Optional(to, _)) => {
                let inside = self.coerce(from, val, to)?;
                let size = self.cx.types.size(want)?;
                let out = self.f.slot(size);
                self.f.zero(&out, size);
                self.f.store(&yes(), &out);
                let at = self.f.at(&out, 1);
                self.write(&inside, to, &at)?;
                Val::Mem(out)
            }
            (Ty::Int(a), Ty::Int(b)) => {
                let Val::One(v) = val else { return Err(refused()) };
                Val::One(match a.bits.cmp(&b.bits) {
                    std::cmp::Ordering::Less => {
                        self.f.cast(if a.signed { Cast::Sext } else { Cast::Zext }, &v, LlvmTy::Int(b.bits))
                    }
                    std::cmp::Ordering::Equal => v,
                    std::cmp::Ordering::Greater => self.f.cast(Cast::Trunc, &v, LlvmTy::Int(b.bits)),
                })
            }
            (Ty::Int(w), Ty::Float(bits)) => {
                let Val::One(v) = val else { return Err(refused()) };
                Val::One(if w.bits == 128 {
                    self.wide_float(&v, *bits)
                } else {
                    to_float(&mut self.f, &v, w.signed, *bits)
                })
            }
            (Ty::Int(w), Ty::Decimal) => {
                let Val::One(v) = val else { return Err(refused()) };
                let units = self.wide_int(&v, *w);
                let out = self.f.slot(20);
                self.decimal_from(&units, 0, &out);
                Val::Mem(out)
            }
            (Ty::Float(_), Ty::Float(bits)) => {
                let Val::One(v) = val else { return Err(refused()) };
                Val::One(if *bits == 32 {
                    self.f.cast(Cast::Fptrunc, &v, LlvmTy::F32)
                } else {
                    self.f.cast(Cast::Fpext, &v, LlvmTy::F64)
                })
            }
            _ => return Err(refused()),
        })
    }

    /// `x.to_i8()` and the rest: a plain value when the target holds every
    /// source value, `~T` otherwise.
    pub fn convert(&mut self, from: &Ty, val: &Val, to: Numeric, span: Span) -> Result<(Ty, Val), Error> {
        let target = match to {
            Numeric::Int { bits, signed } => Ty::Int(IntWidth { bits, signed }),
            Numeric::Float(bits) => Ty::Float(bits),
            Numeric::Decimal => Ty::Decimal,
        };
        let sure = numeric(from).is_some_and(|n| to.holds(n));
        if sure {
            let val = self.converted(from, val, &target, &Failure::Trap(span), true)?;
            return Ok((target, val));
        }
        let whole = Ty::optional(target.clone());
        let size = self.cx.types.size(&whole)?;
        let out = self.f.slot(size);
        self.f.zero(&out, size);
        let done = self.f.w.fresh_label();
        let on = Failure::Absent { span, out: out.clone(), done };
        let got = self.converted(from, val, &target, &on, false)?;
        let at = self.f.at(&out, 1);
        self.write(&got, &target, &at)?;
        self.f.store(&yes(), &out);
        self.f.w.br(done);
        self.f.w.block(done);
        Ok((whole, Val::Mem(out)))
    }

    fn converted(&mut self, from: &Ty, val: &Val, to: &Ty, on: &Failure, sure: bool) -> Result<Val, Error> {
        Ok(match (from, to) {
            (Ty::Int(_), Ty::Float(_) | Ty::Decimal) => {
                self.coerce(from, val.clone(), to)?
            }
            (_, Ty::Int(w)) => {
                let wide = self.whole_part(from, val, on)?;
                if !sure && w.bits < 128 {
                    let low = self.f.icmp(IntPred::Slt, &wide, &Value::int(128, w.min()));
                    let high = self.f.icmp(IntPred::Sgt, &wide, &Value::int(128, w.max()));
                    let bad = self.f.bin(Binary::Or, &low, &high);
                    self.check(&bad, Reason::ArithmeticOverflow, on)?;
                }
                Val::One(if w.bits == 128 { wide } else { self.f.cast(Cast::Trunc, &wide, LlvmTy::Int(w.bits)) })
            }
            (_, Ty::Float(bits)) => {
                let v = self.as_double(from, val, *bits)?;
                if *bits == 64 {
                    return Ok(Val::One(v));
                }
                let short = self.f.cast(Cast::Fptrunc, &v, LlvmTy::F32);
                if !sure {
                    let inf = |ty: LlvmTy, n: f64| Value::new(ty, float_bits(n));
                    let mut lost = None;
                    for n in [f64::INFINITY, f64::NEG_INFINITY] {
                        let now = self.f.fcmp(FloatPred::Oeq, &short, &inf(LlvmTy::F32, n));
                        let was = self.f.fcmp(FloatPred::Oeq, &v, &inf(LlvmTy::F64, n));
                        let was_not = self.f.not(&was);
                        let bad = self.f.bin(Binary::And, &now, &was_not);
                        lost = Some(match lost {
                            Some(l) => self.f.bin(Binary::Or, &l, &bad),
                            None => bad,
                        });
                    }
                    if let Some(bad) = lost {
                        self.check(&bad, Reason::ArithmeticOverflow, on)?;
                    }
                }
                Val::One(short)
            }
            _ => self.coerce(from, val.clone(), to)?,
        })
    }

    /// Integer part as `i128`. NaN and magnitudes from 2^127 up have none.
    fn whole_part(&mut self, from: &Ty, val: &Val, on: &Failure) -> Result<Value, Error> {
        match (from, val) {
            (Ty::Int(w), Val::One(v)) => Ok(self.wide_int(v, *w)),
            (Ty::Float(bits), Val::One(v)) => {
                let v = if *bits == 32 { self.f.cast(Cast::Fpext, v, LlvmTy::F64) } else { v.clone() };
                let edge = 2f64.powi(127);
                let low = self.f.fcmp(FloatPred::Oge, &v, &Value::new(LlvmTy::F64, float_bits(-edge)));
                let high = self.f.fcmp(FloatPred::Olt, &v, &Value::new(LlvmTy::F64, float_bits(edge)));
                let fits = self.f.bin(Binary::And, &low, &high);
                let bad = self.f.not(&fits);
                self.check(&bad, Reason::ArithmeticOverflow, on)?;
                Ok(self.float_units(&v))
            }
            (Ty::Decimal, Val::Mem(at)) => {
                let units = self.f.load(LlvmTy::Int(128), at);
                let factor = self.decimal_factor(at);
                let pair = LlvmTy::Struct(vec![LlvmTy::Int(128), LlvmTy::Int(128)]);
                let both = self.f.call(pair, "@ft.sdivrem", &[units, factor]);
                Ok(self.f.part(&both, 0, LlvmTy::Int(128)))
            }
            _ => Err(Error::new(format!("{} is not a number", from.name()))),
        }
    }

    /// Truncates an in-range `f64` by shifting its mantissa, since the MSVC
    /// runtime has no 128-bit conversion.
    fn float_units(&mut self, v: &Value) -> Value {
        self.f.call(LlvmTy::Int(128), "@ft.float_units", std::slice::from_ref(v))
    }

    fn decimal_factor(&mut self, at: &Value) -> Value {
        let place = self.f.at(at, 16);
        let scale = self.f.load(LlvmTy::Int(8), &place);
        let scale = self.f.cast(Cast::Zext, &scale, LlvmTy::Int(32));
        let pair = self.f.call(LlvmTy::Struct(vec![LlvmTy::Int(128), I1]), "@ft.pow10", &[scale]);
        self.f.part(&pair, 0, LlvmTy::Int(128))
    }

    fn as_double(&mut self, from: &Ty, val: &Val, bits: u32) -> Result<Value, Error> {
        match (from, val) {
            (Ty::Float(32), Val::One(v)) => Ok(self.f.cast(Cast::Fpext, v, LlvmTy::F64)),
            (Ty::Float(_), Val::One(v)) => Ok(v.clone()),
            (Ty::Decimal, Val::Mem(at)) => Ok(self.decimal_as_float(at, bits)),
            _ => Err(Error::new(format!("{} is not a number", plain(from).name()))),
        }
    }

    /// Exact decimal to float through the runtime's single rounding step.
    fn decimal_as_float(&mut self, at: &Value, bits: u32) -> Value {
        let units = self.f.load(LlvmTy::Int(128), at);
        let lo = self.f.cast(Cast::Trunc, &units, LlvmTy::Int(64));
        let top = self.f.bin(Binary::Lshr, &units, &Value::int(128, 64));
        let hi = self.f.cast(Cast::Trunc, &top, LlvmTy::Int(64));
        let place = self.f.at(at, 16);
        let scale = self.f.load(LlvmTy::Int(8), &place);
        let scale = self.f.cast(Cast::Zext, &scale, LlvmTy::Int(32));
        self.f.call(
            LlvmTy::F64,
            "@fortis_decimal_to_f64",
            &[lo, hi, scale, Value::int(32, bits)],
        )
    }
}
