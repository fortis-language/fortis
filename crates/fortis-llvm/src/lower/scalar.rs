//! Checked integer and floating-point arithmetic, bits, and comparisons.

use fortis_diagnostics::Span;
use fortis_graph::{IntWidth, Op, Reg, Ty};
use fortis_trap::Reason;
use fortis_tree::{BinOp, UnOp};

use super::body::Body;
use super::fun::{Fun, I1, I64, i64v, no, yes};
use super::types::Val;
use crate::writer::{Binary, Cast, FloatPred, IntPred, Label, LlvmTy, Value};
use crate::{Error, Target};

/// What a failed operation does: stop the program, or leave with an absence.
pub(super) enum Failure {
    Trap(Span),
    Absent { span: Span, out: Value, done: Label },
    /// Stop with an internal error: the checker recorded no such failure.
    Unplaced,
}

pub(super) fn comparison(op: BinOp, signed: bool) -> Option<IntPred> {
    use BinOp::*;
    Some(match (op, signed) {
        (Eq, _) => IntPred::Eq, (Ne, _) => IntPred::Ne,
        (Lt, true) => IntPred::Slt, (Lt, false) => IntPred::Ult,
        (Le, true) => IntPred::Sle, (Le, false) => IntPred::Ule,
        (Gt, true) => IntPred::Sgt, (Gt, false) => IntPred::Ugt,
        (Ge, true) => IntPred::Sge, (Ge, false) => IntPred::Uge,
        _ => return None,
    })
}

pub(super) fn float_bits(value: f64) -> String {
    format!("0x{:016X}", value.to_bits())
}

fn finite(f: &mut Fun, value: &Value, bits: u32) -> Value {
    let inf = if bits == 32 { 0x7f80_0000u64 } else { 0x7ff0_0000_0000_0000 };
    let mask = (1u64 << (bits - 1)) - 1;
    let raw = f.cast(Cast::Bitcast, value, LlvmTy::Int(bits));
    let magnitude = f.bin(Binary::And, &raw, &Value::int(bits, mask));
    f.icmp(IntPred::Ult, &magnitude, &Value::int(bits, inf))
}

/// Converts through `f64`, as the VM does even for an `f32` operand.
pub(super) fn to_float(f: &mut Fun, value: &Value, signed: bool, bits: u32) -> Value {
    let wide = f.cast(if signed { Cast::Sitofp } else { Cast::Uitofp }, value, LlvmTy::F64);
    if bits == 32 { f.cast(Cast::Fptrunc, &wide, LlvmTy::F32) } else { wide }
}

impl Body<'_, '_> {
    /// Routes a failed check according to `on`.
    pub fn check(&mut self, bad: &Value, reason: Reason, on: &Failure) -> Result<(), Error> {
        match on {
            Failure::Trap(span) => self.guard(bad, *span, reason),
            Failure::Unplaced => {
                self.f.trap_when(bad, &Value::int(32, fortis_graph::UNPLACED), &i64v(0), &i64v(0));
                Ok(())
            }
            Failure::Absent { span, out, done } => {
                let cause = self.cause(*span, reason);
                let (lost, next) = (self.f.w.fresh_label(), self.f.w.fresh_label());
                self.f.w.branch(bad, lost, next);
                self.f.w.block(lost);
                let at = self.f.at(out, 1);
                self.f.store(&cause, &at);
                self.f.w.br(*done);
                self.f.w.block(next);
                Ok(())
            }
        }
    }

    pub fn unary(&mut self, op: UnOp, reg: Reg, span: Span) -> Result<(Ty, Val), Error> {
        match op {
            UnOp::Addr | UnOp::AddrMut => {
                let (ty, val) = self.raw(reg)?;
                let inner = super::types::plain(&ty).clone();
                if let Ty::Cell(name) = &inner {
                    let val = self.follow(ty.clone(), val)?.1;
                    return Ok((Ty::Addr(name.clone()), val));
                }
                let at = if matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) {
                    val
                } else {
                    match self.place(reg)? {
                        Some(place) => Val::One(place.at),
                        None => Val::One(self.mem(&val, &inner)?),
                    }
                };
                let ty = if op == UnOp::Addr { Ty::Ptr(Box::new(inner)) } else { Ty::MutPtr(Box::new(inner)) };
                Ok((ty, at))
            }
            UnOp::Deref => {
                let (ty, val) = self.plain(reg)?;
                let (Ty::Ptr(inner) | Ty::MutPtr(inner), Val::One(at)) = (&ty, &val) else {
                    return Ok((ty, val));
                };
                let val = self.read(inner, at)?;
                Ok(((**inner).clone(), self.snapshot(&val, inner)?))
            }
            UnOp::Not => {
                let v = self.scalar(reg, &Ty::Bool)?;
                Ok((Ty::Bool, Val::One(self.f.not(&v))))
            }
            UnOp::Neg => {
                let (ty, val) = self.plain(reg)?;
                let out = self.negate(&ty, &val, &Failure::Trap(span))?;
                Ok((ty, out))
            }
        }
    }

    pub fn negate(&mut self, ty: &Ty, val: &Val, on: &Failure) -> Result<Val, Error> {
        match (ty, val) {
            (Ty::Int(w), Val::One(v)) => Ok(Val::One(self.overflowing("sub", *w, &Value::int(w.bits, 0), v, on)?)),
            (Ty::Float(_), Val::One(v)) => {
                Ok(Val::One(self.f.w.assign(v.ty.clone(), format_args!("fneg {v}")).into()))
            }
            (Ty::Decimal, Val::Mem(at)) => {
                let zero = self.decimal(0, 0);
                self.decimal_op("@ft.dec_sub", &zero, at, on)
            }
            _ => Err(Error::new(format!("cannot negate {}", ty.name()))),
        }
    }

    pub fn binary(&mut self, op: BinOp, left: Reg, right: Reg, span: Span, nonzero: bool) -> Result<(Ty, Val), Error> {
        let (lt, a) = self.plain(left)?;
        let (rt, b) = self.plain(right)?;
        let (ty, a, b) = self.balance(lt, a, rt, b)?;
        if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
            return Ok((Ty::Bool, Val::One(self.compare(op, &ty, &a, &b, span)?)));
        }
        let on = if op == BinOp::Add && self.counts(left, right, span) {
            Failure::Unplaced
        } else {
            Failure::Trap(span)
        };
        let out = self.arith(op, &ty, &a, &b, &on, nonzero)?;
        Ok((ty, out))
    }

    /// `n + 1` that lowering adds to count the steps of a walk. It never passes
    /// the number of elements, so the checker records no overflow for it.
    fn counts(&self, left: Reg, right: Reg, span: Span) -> bool {
        self.cx.unit.sites.index_of(span, Reason::ArithmeticOverflow).is_none()
            && matches!(self.op_of(left), Some(Op::Load { .. }))
            && matches!(self.op_of(right), Some(Op::Const(one)) if one == "1")
    }

    /// Brings mixed operands to one type: decimal and float absorb integers.
    pub fn balance(&mut self, lt: Ty, a: Val, rt: Ty, b: Val) -> Result<(Ty, Val, Val), Error> {
        if lt == rt {
            return Ok((lt, a, b));
        }
        Ok(match (&lt, &rt) {
            (Ty::Int(_), Ty::Decimal | Ty::Float(_)) => {
                let a = self.coerce(&lt, a, &rt)?;
                (rt, a, b)
            }
            _ => {
                let b = self.coerce(&rt, b, &lt)?;
                (lt, a, b)
            }
        })
    }

    pub fn compare(&mut self, op: BinOp, ty: &Ty, a: &Val, b: &Val, span: Span) -> Result<Value, Error> {
        if let (Val::One(x), Val::One(y)) = (a, b) {
            let signed = matches!(ty, Ty::Int(w) if w.signed);
            match ty {
                Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Resource => {
                    if let Some(pred) = comparison(op, signed) {
                        return Ok(self.f.icmp(pred, x, y));
                    }
                }
                Ty::Float(_) => {
                    let (pred, x, y) = match op {
                        BinOp::Eq | BinOp::Ne => (FloatPred::Oeq, x, y),
                        BinOp::Lt => (FloatPred::Olt, x, y),
                        BinOp::Le => (FloatPred::Oge, y, x),
                        BinOp::Gt => (FloatPred::Ogt, x, y),
                        _ => (FloatPred::Oge, x, y),
                    };
                    let out = self.f.fcmp(pred, x, y);
                    return Ok(if op == BinOp::Ne { self.f.not(&out) } else { out });
                }
                Ty::Str if !matches!(op, BinOp::Eq | BinOp::Ne) => {
                    let sign = self.f.call(LlvmTy::Int(32), "@ft.text_cmp", &[x.clone(), y.clone()]);
                    let pred = comparison(op, true).unwrap_or(IntPred::Eq);
                    return Ok(self.f.icmp(pred, &sign, &Value::int(32, 0)));
                }
                _ => {}
            }
        }
        if matches!(ty, Ty::Decimal) {
            let (x, y) = (self.mem(a, ty)?, self.mem(b, ty)?);
            let pair = LlvmTy::Struct(vec![LlvmTy::Int(32), I1]);
            let both = self.f.call(pair, "@ft.dec_cmp", &[x, y]);
            let bad = self.f.part(&both, 1, I1);
            self.guard(&bad, span, Reason::ArithmeticOverflow)?;
            let sign = self.f.part(&both, 0, LlvmTy::Int(32));
            let pred = comparison(op, true).unwrap_or(IntPred::Eq);
            return Ok(self.f.icmp(pred, &sign, &Value::int(32, 0)));
        }
        if !matches!(op, BinOp::Eq | BinOp::Ne) {
            return Ok(no());
        }
        let (x, y) = (self.mem(a, ty)?, self.mem(b, ty)?);
        let site = self.site_value(span, Reason::ArithmeticOverflow);
        let same = self.cx.eq_at(&mut self.f, ty, &x, &y, &site)?;
        Ok(if op == BinOp::Ne { self.f.not(&same) } else { same })
    }

    pub fn arith(&mut self, op: BinOp, ty: &Ty, a: &Val, b: &Val, on: &Failure, nonzero: bool) -> Result<Val, Error> {
        match (ty, a, b) {
            (Ty::Int(w), Val::One(a), Val::One(b)) => Ok(Val::One(self.integer(op, *w, a, b, on, nonzero)?)),
            (Ty::Float(bits), Val::One(a), Val::One(b)) => Ok(Val::One(self.floating(op, *bits, a, b, on)?)),
            (Ty::Decimal, Val::Mem(a), Val::Mem(b)) => self.decimal_arith(op, a, b, on),
            (Ty::Bool, Val::One(a), Val::One(b)) => {
                let op = if op == BinOp::And { Binary::And } else { Binary::Or };
                Ok(Val::One(self.f.bin(op, a, b)))
            }
            (Ty::Str, Val::One(a), Val::One(b)) if op == BinOp::Add => {
                Ok(Val::One(self.f.call(LlvmTy::Ptr, "@ft.text_concat", &[a.clone(), b.clone()])))
            }
            _ => Err(Error::new(format!("no operation {op:?} on {}", ty.name()))),
        }
    }

    fn overflowing(&mut self, op: &str, w: IntWidth, a: &Value, b: &Value, on: &Failure) -> Result<Value, Error> {
        let prefix = if w.signed { 's' } else { 'u' };
        let symbol = format!("@llvm.{prefix}{op}.with.overflow.i{}", w.bits);
        let ty = LlvmTy::Int(w.bits);
        let pair = LlvmTy::Struct(vec![ty.clone(), I1]);
        let pair = self.f.call(pair, &symbol, &[a.clone(), b.clone()]);
        let bad = self.f.part(&pair, 1, I1);
        self.check(&bad, Reason::ArithmeticOverflow, on)?;
        Ok(self.f.part(&pair, 0, ty))
    }

    fn integer(&mut self, op: BinOp, w: IntWidth, a: &Value, b: &Value, on: &Failure, nonzero: bool) -> Result<Value, Error> {
        use BinOp::*;
        let (bits, signed) = (w.bits, w.signed);
        let mut b = b.clone();
        let lowered = match op {
            Add => return self.overflowing("add", w, a, &b, on),
            Sub => return self.overflowing("sub", w, a, &b, on),
            Mul => return self.overflowing("mul", w, a, &b, on),
            Div | Rem => {
                if !nonzero {
                    let zero = self.f.icmp(IntPred::Eq, &b, &Value::int(bits, 0));
                    self.check(&zero, Reason::DivisionByZero, on)?;
                }
                if signed {
                    let minus_one = self.f.icmp(IntPred::Eq, &b, &Value::int(bits, -1));
                    if op == Div {
                        let min = self.f.icmp(IntPred::Eq, a, &Value::int(bits, w.min()));
                        let bad = self.f.bin(Binary::And, &minus_one, &min);
                        self.check(&bad, Reason::ArithmeticOverflow, on)?;
                    } else {
                        // Every remainder with divisor -1 is zero, including MIN % -1.
                        b = self.f.pick(&minus_one, &Value::int(bits, 1), &b);
                    }
                }
                if bits == 128 && self.cx.target == Target::WindowsMsvc {
                    let pair = LlvmTy::Struct(vec![LlvmTy::Int(128), LlvmTy::Int(128)]);
                    let pair = self.f.call(pair, "@ft.sdivrem", &[a.clone(), b]);
                    return Ok(self.f.part(&pair, u32::from(op == Rem), LlvmTy::Int(128)));
                }
                match (op, signed) {
                    (Div, true) => Binary::Sdiv,
                    (Div, false) => Binary::Udiv,
                    (Rem, true) => Binary::Srem,
                    _ => Binary::Urem,
                }
            }
            Shl | Shr => {
                let bad = self.f.icmp(IntPred::Uge, &b, &Value::int(bits, bits));
                self.check(&bad, Reason::ArithmeticOverflow, on)?;
                let right = if signed { Binary::Ashr } else { Binary::Lshr };
                if op == Shr {
                    right
                } else {
                    let shifted = self.f.bin(Binary::Shl, a, &b);
                    let restored = self.f.bin(right, &shifted, &b);
                    let bad = self.f.icmp(IntPred::Ne, &restored, a);
                    self.check(&bad, Reason::ArithmeticOverflow, on)?;
                    return Ok(shifted);
                }
            }
            BitAnd => Binary::And,
            BitOr => Binary::Or,
            BitXor => Binary::Xor,
            _ => return Err(Error::new(format!("no integer operation {op:?}"))),
        };
        Ok(self.f.bin(lowered, a, &b))
    }

    fn floating(&mut self, op: BinOp, bits: u32, a: &Value, b: &Value, on: &Failure) -> Result<Value, Error> {
        use BinOp::*;
        if matches!(op, Div | Rem) {
            let zero = Value::new(b.ty.clone(), float_bits(0.0));
            let bad = self.f.fcmp(FloatPred::Oeq, b, &zero);
            self.check(&bad, Reason::DivisionByZero, on)?;
        }
        let lowered = match op {
            Add => Binary::Fadd, Sub => Binary::Fsub, Mul => Binary::Fmul,
            Div => Binary::Fdiv, Rem => Binary::Frem,
            _ => return Err(Error::new(format!("no floating-point operation {op:?}"))),
        };
        let f = &mut self.f;
        let result = if bits == 32 {
            let (x, y) = (f.cast(Cast::Fpext, a, LlvmTy::F64), f.cast(Cast::Fpext, b, LlvmTy::F64));
            let wide = f.bin(lowered, &x, &y);
            f.cast(Cast::Fptrunc, &wide, LlvmTy::F32)
        } else {
            f.bin(lowered, a, b)
        };
        if op != Rem {
            let (x, y, r) = (finite(f, a, bits), finite(f, b, bits), finite(f, &result, bits));
            let failed = f.not(&r);
            let inputs = f.bin(Binary::And, &x, &y);
            let bad = f.bin(Binary::And, &inputs, &failed);
            self.check(&bad, Reason::ArithmeticOverflow, on)?;
        }
        Ok(result)
    }

    /// `add`, `div`, `neg` and the rest answer `~T` instead of stopping.
    pub fn arith_method(&mut self, ty: Ty, val: Val, name: &str, args: &[Reg], span: Span) -> Result<(Ty, Val), Error> {
        let op = BinOp::from_method(name);
        let (ty, a, b) = match (op, args) {
            (Some(_), [arg]) => {
                let (rt, b) = self.plain(*arg)?;
                self.balance(ty, val, rt, b)?
            }
            (None, []) if name == "neg" => (ty, val.clone(), val),
            _ => return Err(Error::new(format!("unknown method {name} on {}", ty.name()))),
        };
        let whole = Ty::Optional(Box::new(ty.clone()));
        let size = self.cx.types.size(&whole)?;
        let out = self.f.slot(size);
        self.f.zero(&out, size);
        let done = self.f.w.fresh_label();
        let on = Failure::Absent { span, out: out.clone(), done };
        let got = match op {
            Some(op) => self.arith(op, &ty, &a, &b, &on, false)?,
            None => self.negate(&ty, &a, &on)?,
        };
        let at = self.f.at(&out, 1);
        self.write(&got, &ty, &at)?;
        self.f.store(&yes(), &out);
        self.f.w.br(done);
        self.f.w.block(done);
        Ok((whole, Val::Mem(out)))
    }

    pub fn wide_int(&mut self, v: &Value, w: IntWidth) -> Value {
        if w.bits == 128 {
            return v.clone();
        }
        self.f.cast(if w.signed { Cast::Sext } else { Cast::Zext }, v, LlvmTy::Int(128))
    }

    /// Exact `i128` to `f64` the way the VM rounds it.
    pub fn wide_float(&mut self, v: &Value) -> Value {
        let f = &mut self.f;
        let short = f.cast(Cast::Trunc, v, I64);
        let back = f.cast(Cast::Sext, &short, LlvmTy::Int(128));
        let small = f.icmp(IntPred::Eq, &back, v);
        let near = f.cast(Cast::Sitofp, &short, LlvmTy::F64);
        let top = f.bin(Binary::Ashr, v, &Value::int(128, 64));
        let top = f.cast(Cast::Trunc, &top, I64);
        let high = f.cast(Cast::Sitofp, &top, LlvmTy::F64);
        let low = f.cast(Cast::Uitofp, &short, LlvmTy::F64);
        let scale = Value::new(LlvmTy::F64, float_bits(2f64.powi(64)));
        let high = f.bin(Binary::Fmul, &high, &scale);
        let far = f.bin(Binary::Fadd, &high, &low);
        f.pick(&small, &near, &far)
    }
}
