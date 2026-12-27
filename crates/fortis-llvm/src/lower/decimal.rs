//! Exact decimals: 128-bit units with a scale of at most 28 places.

use fortis_graph::{Decimal, Ty};
use fortis_trap::Reason;
use fortis_tree::BinOp;

use super::body::Body;
use super::fun::I1;
use super::scalar::Failure;
use super::types::Val;
use crate::Error;
use crate::writer::{IntPred, LlvmTy, Value};

impl Body<'_, '_> {
    /// A decimal constant in memory.
    pub fn decimal(&mut self, units: i128, scale: u32) -> Value {
        let at = self.f.slot(20);
        self.decimal_from(&Value::int(128, units), scale, &at);
        at
    }

    pub fn decimal_from(&mut self, units: &Value, scale: u32, at: &Value) {
        self.f.call(LlvmTy::Void, "@ft.dec_put", &[at.clone(), units.clone(), Value::int(32, scale)]);
    }

    pub fn decimal_literal(&mut self, text: &str) -> Result<Value, Error> {
        let (units, scale) = Decimal::parse(text)
            .ok_or_else(|| Error::new(format!("invalid decimal literal {text}")))?.parts();
        Ok(self.decimal(units, scale))
    }

    /// Runs a helper that reports overflow by returning true.
    pub fn decimal_op(&mut self, name: &str, a: &Value, b: &Value, on: &Failure) -> Result<Val, Error> {
        let size = self.cx.types.size(&Ty::Decimal)?;
        let out = self.f.slot(size);
        let bad = self.f.call(I1, name, &[out.clone(), a.clone(), b.clone()]);
        self.check(&bad, Reason::ArithmeticOverflow, on)?;
        Ok(Val::Mem(out))
    }

    pub fn decimal_arith(&mut self, op: BinOp, a: &Value, b: &Value, on: &Failure) -> Result<Val, Error> {
        if matches!(op, BinOp::Div | BinOp::Rem) {
            let units = self.f.load(LlvmTy::Int(128), b);
            let zero = self.f.icmp(IntPred::Eq, &units, &Value::int(128, 0));
            self.check(&zero, Reason::DivisionByZero, on)?;
        }
        let name = match op {
            BinOp::Add => "@ft.dec_add",
            BinOp::Sub => "@ft.dec_sub",
            BinOp::Mul => "@ft.dec_mul",
            BinOp::Div => "@ft.dec_div",
            BinOp::Rem => "@ft.dec_rem",
            _ => return Err(Error::new(format!("no decimal operation {op:?}"))),
        };
        self.decimal_op(name, a, b, on)
    }
}
