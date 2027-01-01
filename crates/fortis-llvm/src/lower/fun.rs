//! Function-body text: stack slots, packed memory access, and structured control flow.

use crate::abi::CALL_DEPTH;
use crate::writer::{Binary, Cast, FloatPred, IntPred, Label, LlvmTy, LlvmWriter, Value};

/// One function under construction. Every slot lives in the entry block, so a
/// loop never grows the frame.
pub(super) struct Fun {
    pub w: LlvmWriter,
    slots: Vec<u32>,
    flags: Vec<usize>,
    pair: Option<Value>,
    start: Label,
}

impl Fun {
    /// Starts a body whose labels below `reserved` belong to the caller.
    pub fn new(reserved: u32) -> Self {
        let mut w = LlvmWriter::default();
        w.reserve_labels(reserved);
        let start = w.fresh_label();
        w.block(start);
        Self { w, slots: Vec::new(), flags: Vec::new(), pair: None, start }
    }

    pub fn finish(self, head: &str) -> String {
        let mut out = format!("define internal {head} {{\nentry:\n");
        for (i, size) in self.slots.iter().enumerate() {
            out.push_str(&format!("  %t{i} = alloca [{size} x i8], align 16\n"));
        }
        for i in &self.flags {
            out.push_str(&format!("  store i1 false, ptr %t{i}, align 1\n"));
        }
        out.push_str(&format!("  br label %{}\n", self.start));
        out.push_str(&self.w.finish());
        out.push_str("}\n\n");
        out
    }

    pub fn slot(&mut self, size: u32) -> Value {
        self.slots.push(size.max(1));
        Value::new(LlvmTy::Ptr, format!("%t{}", self.slots.len() - 1))
    }

    /// One-bit slot that is false on entry, whichever block uses it first.
    pub fn flag(&mut self) -> Value {
        self.flags.push(self.slots.len());
        self.slot(1)
    }

    pub fn at(&mut self, base: &Value, offset: u64) -> Value {
        if offset == 0 {
            return base.clone();
        }
        self.idx(base, &Value::int(64, offset))
    }

    pub fn idx(&mut self, base: &Value, by: &Value) -> Value {
        self.w.gep(&LlvmTy::Int(8), base, std::slice::from_ref(by)).into()
    }

    /// Packed fields have no natural alignment, so every access states `align 1`.
    pub fn load(&mut self, ty: LlvmTy, at: &Value) -> Value {
        if ty == LlvmTy::Void {
            return unit();
        }
        self.w.load(ty, at, 1).into()
    }

    pub fn store(&mut self, value: &Value, at: &Value) {
        if value.ty != LlvmTy::Void {
            self.w.store(value, at, 1);
        }
    }

    pub fn copy(&mut self, to: &Value, from: &Value, size: u32) {
        if size > 0 && to != from {
            self.copy_n(to, from, &Value::int(64, size));
        }
    }

    pub fn copy_n(&mut self, to: &Value, from: &Value, size: &Value) {
        self.call(LlvmTy::Void, "@llvm.memcpy.p0.p0.i64", &[to.clone(), from.clone(), size.clone(), no()]);
    }

    pub fn zero(&mut self, at: &Value, size: u32) {
        if size > 0 {
            self.zero_n(at, &Value::int(64, size));
        }
    }

    pub fn zero_n(&mut self, at: &Value, size: &Value) {
        self.call(LlvmTy::Void, "@llvm.memset.p0.i64", &[at.clone(), Value::int(8, 0), size.clone(), no()]);
    }

    pub fn call(&mut self, ty: LlvmTy, name: &str, args: &[Value]) -> Value {
        self.w.call(ty, name, args).map_or_else(unit, Value::from)
    }

    pub fn bin(&mut self, op: Binary, a: &Value, b: &Value) -> Value {
        self.w.binary(op, a, b).into()
    }

    pub fn cast(&mut self, op: Cast, a: &Value, to: LlvmTy) -> Value {
        self.w.cast(op, a, to).into()
    }

    pub fn icmp(&mut self, pred: IntPred, a: &Value, b: &Value) -> Value {
        self.w.icmp(pred, a, b).into()
    }

    pub fn fcmp(&mut self, pred: FloatPred, a: &Value, b: &Value) -> Value {
        self.w.fcmp(pred, a, b).into()
    }

    pub fn pick(&mut self, cond: &Value, a: &Value, b: &Value) -> Value {
        self.w.select(cond, a, b).into()
    }

    pub fn part(&mut self, pair: &Value, i: u32, ty: LlvmTy) -> Value {
        self.w.extractvalue(pair, i, ty).into()
    }

    pub fn not(&mut self, a: &Value) -> Value {
        self.bin(Binary::Xor, a, &yes())
    }

    pub fn is_null(&mut self, a: &Value) -> Value {
        self.icmp(IntPred::Eq, a, &null())
    }

    pub fn add(&mut self, a: &Value, n: i64) -> Value {
        self.bin(Binary::Add, a, &Value::int(64, n))
    }

    /// Runs `then` only when `cond` holds.
    pub fn when<R>(&mut self, cond: &Value, then: impl FnOnce(&mut Self) -> R) -> R {
        let (inside, after) = (self.w.fresh_label(), self.w.fresh_label());
        self.w.branch(cond, inside, after);
        self.w.block(inside);
        let out = then(self);
        self.w.br(after);
        self.w.block(after);
        out
    }

    /// Stops at `site` when `bad` holds.
    pub fn trap_when_at(&mut self, bad: &Value, site: &Value, a: &Value, b: &Value, dbg: Option<u32>) {
        self.when(bad, |f| {
            let table = Value::new(LlvmTy::Ptr, "@fortis_site_table");
            f.call_at(LlvmTy::Void, "@fortis_trap", &[site.clone(), table, a.clone(), b.clone()], dbg);
        });
    }

    /// Stops at `site` without a source location.
    pub fn trap_when(&mut self, bad: &Value, site: &Value, a: &Value, b: &Value) {
        self.trap_when_at(bad, site, a, b, None);
    }

    /// Slot for the index and the length of a failed access, one per function.
    pub fn index_pair(&mut self) -> Value {
        if self.pair.is_none() {
            self.pair = Some(self.slot(32));
        }
        self.pair.clone().expect("set above")
    }

    /// Emits a call with an optional debug location attached.
    pub fn call_at(&mut self, ty: LlvmTy, name: &str, args: &[Value], dbg: Option<u32>) -> Value {
        let saved = self.w.dbg;
        self.w.dbg = dbg;
        let out = self.w.call(ty, name, args).map_or_else(unit, Value::from);
        self.w.dbg = saved;
        out
    }

    /// Runs `call` one level deeper than the current frame.
    pub fn deeper(&mut self, site: &Value, dbg: Option<u32>, call: impl FnOnce(&mut Self) -> Value) -> Value {
        let depth = Value::new(LlvmTy::Ptr, "@fortis_depth");
        let saved = self.load(LlvmTy::Int(32), &depth);
        let bad = self.icmp(IntPred::Uge, &saved, &Value::int(32, CALL_DEPTH));
        self.trap_when_at(&bad, site, &i64v(0), &i64v(0), dbg);
        let next = self.bin(Binary::Add, &saved, &Value::int(32, 1));
        self.store(&next, &depth);
        let old = self.w.dbg;
        self.w.dbg = dbg;
        let out = call(self);
        self.w.dbg = old;
        self.store(&saved, &depth);
        out
    }

    /// Visits `0..count` in order.
    pub fn each<R>(&mut self, count: &Value, body: impl FnOnce(&mut Self, &Value) -> R) -> R {
        let place = self.slot(8);
        self.store(&Value::int(64, 0), &place);
        let (ask, inside, after) = (self.w.fresh_label(), self.w.fresh_label(), self.w.fresh_label());
        self.w.br(ask);
        self.w.block(ask);
        let i = self.load(LlvmTy::Int(64), &place);
        let more = self.icmp(IntPred::Slt, &i, count);
        self.w.branch(&more, inside, after);
        self.w.block(inside);
        let out = body(self, &i);
        let next = self.add(&i, 1);
        self.store(&next, &place);
        self.w.br(ask);
        self.w.block(after);
        out
    }
}

pub(super) const I64: LlvmTy = LlvmTy::Int(64);
pub(super) const I1: LlvmTy = LlvmTy::Int(1);

pub(super) fn unit() -> Value {
    Value::new(LlvmTy::Void, "")
}

pub(super) fn null() -> Value {
    Value::new(LlvmTy::Ptr, "null")
}

pub(super) fn yes() -> Value {
    Value::int(1, 1)
}

pub(super) fn no() -> Value {
    Value::int(1, 0)
}

pub(super) fn i64v(n: i64) -> Value {
    Value::int(64, n)
}
