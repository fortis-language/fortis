//! Forward must-analysis of guards in typed MIR.

use std::cmp::Ordering;
use std::collections::{
    BTreeMap, BTreeSet, HashMap, HashSet, VecDeque,
};

use fortis_diagnostics::Span;
use fortis_trap::Reason;
use fortis_tree::{BinOp, BindingId, NodeId, UnOp};

use crate::{
    Access, BlockId, End, Graph, Instr, IntWidth, MirMeta, Op, Reg,
    RequiresClause, Ty, reachable_blocks, verify_graph_analysis,
};

/// Whether a specific guard is proved redundant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckDisposition {
    Static,
    Runtime(Reason),
}

/// Decisions refer to the graph before drop insertion.
#[derive(Clone, Debug, Default)]
pub struct FactResult {
    pub instrs: BTreeMap<(BlockId, usize), CheckDisposition>,
    pub requires: BTreeMap<BlockId, CheckDisposition>,
}

impl FactResult {
    pub fn proven_safe(&self, block: BlockId, instr: usize) -> bool {
        self.instrs.get(&(block, instr))
            == Some(&CheckDisposition::Static)
    }

    /// Keep the condition instructions and bypass only the failure edge.
    pub fn apply_requires(&self, graph: &mut Graph) {
        for (&block, &check) in &self.requires {
            if check == CheckDisposition::Static
                && let End::Branch { then, .. } =
                    graph.blocks[block.0 as usize].end
            {
                graph.blocks[block.0 as usize].end = End::Goto(then);
            }
        }
    }
}

/// Values of already evaluated constants that the pass can inspect.
#[derive(Clone, Copy, Debug)]
pub enum Constant {
    Int(i128, IntWidth),
    Bool(bool),
    Present,
    Empty,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Value {
    Int(i128),
    Bool(bool),
    Reg(Reg),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Version {
    Entry,
    Definition(BlockId, usize),
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Place(BindingId, Version);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Predicate {
    Compare(Compare, Value, Value),
    WithinList(Value, Place),
    WithinMap(Value, Place),
    Present(Value),
    NonZero(Value),
    More(Value, Value),
    Truth(Value),
}

impl Predicate {
    fn mentions(self, target: Value) -> bool {
        match self {
            Self::Compare(_, a, b) | Self::More(a, b) => {
                a == target || b == target
            }
            Self::WithinList(v, _)
            | Self::WithinMap(v, _)
            | Self::Present(v)
            | Self::NonZero(v)
            | Self::Truth(v) => v == target,
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Evidence {
    known: BTreeSet<(Predicate, bool)>,
    payload: Option<Value>,
}

type Cases = [Option<Evidence>; 2];

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct State {
    values: BTreeMap<Reg, Value>,
    bindings: BTreeMap<BindingId, Value>,
    versions: BTreeMap<BindingId, Version>,
    collections: BTreeMap<Reg, Place>,
    parked: BTreeMap<BindingId, Place>,
    lengths: BTreeMap<Value, Place>,
    min_len: BTreeMap<Place, i128>,
    literals: BTreeMap<Reg, i128>,
    ranges: BTreeMap<Value, Place>,
    tests: BTreeMap<Value, (Predicate, bool)>,
    known: BTreeSet<(Predicate, bool)>,
    joined: BTreeMap<BindingId, Cases>,
    cases: BTreeMap<Value, Cases>,
    payloads: BTreeMap<Value, Value>,
    inside: BTreeMap<Reg, Value>,
}

impl State {
    fn value(&self, reg: Reg) -> Value {
        self.values.get(&reg).copied().unwrap_or(Value::Reg(reg))
    }

    fn current(&self, binding: BindingId) -> Place {
        Place(
            binding,
            self.versions
                .get(&binding)
                .copied()
                .unwrap_or(Version::Entry),
        )
    }

    fn meet(&mut self, other: &Self, graph: &Graph) {
        fn intersect<K: Ord, V: Eq>(
            into: &mut BTreeMap<K, V>,
            from: &BTreeMap<K, V>,
        ) {
            into.retain(|k, v| from.get(k) == Some(v));
        }
        // A short-circuit or chain join can lose an unconditional fact while
        // keeping it on every predecessor where its result is true or present.
        let keys: BTreeSet<_> = self
            .bindings
            .keys()
            .chain(self.joined.keys())
            .copied()
            .collect();
        let mut joined = BTreeMap::new();
        for b in keys {
            let Some(ty @ (Ty::Bool | Ty::Optional(_))) =
                graph.binding_types.get(&b)
            else {
                continue;
            };
            if !graph.is_minted(b)
                || !(other.bindings.contains_key(&b)
                    || other.joined.contains_key(&b))
            {
                continue;
            }
            let present = matches!(ty, Ty::Optional(_));
            let cases = [false, true].map(|yes| {
                let case = |s: &State| {
                    s.evidence(
                        s.bindings.get(&b).copied(),
                        s.joined.get(&b),
                        present,
                        yes,
                    )
                };
                match (case(self), case(other)) {
                    (Some(mut a), Some(b)) => {
                        a.known.retain(|p| b.known.contains(p));
                        if a.payload != b.payload {
                            a.payload = None;
                        }
                        Some(a)
                    }
                    (a, b) => a.or(b),
                }
            });
            joined.insert(b, cases);
        }
        self.joined = joined;
        intersect(&mut self.values, &other.values);
        intersect(&mut self.bindings, &other.bindings);
        intersect(&mut self.collections, &other.collections);
        intersect(&mut self.parked, &other.parked);
        intersect(&mut self.lengths, &other.lengths);
        intersect(&mut self.literals, &other.literals);
        intersect(&mut self.ranges, &other.ranges);
        intersect(&mut self.tests, &other.tests);
        intersect(&mut self.cases, &other.cases);
        intersect(&mut self.payloads, &other.payloads);
        intersect(&mut self.inside, &other.inside);
        self.known.retain(|p| other.known.contains(p));
        self.min_len.retain(|k, v| {
            let Some(&src) = other.min_len.get(k) else {
                return false;
            };
            *v = (*v).min(src);
            true
        });
        for (&k, &v) in &other.versions {
            if v != Version::Entry {
                self.versions.entry(k).or_insert(Version::Unknown);
            }
        }
        for (k, v) in &mut self.versions {
            if *v
                != other
                    .versions
                    .get(k)
                    .copied()
                    .unwrap_or(Version::Entry)
            {
                *v = Version::Unknown;
            }
        }
    }

    // An SSA instruction in a loop defines a new dynamic value each time it runs.
    fn redefine(&mut self, reg: Reg) {
        let value = Value::Reg(reg);
        self.values.remove(&reg);
        self.values.retain(|_, v| *v != value);
        self.bindings.retain(|_, v| *v != value);
        self.collections.remove(&reg);
        self.literals.remove(&reg);
        self.lengths.remove(&value);
        self.ranges.remove(&value);
        self.tests
            .retain(|v, (p, _)| *v != value && !p.mentions(value));
        self.known.retain(|(p, _)| !p.mentions(value));
        self.payloads.retain(|a, b| *a != value && *b != value);
        self.inside.retain(|r, v| *r != reg && *v != value);
        self.cases.remove(&value);
        for cases in
            self.joined.values_mut().chain(self.cases.values_mut())
        {
            for evidence in cases.iter_mut().flatten() {
                evidence.known.retain(|(p, _)| !p.mentions(value));
                if evidence.payload == Some(value) {
                    evidence.payload = None;
                }
            }
        }
    }

    fn invalidate(&mut self, graph: &Graph, version: Version) {
        // ponytail: without a proven alias partition, a write can touch any
        // collection or reference root. SSA scalar snapshots remain valid.
        self.bindings.retain(|b, _| graph.is_minted(*b));
        self.collections.clear();
        self.parked.clear();
        self.lengths.clear();
        self.min_len.clear();
        self.literals.clear();
        self.ranges.clear();
        self.joined.clear();
        self.cases.clear();
        self.payloads.clear();
        self.inside.clear();
        let dependent = |p| {
            matches!(
                p,
                Predicate::WithinList(..)
                    | Predicate::WithinMap(..)
                    | Predicate::Present(_)
                    | Predicate::More(..)
            )
        };
        self.known.retain(|(p, _)| !dependent(*p));
        self.tests.retain(|_, (p, _)| !dependent(*p));
        for &b in graph.binding_types.keys() {
            self.versions.insert(b, version);
        }
    }

    fn record(&mut self, test: Predicate, holds: bool) {
        let (test, holds) = normalized(test, holds);
        self.known.insert((test, holds));
        if let Predicate::Compare(op, a, b) = test {
            let nonzero = match (op, a, b) {
                (Compare::Ne, Value::Int(0), v)
                | (Compare::Ne, v, Value::Int(0)) => Some(v),
                (Compare::Eq, Value::Int(n), v)
                | (Compare::Eq, v, Value::Int(n))
                    if n != 0 =>
                {
                    Some(v)
                }
                (Compare::Lt, Value::Int(n), v) if n >= 0 => Some(v),
                (Compare::Lt, v, Value::Int(n)) if n <= 0 => Some(v),
                (Compare::Le, Value::Int(n), v) if n > 0 => Some(v),
                (Compare::Le, v, Value::Int(n)) if n < 0 => Some(v),
                _ => None,
            };
            if let Some(v) = nonzero {
                self.known.insert((Predicate::NonZero(v), true));
            }
        }
    }

    fn nonzero(&self, v: Value) -> bool {
        matches!(v, Value::Int(n) if n != 0)
            || self.proves(Predicate::NonZero(v), true)
    }

    fn proves(&self, test: Predicate, holds: bool) -> bool {
        let (test, holds) = normalized(test, holds);
        if let Predicate::Compare(op, a, b) = test {
            if let Some(ordering) = order(a, b) {
                return cmp(op, ordering) == holds;
            }
            if holds {
                return self.known.contains(&(test, true))
                    || match op {
                        Compare::Ne => {
                            self.proves(
                                Predicate::Compare(Compare::Lt, a, b),
                                true,
                            ) || self.proves(
                                Predicate::Compare(Compare::Lt, b, a),
                                true,
                            )
                        }
                        Compare::Le => {
                            self.proves(
                                Predicate::Compare(Compare::Lt, a, b),
                                true,
                            ) || self.proves(
                                Predicate::Compare(Compare::Eq, a, b),
                                true,
                            )
                        }
                        _ => false,
                    };
            }
        }
        self.known.contains(&(test, holds))
    }

    fn truth(&self, value: Value) -> Option<bool> {
        if let Value::Bool(b) = value {
            return Some(b);
        }
        let (test, positive) = self
            .tests
            .get(&value)
            .copied()
            .unwrap_or((Predicate::Truth(value), true));
        if self.proves(test, positive) {
            Some(true)
        } else if self.proves(test, !positive) {
            Some(false)
        } else {
            None
        }
    }

    fn evidence(
        &self,
        value: Option<Value>,
        saved: Option<&Cases>,
        present: bool,
        yes: bool,
    ) -> Option<Evidence> {
        let test = value.map(|v| {
            if present {
                (Predicate::Present(v), true)
            } else {
                self.tests
                    .get(&v)
                    .copied()
                    .unwrap_or((Predicate::Truth(v), true))
            }
        });
        if value
            .is_some_and(|v| !present && self.truth(v) == Some(!yes))
            || test.is_some_and(|(p, positive)| {
                self.proves(p, yes != positive)
            })
        {
            return None;
        }
        let saved =
            saved.or_else(|| value.and_then(|v| self.cases.get(&v)));
        let mut evidence = saved.map_or_else(
            || Some(Evidence::default()),
            |cases| cases[usize::from(yes)].clone(),
        )?;
        evidence.known.extend(self.known.iter().copied());
        if let Some((p, positive)) = test {
            evidence.known.insert(normalized(p, yes == positive));
        }
        if present && yes && evidence.payload.is_none() {
            evidence.payload =
                value.and_then(|v| self.payloads.get(&v).copied());
        }
        Some(evidence)
    }

    fn assume(&mut self, value: Value, holds: bool) {
        self.record(Predicate::Truth(value), holds);
        let (test, yes) = self
            .tests
            .get(&value)
            .copied()
            .unwrap_or((Predicate::Truth(value), true));
        self.record(test, holds == yes);
        let (subject, active) = match test {
            Predicate::Present(v) => (v, holds == yes),
            _ => (value, holds),
        };
        let case = self
            .cases
            .get(&subject)
            .and_then(|cases| cases[usize::from(active)].clone());
        let mut payload = self.payloads.get(&subject).copied();
        if let Some(case) = case {
            for (p, yes) in case.known {
                self.record(p, yes);
            }
            payload = case.payload.or(payload);
        }
        if matches!(test, Predicate::Present(_))
            && active
            && let Some(payload) = payload
            && self.nonzero(payload)
        {
            let extracts: Vec<_> = self
                .inside
                .iter()
                .filter_map(|(&r, &v)| {
                    (v == subject).then_some(Value::Reg(r))
                })
                .collect();
            for result in extracts {
                self.record(Predicate::NonZero(result), true);
            }
        }
    }

    fn within_list(&self, index: Value, list: Place) -> bool {
        self.proves(Predicate::WithinList(index, list), true)
            || match index {
                Value::Int(i) => {
                    i >= 0
                        && self
                            .min_len
                            .get(&list)
                            .is_some_and(|n| i < *n)
                }
                _ => {
                    self.proves(
                        Predicate::Compare(
                            Compare::Le,
                            Value::Int(0),
                            index,
                        ),
                        true,
                    ) && self.lengths.iter().any(|(&len, &owner)| {
                        owner == list
                            && self.proves(
                                Predicate::Compare(
                                    Compare::Lt,
                                    index,
                                    len,
                                ),
                                true,
                            )
                    })
                }
            }
    }
}

fn normalized(test: Predicate, holds: bool) -> (Predicate, bool) {
    use Compare::*;
    match test {
        Predicate::Compare(op, a, b) => {
            let (op, a, b) = match (op, holds) {
                (Eq, true) | (Ne, false) => (Eq, a.min(b), a.max(b)),
                (Ne, true) | (Eq, false) => (Ne, a.min(b), a.max(b)),
                (Lt, true) | (Le, false) => (
                    Lt,
                    if holds { a } else { b },
                    if holds { b } else { a },
                ),
                (Le, true) | (Lt, false) => (
                    Le,
                    if holds { a } else { b },
                    if holds { b } else { a },
                ),
            };
            (Predicate::Compare(op, a, b), true)
        }
        _ => (test, holds),
    }
}

fn order(a: Value, b: Value) -> Option<Ordering> {
    match (a, b) {
        (Value::Int(a), Value::Int(b)) => Some(a.cmp(&b)),
        (Value::Bool(a), Value::Bool(b)) => Some(a.cmp(&b)),
        _ if a == b => Some(Ordering::Equal),
        _ => None,
    }
}

fn cmp(op: Compare, ordering: Ordering) -> bool {
    match op {
        Compare::Eq => ordering.is_eq(),
        Compare::Ne => ordering.is_ne(),
        Compare::Lt => ordering.is_lt(),
        Compare::Le => ordering.is_le(),
    }
}

fn comparison(op: BinOp, a: Value, b: Value) -> Option<Predicate> {
    use BinOp::*;
    let (op, a, b) = match op {
        Eq => (Compare::Eq, a, b),
        Ne => (Compare::Ne, a, b),
        Lt => (Compare::Lt, a, b),
        Le => (Compare::Le, a, b),
        Gt => (Compare::Lt, b, a),
        Ge => (Compare::Le, b, a),
        _ => return None,
    };
    Some(Predicate::Compare(op, a, b))
}

fn integer(
    op: BinOp,
    a: Value,
    b: Value,
    width: IntWidth,
) -> Option<Value> {
    use BinOp::*;
    let (Value::Int(a), Value::Int(b)) = (a, b) else {
        return None;
    };
    let result = match op {
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        Mul => a.checked_mul(b),
        Div => a.checked_div(b),
        Rem if b != 0 => Some(a.wrapping_rem(b)),
        BitAnd => Some(a & b),
        BitOr => Some(a | b),
        BitXor => Some(a ^ b),
        _ => None,
    }?;
    width.holds(result).then_some(Value::Int(result))
}

fn scalar(ty: Option<&Ty>) -> bool {
    matches!(
        ty,
        Some(
            Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Str | Ty::Range(_)
        )
    )
}

struct Analysis<'a> {
    graph: &'a Graph,
    meta: &'a MirMeta,
    constant: &'a dyn Fn(&str) -> Option<Constant>,
}

impl Analysis<'_> {
    fn ty(&self, r: Reg) -> Option<&Ty> {
        self.graph.reg_types.get(r.0 as usize)?.as_ref()
    }

    fn int_width(&self, a: Reg, b: Reg) -> Option<IntWidth> {
        match (self.ty(a), self.ty(b)) {
            (Some(Ty::Int(w)), Some(Ty::Int(v))) if w == v => Some(*w),
            _ => None,
        }
    }

    fn check(&self, instr: &Instr) -> Option<Reason> {
        let Instr::Set { dest, op, .. } = instr else {
            return None;
        };
        match op {
            Op::Binary {
                op: BinOp::Div | BinOp::Rem,
                ..
            } if matches!(
                self.ty(*dest),
                Some(Ty::Int(_) | Ty::Decimal | Ty::Float(_))
            ) =>
            {
                Some(Reason::DivisionByZero)
            }
            Op::Index { base, .. } => match self
                .ty(*base)
                .map(Ty::behind)
            {
                Some(Ty::List(_)) => Some(Reason::IndexOutOfBounds),
                Some(Ty::Map(..)) => Some(Reason::KeyNotFound),
                _ => None,
            },
            _ => None,
        }
    }

    fn safe(&self, op: &Op, s: &State) -> bool {
        match *op {
            Op::Binary {
                op: BinOp::Div | BinOp::Rem,
                left,
                right,
            } => {
                self.int_width(left, right).is_some()
                    && s.nonzero(s.value(right))
            }
            Op::Index { base, at } => {
                let Some(&owner) = s.collections.get(&base) else {
                    return false;
                };
                match self.ty(base).map(Ty::behind) {
                    Some(Ty::List(_))
                        if matches!(self.ty(at), Some(Ty::Int(_))) =>
                    {
                        s.within_list(s.value(at), owner)
                    }
                    Some(Ty::Map(..)) if scalar(self.ty(at)) => s
                        .proves(
                            Predicate::WithinMap(s.value(at), owner),
                            true,
                        ),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn no_trap(&self, instr: &Instr, s: &State) -> bool {
        let Instr::Set { dest, op, .. } = instr else {
            return matches!(instr, Instr::Store { binding, value, .. }
                if self.graph.is_minted(*binding) && scalar(self.ty(*value)));
        };
        match *op {
            Op::Const(_)
            | Op::WrapMaybe { .. }
            | Op::EmptyMaybe { .. } => true,
            Op::BeforeRun { ref name } => {
                (self.constant)(name).is_some()
            }
            Op::Load { .. } => {
                scalar(self.ty(*dest))
                    || matches!(self.ty(*dest), Some(Ty::Optional(_)))
            }
            Op::Present(v) => {
                matches!(self.ty(v), Some(Ty::Optional(_)))
            }
            Op::Inside(v) => {
                s.proves(Predicate::Present(s.value(v)), true)
            }
            Op::Unary {
                op: UnOp::Not,
                value,
            } => self.ty(value) == Some(&Ty::Bool),
            Op::Unary {
                op: UnOp::Neg,
                value,
            } => {
                matches!((self.ty(value), s.value(value)), (Some(Ty::Int(w)), Value::Int(n))
                    if n.checked_neg().is_some_and(|v| w.holds(v)))
            }
            Op::Binary { op: bin, left, right } => {
                let a = s.value(left);
                let b = s.value(right);
                if comparison(bin, a, b).is_some() {
                    return self.int_width(left, right).is_some()
                        || (self.ty(left) == Some(&Ty::Bool)
                            && self.ty(right) == Some(&Ty::Bool));
                }
                let Some(w) = self.int_width(left, right) else {
                    return false;
                };
                integer(bin, a, b, w).is_some()
                    || (self.safe(op, s)
                        && (bin == BinOp::Rem
                            || !w.signed
                            || s.proves(
                                Predicate::Compare(
                                    Compare::Ne,
                                    a,
                                    Value::Int(w.min()),
                                ),
                                true,
                            )
                            || s.proves(
                                Predicate::Compare(
                                    Compare::Ne,
                                    b,
                                    Value::Int(-1),
                                ),
                                true,
                            )))
            }
            Op::Within { at, list } => {
                matches!(self.ty(list), Some(Ty::List(_)))
                    && matches!(self.ty(at), Some(Ty::Int(_)))
            }
            Op::Index { base, .. } => {
                matches!(self.ty(base), Some(Ty::List(_)))
                    && self.safe(op, s)
            }
            Op::MethodCall {
                base,
                ref name,
                ref args,
            } => {
                matches!(self.ty(base), Some(Ty::List(_)))
                    && name == "len"
                    && args.is_empty()
            }
            _ => false,
        }
    }

    fn use_place(
        &self,
        s: &mut State,
        u: &crate::PlaceUse,
        version: Version,
    ) {
        // Scalar copies are independent of their source. A moved aggregate or a
        // consumed projection may change any alias of its root.
        let moves = match u.access {
            Access::Give
            | Access::Capture
            | Access::Letter
            | Access::ReturnCell => {
                self.ty(u.value).is_some_and(crate::lower::can_move)
            }
            Access::Take => {
                u.test.as_ref().is_none_or(crate::lower::can_move)
            }
            _ => false,
        };
        if moves {
            s.invalidate(self.graph, version);
        }
    }

    fn uses(&self, s: &mut State, at: (BlockId, usize)) {
        if let Some(uses) = self.meta.place_uses.get(&(at.0.0, at.1)) {
            for u in uses {
                self.use_place(s, u, Version::Definition(at.0, at.1));
            }
        }
    }

    fn transfer(
        &self,
        s: &mut State,
        instr: &Instr,
        at: (BlockId, usize),
    ) {
        let version = Version::Definition(at.0, at.1);
        match *instr {
            Instr::Set { dest, ref op, .. } => {
                s.redefine(dest);
                self.define(s, dest, op, version);
            }
            Instr::Store { binding, value, .. } => {
                let ty = self.ty(value);
                let bty = self.graph.binding_types.get(&binding);
                let atom = s.value(value);
                let stored = s.truth(atom).map_or(atom, Value::Bool);
                let literal_len = s.literals.get(&value).copied();
                let option = if matches!(ty, Some(Ty::Optional(_)))
                    && bty == ty
                {
                    let test = Predicate::Present(atom);
                    if s.proves(test, true) {
                        Some((true, s.payloads.get(&atom).copied()))
                    } else if s.proves(test, false) {
                        Some((false, None))
                    } else {
                        None
                    }
                } else {
                    None
                };
                if self.graph.is_minted(binding) {
                    s.parked.remove(&binding);
                    if let Some(&owner) = s.collections.get(&value) {
                        s.parked.insert(binding, owner);
                    }
                } else if !scalar(bty) || !scalar(ty) {
                    s.invalidate(self.graph, version);
                }
                s.versions.insert(binding, version);
                if matches!(bty, Some(Ty::List(_)))
                    && let Some(len) = literal_len
                {
                    s.min_len.insert(s.current(binding), len);
                }
                s.bindings.remove(&binding);
                s.joined.remove(&binding);
                // Re-read an iteration counter under one symbolic name each time
                // the header executes, including the first trip with counter zero.
                if !self.meta.for_counters.contains(&binding)
                    && bty == ty
                    && (scalar(ty)
                        || matches!(ty, Some(Ty::Optional(_))))
                {
                    s.bindings.insert(binding, stored);
                    if let Some((present, payload)) = option {
                        s.record(Predicate::Present(stored), present);
                        if let Some(payload) = payload {
                            s.payloads.insert(stored, payload);
                        }
                    }
                }
            }
            Instr::Drop { binding, .. } => {
                s.invalidate(self.graph, version);
                s.bindings.remove(&binding);
            }
        }
    }

    fn define(
        &self,
        s: &mut State,
        dest: Reg,
        op: &Op,
        version: Version,
    ) {
        let result = Value::Reg(dest);
        match op {
            Op::Const(text) => {
                let value = match self.ty(dest) {
                    Some(Ty::Int(w)) => text
                        .replace('_', "")
                        .parse::<i128>()
                        .ok()
                        .filter(|n| w.holds(*n))
                        .map(Value::Int),
                    Some(Ty::Bool) => {
                        text.parse().ok().map(Value::Bool)
                    }
                    _ => None,
                };
                if let Some(value) = value {
                    s.values.insert(dest, value);
                }
            }
            Op::BeforeRun { name } => {
                match ((self.constant)(name), self.ty(dest)) {
                    (Some(Constant::Int(v, w)), Some(Ty::Int(ty)))
                        if w == *ty =>
                    {
                        s.values.insert(dest, Value::Int(v));
                    }
                    (Some(Constant::Bool(v)), Some(Ty::Bool)) => {
                        s.values.insert(dest, Value::Bool(v));
                    }
                    (
                        Some(
                            c @ (Constant::Present | Constant::Empty),
                        ),
                        Some(Ty::Optional(_)),
                    ) => {
                        s.record(
                            Predicate::Present(result),
                            matches!(c, Constant::Present),
                        );
                    }
                    _ => {}
                }
            }
            Op::Load { binding, .. } => {
                let ty = self.ty(dest);
                let bty = self.graph.binding_types.get(binding);
                if bty == ty
                    && (scalar(ty)
                        || matches!(ty, Some(Ty::Optional(_))))
                {
                    let v =
                        *s.bindings.entry(*binding).or_insert(result);
                    s.values.insert(dest, v);
                    if let Some(cases) = s.joined.get(binding) {
                        s.cases.insert(v, cases.clone());
                    }
                }
                if matches!(
                    ty.map(Ty::behind),
                    Some(Ty::List(_) | Ty::Map(..))
                ) {
                    let p = if self.graph.is_minted(*binding) {
                        s.parked.get(binding).copied()
                    } else {
                        Some(s.current(*binding))
                    };
                    if let Some(place) = p {
                        s.collections.insert(dest, place);
                    }
                }
            }
            Op::Binary { op, left, right } => {
                let a = s.value(*left);
                let b = s.value(*right);
                let width = self.int_width(*left, *right);
                if width.is_some()
                    || (self.ty(*left) == Some(&Ty::Bool)
                        && self.ty(*right) == Some(&Ty::Bool))
                {
                    if let Some(test) = comparison(*op, a, b) {
                        s.tests.insert(result, (test, true));
                    } else if let Some(w) = width
                        && self.ty(dest) == Some(&Ty::Int(w))
                        && let Some(value) = integer(*op, a, b, w)
                    {
                        s.values.insert(dest, value);
                    }
                }
            }
            Op::Unary {
                op: UnOp::Not,
                value,
            } if self.ty(*value) == Some(&Ty::Bool) => {
                let v = s.value(*value);
                if let Some(holds) = s.truth(v) {
                    s.values.insert(dest, Value::Bool(!holds));
                } else {
                    let (test, yes) = s
                        .tests
                        .get(&v)
                        .copied()
                        .unwrap_or((Predicate::Truth(v), true));
                    s.tests.insert(result, (test, !yes));
                }
            }
            Op::Within { at, list } => {
                if let Some(&owner) = s.collections.get(list) {
                    let v = s.value(*at);
                    let test = match self.ty(*list).map(Ty::behind) {
                        Some(Ty::List(_))
                            if matches!(
                                self.ty(*at),
                                Some(Ty::Int(_))
                            ) =>
                        {
                            Predicate::WithinList(v, owner)
                        }
                        Some(Ty::Map(..)) if scalar(self.ty(*at)) => {
                            Predicate::WithinMap(v, owner)
                        }
                        _ => return,
                    };
                    s.tests.insert(result, (test, true));
                }
            }
            Op::Present(v)
                if matches!(self.ty(*v), Some(Ty::Optional(_))) =>
            {
                s.tests.insert(
                    result,
                    (Predicate::Present(s.value(*v)), true),
                );
            }
            Op::WrapMaybe { value } => {
                s.record(Predicate::Present(result), true);
                if matches!(self.ty(*value), Some(Ty::Int(_))) {
                    s.payloads.insert(result, s.value(*value));
                }
            }
            Op::Inside(value)
                if matches!((self.ty(*value), self.ty(dest)),
                (Some(Ty::Optional(inner)), Some(ty @ Ty::Int(_))) if inner.as_ref() == ty) =>
            {
                let subject = s.value(*value);
                if s.proves(Predicate::Present(subject), true)
                    && let Some(&payload) = s.payloads.get(&subject)
                {
                    s.values.insert(dest, payload);
                } else {
                    s.inside.insert(dest, subject);
                }
            }
            Op::EmptyMaybe { .. } => {
                s.record(Predicate::Present(result), false)
            }
            Op::List(items) => {
                s.literals.insert(dest, items.len() as i128);
            }
            Op::Range {
                start,
                end: Some(end),
            } => {
                if s.value(*start) == Value::Int(0)
                    && let Some(&list) = s.lengths.get(&s.value(*end))
                {
                    s.ranges.insert(result, list);
                }
            }
            Op::More { source, at }
                if matches!(self.ty(*source), Some(Ty::Range(_))) =>
            {
                s.tests.insert(
                    result,
                    (
                        Predicate::More(
                            s.value(*source),
                            s.value(*at),
                        ),
                        true,
                    ),
                );
            }
            Op::Next { source, at }
                if self.meta.for_steps.contains(&dest)
                    && matches!(
                        self.ty(*source),
                        Some(Ty::Range(_))
                    ) =>
            {
                let range = s.value(*source);
                let pos = s.value(*at);
                if let Some(&list) = s.ranges.get(&range)
                    && s.proves(Predicate::More(range, pos), true)
                {
                    s.record(
                        Predicate::WithinList(result, list),
                        true,
                    );
                }
            }
            Op::MethodCall { base, name, args } => {
                let ty = self.ty(*base).map(Ty::behind);
                let list = matches!(ty, Some(Ty::List(_)));
                let collection =
                    matches!(ty, Some(Ty::List(_) | Ty::Map(..)));
                if list && name == "len" && args.is_empty() {
                    if let Some(&place) = s.collections.get(base) {
                        s.lengths.insert(result, place);
                    }
                } else if !(collection
                    && matches!(
                        name.as_str(),
                        "len" | "is_empty" | "ref" | "find~"
                    ))
                {
                    let receiver = s.collections.get(base).copied();
                    s.invalidate(self.graph, version);
                    if list
                        && name == "push"
                        && let Some(Place(binding, _)) = receiver
                    {
                        s.min_len.insert(s.current(binding), 1);
                    }
                }
            }
            // An opaque call can write through arguments, captures, or cell state.
            // No per-root R1 summary is available here.
            Op::Replace { .. }
            | Op::WriteThrough { .. }
            | Op::CallValue { .. }
            | Op::Message { .. }
            | Op::Drain { .. }
            | Op::Create { .. } => {
                s.invalidate(self.graph, version);
            }
            Op::Call { callee, .. }
                if !matches!(
                    callee.as_str(),
                    "print" | "bytes" | "Map"
                ) =>
            {
                s.invalidate(self.graph, version);
            }
            Op::Assert(value) => s.assume(s.value(*value), true),
            _ => {}
        }
    }

    fn edges(&self, at: BlockId, s: &State) -> Vec<(BlockId, State)> {
        let block = &self.graph.blocks[at.0 as usize];
        let mut edges = match block.end {
            End::Goto(to) => vec![(to, s.clone())],
            End::Branch { cond, then, other } => {
                let value = s.value(cond);
                let known = s.truth(value);
                [(then, true), (other, false)]
                    .into_iter()
                    .filter(|&(_, b)| known.is_none_or(|v| v == b))
                    .map(|(to, b)| {
                        let mut edge = s.clone();
                        edge.assume(value, b);
                        (to, edge)
                    })
                    .collect()
            }
            _ => Vec::new(),
        };
        for (to, state) in &mut edges {
            if let Some(u) = self.meta.edge_uses.get(&(at.0, to.0)) {
                self.use_place(
                    state,
                    u,
                    Version::Definition(at, block.instrs.len()),
                );
            }
        }
        edges
    }
}

/// Analyze a typed body. A failed verification or exhausted work budget supplies
/// no proof. Pass evaluated constants only when they are available at run time.
pub fn analyze(
    graph: &Graph,
    meta: &MirMeta,
    constant: &dyn Fn(&str) -> Option<Constant>,
) -> FactResult {
    let analysis = Analysis {
        graph,
        meta,
        constant,
    };
    let mut out = FactResult::default();
    let reachable = reachable_blocks(graph);
    for (b, block) in graph.blocks.iter().enumerate() {
        let id = BlockId(b as u32);
        for (i, instr) in block.instrs.iter().enumerate() {
            if let Some(reason) = analysis.check(instr) {
                out.instrs.insert(
                    (id, i),
                    CheckDisposition::Runtime(reason),
                );
            }
        }
    }
    for &b in meta.requires.keys() {
        out.requires.insert(
            b,
            CheckDisposition::Runtime(Reason::ContractUnmet),
        );
    }
    if graph.reg_types.is_empty()
        || verify_graph_analysis(graph, None).is_err()
    {
        return out;
    }

    let mut entries = vec![None::<State>; graph.blocks.len()];
    entries[0] = Some(State::default());
    let mut outgoing = vec![Vec::new(); graph.blocks.len()];
    let mut predecessors = vec![Vec::new(); graph.blocks.len()];
    for (b, &live) in reachable.iter().enumerate() {
        if live {
            for to in graph.after(BlockId(b as u32)) {
                predecessors[to.0 as usize].push(b);
            }
        }
    }
    let mut queued = vec![false; graph.blocks.len()];
    let mut work = VecDeque::from([graph.entry()]);
    let mut budget = graph.blocks.len().saturating_mul(64);
    while let Some(id) = work.pop_front() {
        if budget == 0 {
            return out;
        }
        budget -= 1;
        let b = id.0 as usize;
        queued[b] = false;
        let block = &graph.blocks[b];
        let edges = if let Some(mut state) = entries[b].clone() {
            for (i, instr) in block.instrs.iter().enumerate() {
                analysis.uses(&mut state, (id, i));
                analysis.transfer(&mut state, instr, (id, i));
            }
            analysis.uses(&mut state, (id, block.instrs.len()));
            analysis.edges(id, &state)
        } else {
            Vec::new()
        };
        if outgoing[b] == edges {
            continue;
        }
        outgoing[b] = edges;
        for to in graph.after(id) {
            let t = to.0 as usize;
            let mut input = (t == 0).then(State::default);
            for (_, edge) in predecessors[t]
                .iter()
                .flat_map(|&p| &outgoing[p])
                .filter(|(target, _)| *target == to)
            {
                if let Some(state) = &mut input {
                    state.meet(edge, graph);
                } else {
                    input = Some(edge.clone());
                }
            }
            if input != entries[t] {
                entries[t] = input;
                if !queued[t] {
                    queued[t] = true;
                    work.push_back(to);
                }
            }
        }
    }

    // Replay the stable inputs once so an optimistic loop entry never decides a guard.
    let mut total = BTreeSet::new();
    let mut true_branches = BTreeSet::new();
    let mut successors = vec![Vec::new(); graph.blocks.len()];
    for (b, entry) in entries.into_iter().enumerate() {
        let Some(mut state) = entry else { continue };
        let id = BlockId(b as u32);
        let block = &graph.blocks[b];
        for (i, instr) in block.instrs.iter().enumerate() {
            let at = (id, i);
            analysis.uses(&mut state, at);
            if out.instrs.contains_key(&at)
                && let Instr::Set { op, .. } = instr
                && analysis.safe(op, &state)
            {
                out.instrs.insert(at, CheckDisposition::Static);
            }
            if !meta.requires.is_empty()
                && analysis.no_trap(instr, &state)
            {
                total.insert(at);
            }
            analysis.transfer(&mut state, instr, at);
        }
        analysis.uses(&mut state, (id, block.instrs.len()));
        if let End::Branch { cond, .. } = block.end
            && analysis.ty(cond) == Some(&Ty::Bool)
            && state.truth(state.value(cond)) == Some(true)
        {
            true_branches.insert(id);
        }
        successors[b] = analysis
            .edges(id, &state)
            .into_iter()
            .map(|(to, _)| to)
            .collect();
    }
    for (&b, clause) in &meta.requires {
        if true_branches.contains(&b)
            && clause_total(graph, clause, &successors, &total)
        {
            out.requires.insert(b, CheckDisposition::Static);
        }
    }
    out
}

fn clause_total(
    graph: &Graph,
    clause: &RequiresClause,
    successors: &[Vec<BlockId>],
    total: &BTreeSet<(BlockId, usize)>,
) -> bool {
    let (branch, end) = clause.end;
    if !matches!(graph.blocks[branch.0 as usize].end, End::Branch { then, other, .. }
        if then == clause.success && other == clause.failure)
    {
        return false;
    }
    let mut work = vec![(clause.start, false)];
    let mut active = BTreeSet::new();
    let mut proved = BTreeSet::new();
    while let Some((at @ (b, start), done)) = work.pop() {
        if done {
            active.remove(&at);
            proved.insert(at);
            continue;
        }
        if proved.contains(&at) {
            continue;
        }
        if !active.insert(at) {
            return false;
        }
        let Some(block) = graph.blocks.get(b.0 as usize) else {
            return false;
        };
        let stop = if b == branch { end } else { block.instrs.len() };
        if start > stop
            || stop > block.instrs.len()
            || !(start..stop).all(|i| total.contains(&(b, i)))
        {
            return false;
        }
        work.push((at, true));
        if b != branch {
            let next = &successors[b.0 as usize];
            if next.is_empty() {
                return false;
            }
            work.extend(next.iter().map(|&to| ((to, 0), false)));
        }
    }
    true
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Guard {
    Div,
    Rem,
    Index,
}

fn source_guards(
    graph: &Graph,
) -> HashMap<(Span, Guard, Vec<NodeId>), Vec<(BlockId, usize)>> {
    let mut sites = HashMap::<_, Vec<_>>::new();
    for (b, block) in graph.blocks.iter().enumerate() {
        for (i, instr) in block.instrs.iter().enumerate() {
            let Instr::Set { op, span, .. } = instr else {
                continue;
            };
            let guard = match op {
                Op::Binary { op: BinOp::Div, .. } => Guard::Div,
                Op::Binary { op: BinOp::Rem, .. } => Guard::Rem,
                Op::Index { .. } => Guard::Index,
                _ => continue,
            };
            let calls = graph
                .condition_calls
                .get(&(b as u32, i))
                .cloned()
                .unwrap_or_default();
            sites
                .entry((*span, guard, calls))
                .or_default()
                .push((BlockId(b as u32), i));
        }
    }
    sites
}

/// Transfers proofs to the legacy native encoding of the same body. Optional
/// wrapping and operand parking may change coordinates. All occurrences of the
/// same operation must be accounted for and proved before any is transferred.
pub fn for_native(
    typed: &Graph,
    meta: &MirMeta,
    facts: &FactResult,
    native: &Graph,
    native_requires: &BTreeMap<BlockId, RequiresClause>,
) -> FactResult {
    let mut out = FactResult::default();
    let typed_sites = source_guards(typed);
    for (source, positions) in source_guards(native) {
        if let Some(proved) = typed_sites.get(&source)
            && proved.len() == positions.len()
            && proved.iter().all(|&(b, i)| facts.proven_safe(b, i))
        {
            out.instrs.extend(
                positions
                    .into_iter()
                    .map(|at| (at, CheckDisposition::Static)),
            );
        }
    }
    let mut clauses = HashMap::new();
    for (block, clause) in &meta.requires {
        let key = (&clause.calls, clause.condition);
        let proof = facts.requires.get(block)
            == Some(&CheckDisposition::Static);
        clauses
            .entry(key)
            .and_modify(|proved| *proved = false)
            .or_insert(proof);
    }
    let mut seen = HashSet::new();
    let mut ambiguous = HashSet::new();
    for clause in native_requires.values() {
        let key = (&clause.calls, clause.condition);
        if !seen.insert(key) {
            ambiguous.insert(key);
        }
    }
    for (&block, clause) in native_requires {
        let key = (&clause.calls, clause.condition);
        if clauses.get(&key) == Some(&true)
            && !ambiguous.contains(&key)
        {
            out.requires.insert(block, CheckDisposition::Static);
        }
    }
    out
}
