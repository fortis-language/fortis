//! Forward must-analysis of guards in typed MIR.
//!
//! Every fact about memory describes its current contents, so a write that can
//! reach a place drops the facts about it. Register values are snapshots and
//! outlive writes.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use fortis_trap::Reason;
use fortis_tree::{BinOp, BindingId, UnOp};

use crate::ensures::Contracts;
use crate::{
    Access, BlockId, End, Graph, Instr, IntWidth, MirMeta, Op, Part,
    Reg, StoreRole, Ty, reachable_blocks, verify_graph_analysis,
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
}

impl FactResult {
    pub fn proven_safe(&self, block: BlockId, instr: usize) -> bool {
        self.instrs.get(&(block, instr))
            == Some(&CheckDisposition::Static)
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
pub(crate) enum Value {
    Int(i128),
    Bool(bool),
    /// Value of a parameter on entry.
    Entry(BindingId),
    Reg(Reg),
    /// Unnamed contents of the place `path`, first mentioned at `Reg`.
    Seen(Reg, u32),
    /// Subject of a saved case, replaced by the tested value.
    This,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Root {
    /// Storage of a binding, or of the binding behind a reference.
    Bound(BindingId),
    /// Contents of an evaluated value.
    Of(Value),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Place {
    pub(crate) root: Root,
    path: u32,
}

impl Place {
    pub(crate) fn of(value: Value) -> Self {
        Self { root: Root::Of(value), path: 0 }
    }

    pub(crate) fn bound(binding: BindingId) -> Self {
        Self { root: Root::Bound(binding), path: 0 }
    }

    /// Number of the path, stable within one analysis.
    pub(crate) fn id(self) -> u32 {
        self.path
    }

    /// The value itself, when the place is not a location inside something.
    pub(crate) fn value(self) -> Option<Value> {
        match self.root {
            Root::Of(v) if self.path == 0 => Some(v),
            _ => None,
        }
    }
}

/// Step to the payload of a present optional.
pub(crate) const PAYLOAD: &str = "~";
/// Step to the length of a collection.
pub(crate) const LEN: &str = ".len";

/// Interned field paths. Path `0` is empty; every other path extends a parent.
#[derive(Debug, Default)]
pub(crate) struct Paths(RefCell<Vec<(u32, String)>>, RefCell<BTreeSet<u32>>);

impl Paths {
    fn path(&self, parent: u32, step: &str) -> u32 {
        let mut all = self.0.borrow_mut();
        let found =
            all.iter().position(|(p, s)| *p == parent && s == step);
        let at = found.unwrap_or_else(|| {
            all.push((parent, step.to_string()));
            all.len() - 1
        });
        at as u32 + 1
    }

    pub(crate) fn step(&self, place: Place, step: &str) -> Place {
        Place { path: self.path(place.path, step), ..place }
    }

    pub(crate) fn variant(&self, name: &str) -> u32 {
        self.path(0, name)
    }

    /// Variant whose type contains a type parameter and may match sibling
    /// specializations after instantiation.
    pub(crate) fn open_variant(&self, name: &str, open: bool) -> u32 {
        let id = self.path(0, name);
        if open {
            self.1.borrow_mut().insert(id);
        }
        id
    }

    /// Whether two variant identities can never name the same value.
    pub(crate) fn disjoint(&self, a: u32, b: u32) -> bool {
        if a == b {
            return false;
        }
        let name = |id: u32| {
            let at = (id as usize).checked_sub(1)?;
            self.0.borrow().get(at).map(|(_, s)| s.clone())
        };
        let Some((na, nb)) = name(a).zip(name(b)) else {
            return false;
        };
        let base = |name: &str| {
            let rest = name.strip_prefix('~')?;
            if rest.is_empty() {
                return Some(String::new());
            }
            let base = rest.split('<').next().unwrap_or(rest);
            Some(base.to_string())
        };
        let (Some(ba), Some(bb)) = (base(&na), base(&nb)) else {
            return true;
        };
        if ba != bb {
            return true;
        }
        let open = self.1.borrow();
        !(open.contains(&a) || open.contains(&b))
    }

    fn last(&self, path: u32) -> Option<(u32, String)> {
        let at = (path as usize).checked_sub(1)?;
        Some(self.0.borrow()[at].clone())
    }

    /// Steps of `path` past its prefix `under`.
    fn past(&self, mut path: u32, under: u32) -> Option<Vec<String>> {
        let mut out = Vec::new();
        while path != under {
            let (parent, step) = self.last(path)?;
            out.push(step);
            path = parent;
        }
        out.reverse();
        Some(out)
    }

    fn within(&self, inner: Place, outer: Place) -> bool {
        inner.root == outer.root
            && self.past(inner.path, outer.path).is_some()
    }

    fn moved(&self, place: Place, from: Place, to: Place) -> Place {
        if place.root != from.root {
            return place;
        }
        match self.past(place.path, from.path) {
            Some(steps) => {
                steps.iter().fold(to, |p, s| self.step(p, s))
            }
            None => place,
        }
    }

    /// Payloads of an optional value belong to the value, not to memory.
    fn pure(&self, path: u32) -> bool {
        self.past(path, 0)
            .is_some_and(|steps| steps.first().is_some_and(|s| s.starts_with('~')))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Compare {
    Eq,
    Ne,
    Lt,
    Le,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Predicate {
    Compare(Compare, Value, Value),
    WithinList(Value, Place),
    WithinMap(Value, Place),
    /// The optional is present, or the key behind a saved slot was in its map.
    Present(Value),
    NonZero(Value),
    More(Value, Value),
    Truth(Value),
    /// The enum at the place holds the interned variant.
    Is(Place, u32),
}

impl Predicate {
    /// Rewrites the operands. `None` when a place is no longer described.
    fn rewritten(
        self,
        value: &dyn Fn(Value) -> Value,
        place: &dyn Fn(Place) -> Option<Place>,
    ) -> Option<Self> {
        Some(match self {
            Self::Compare(op, a, b) => {
                Self::Compare(op, value(a), value(b))
            }
            Self::WithinList(v, p) => {
                Self::WithinList(value(v), place(p)?)
            }
            Self::WithinMap(v, p) => {
                Self::WithinMap(value(v), place(p)?)
            }
            Self::Present(v) => Self::Present(value(v)),
            Self::NonZero(v) => Self::NonZero(value(v)),
            Self::More(a, b) => Self::More(value(a), value(b)),
            Self::Truth(v) => Self::Truth(value(v)),
            Self::Is(p, variant) => Self::Is(place(p)?, variant),
        })
    }

    fn mentions(self, gone: &dyn Fn(Value) -> bool) -> bool {
        let of = |p: Place| matches!(p.root, Root::Of(v) if gone(v));
        match self {
            Self::Compare(_, a, b) | Self::More(a, b) => {
                gone(a) || gone(b)
            }
            Self::WithinList(v, p) | Self::WithinMap(v, p) => {
                gone(v) || of(p)
            }
            Self::Present(v) | Self::NonZero(v) | Self::Truth(v) => {
                gone(v)
            }
            Self::Is(p, _) => of(p),
        }
    }
}

pub(crate) type Fact = (Predicate, bool);

/// A fact that follows once every premise holds.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Rule {
    pub(crate) when: Vec<Fact>,
    pub(crate) then: Fact,
}

/// Everything true at one point of one path.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Known {
    facts: BTreeSet<Fact>,
    contents: BTreeMap<Place, Value>,
    pub(crate) rules: BTreeSet<Rule>,
}

impl Known {
    fn intersect(&mut self, other: &Self) {
        self.facts.retain(|f| other.facts.contains(f));
        self.contents.retain(|p, v| other.contents.get(p) == Some(v));
        self.rules.retain(|r| other.rules.contains(r));
    }

    fn places(&mut self, to: &dyn Fn(Place) -> Option<Place>) {
        let fact = |(p, yes): Fact| {
            Some((p.rewritten(&|v| v, to)?, yes))
        };
        self.facts =
            self.facts.iter().filter_map(|f| fact(*f)).collect();
        self.contents = std::mem::take(&mut self.contents)
            .into_iter()
            .filter_map(|(p, v)| Some((to(p)?, v)))
            .collect();
        self.rules = std::mem::take(&mut self.rules)
            .into_iter()
            .filter_map(|r| {
                Some(Rule {
                    when: r
                        .when
                        .into_iter()
                        .map(fact)
                        .collect::<Option<_>>()?,
                    then: fact(r.then)?,
                })
            })
            .collect();
    }

    fn forget(&mut self, gone: &dyn Fn(Value) -> bool) {
        self.facts.retain(|(p, _)| !p.mentions(gone));
        self.contents.retain(|p, v| {
            !gone(*v) && !matches!(p.root, Root::Of(v) if gone(v))
        });
        self.rules.retain(|r| {
            !r.then.0.mentions(gone)
                && r.when.iter().all(|(p, _)| !p.mentions(gone))
        });
    }

    /// The part that mentions `from`, restated about `to`.
    fn restated(&self, from: Value, to: Value) -> Self {
        let value = |v| if v == from { to } else { v };
        let place = |p: Place| {
            Some(match p.root {
                Root::Of(v) if v == from => {
                    Place { root: Root::Of(to), ..p }
                }
                _ => p,
            })
        };
        let gone = |v| v == from;
        let fact = |(p, yes): Fact| {
            let p = p
                .rewritten(&value, &place)
                .expect("a restated place stays described");
            normalized(p, yes)
        };
        Self {
            facts: self
                .facts
                .iter()
                .filter(|(p, _)| p.mentions(&gone))
                .map(|f| fact(*f))
                .collect(),
            contents: self
                .contents
                .iter()
                .filter(|(p, _)| p.root == Root::Of(from))
                .map(|(p, v)| {
                    (Place { root: Root::Of(to), ..*p }, value(*v))
                })
                .collect(),
            rules: self
                .rules
                .iter()
                .filter(|r| {
                    r.then.0.mentions(&gone)
                        || r.when.iter().any(|(p, _)| p.mentions(&gone))
                })
                .map(|r| Rule {
                    when: r.when.iter().map(|f| fact(*f)).collect(),
                    then: fact(r.then),
                })
                .collect(),
        }
    }

    /// Two names of one place contents carry the same facts. Every renaming is
    /// restated once, so aliases that contain each other end the walk.
    fn merge(&mut self, other: Self) {
        let mut work = self.absorb(other);
        let mut seen = BTreeSet::new();
        while let Some((from, to)) = work.pop() {
            if !matches!(from, Value::Int(_) | Value::Bool(_))
                && seen.insert((from, to))
            {
                let copy = self.restated(from, to);
                work.extend(self.absorb(copy));
            }
        }
    }

    /// Adds everything known in `other` and returns the renamings that make its
    /// contents agree with the ones kept here.
    fn absorb(&mut self, other: Self) -> Vec<(Value, Value)> {
        let mut same = Vec::new();
        for (place, v) in other.contents {
            let old = *self.contents.entry(place).or_insert(v);
            if old != v {
                same.extend([(v, old), (old, v)]);
            }
        }
        for (p, yes) in other.facts {
            self.record(p, yes);
        }
        self.rules.extend(other.rules);
        for (a, b) in &same {
            self.record(Predicate::Compare(Compare::Eq, *a, *b), true);
        }
        same
    }

    pub(crate) fn record(&mut self, test: Predicate, holds: bool) {
        let (test, holds) = normalized(test, holds);
        self.facts.insert((test, holds));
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
                (Compare::Le, Value::Int(n), v) if n > 0 => Some(v),
                (Compare::Le, v, Value::Int(n)) if n < 0 => Some(v),
                _ => None,
            };
            if let Some(v) = nonzero {
                self.facts.insert((Predicate::NonZero(v), true));
            }
        }
    }

    /// Fires every rule whose premises are proved.
    pub(crate) fn saturate(&mut self) {
        if self.rules.is_empty() {
            return;
        }
        while let Some(rule) = self
            .rules
            .iter()
            .find(|r| r.when.iter().all(|(p, yes)| self.proves(*p, *yes)))
            .cloned()
        {
            self.rules.remove(&rule);
            self.record(rule.then.0, rule.then.1);
        }
    }

    fn nonzero(&self, v: Value) -> bool {
        self.proves(Predicate::NonZero(v), true)
            || self.proves(
                Predicate::Compare(Compare::Ne, v, Value::Int(0)),
                true,
            )
    }

    /// Follows known comparisons from the lower value to the upper one.
    fn below(&self, lower: Value, upper: Value, strict: bool) -> bool {
        let mut seen = BTreeSet::from([(lower, false)]);
        let mut work = vec![(lower, false)];
        while let Some((at, less)) = work.pop() {
            if at == upper && (less || !strict) {
                return true;
            }
            let mut go = |to: Value, more: bool| {
                if seen.insert((to, less || more)) {
                    work.push((to, less || more));
                }
            };
            let mut constant = |to: Value| {
                if let (Value::Int(n), Value::Int(m)) = (at, to)
                    && n <= m
                {
                    go(to, n < m);
                }
            };
            constant(upper);
            for (p, _) in &self.facts {
                if let Predicate::Compare(_, a, b) = p {
                    constant(*a);
                    constant(*b);
                }
            }
            for (p, _) in &self.facts {
                let Predicate::Compare(op, a, b) = *p else {
                    continue;
                };
                match op {
                    Compare::Lt if a == at => go(b, true),
                    Compare::Le if a == at => go(b, false),
                    Compare::Eq if a == at => go(b, false),
                    Compare::Eq if b == at => go(a, false),
                    _ => {}
                }
            }
        }
        false
    }

    pub(crate) fn proves(&self, test: Predicate, holds: bool) -> bool {
        let (test, holds) = normalized(test, holds);
        if self.facts.contains(&(test, holds)) {
            return true;
        }
        match test {
            Predicate::Compare(op, a, b) => {
                if let Some(ordering) = order(a, b) {
                    return cmp(op, ordering) == holds;
                }
                let strictly = |a, b| {
                    let ne = normalized(
                        Predicate::Compare(Compare::Ne, a, b),
                        true,
                    );
                    self.below(a, b, true)
                        || (self.facts.contains(&ne)
                            && self.below(a, b, false))
                };
                match op {
                    Compare::Eq => {
                        self.below(a, b, false)
                            && self.below(b, a, false)
                    }
                    Compare::Ne => {
                        self.below(a, b, true) || self.below(b, a, true)
                    }
                    Compare::Lt => strictly(a, b),
                    // A strict bound by the neighbour says the same.
                    Compare::Le => {
                        self.below(a, b, false)
                            || match (a, b) {
                                (Value::Int(n), _) if n > i128::MIN => {
                                    strictly(Value::Int(n - 1), b)
                                }
                                (_, Value::Int(n)) if n < i128::MAX => {
                                    strictly(a, Value::Int(n + 1))
                                }
                                _ => false,
                            }
                    }
                }
            }
            Predicate::NonZero(Value::Int(n)) => (n != 0) == holds,
            Predicate::Truth(Value::Bool(b)) => b == holds,
            Predicate::Is(place, variant) if !holds => {
                self.facts.iter().any(|f| {
                    matches!(f, (Predicate::Is(p, v), true)
                        if *p == place && *v != variant)
                })
            }
            _ => false,
        }
    }
}

type Cases = [Option<Known>; 2];

/// Value bindings kept sorted by id. Clones share the sorted list until a
/// write changes it.
#[derive(Clone, Debug, Default)]
struct Bindings(Rc<Vec<(BindingId, Value)>>);

impl PartialEq for Bindings {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0) || self.0 == other.0
    }
}

impl Eq for Bindings {}

impl Bindings {
    fn get(&self, binding: &BindingId) -> Option<&Value> {
        let at = self.0.binary_search_by_key(binding, |(b, _)| *b).ok()?;
        Some(&self.0[at].1)
    }

    fn insert(&mut self, binding: BindingId, value: Value) -> Option<Value> {
        match self.0.binary_search_by_key(&binding, |(b, _)| *b) {
            Ok(at) => {
                let old = self.0[at].1;
                if old != value {
                    Rc::make_mut(&mut self.0)[at].1 = value;
                }
                Some(old)
            }
            Err(at) => {
                Rc::make_mut(&mut self.0).insert(at, (binding, value));
                None
            }
        }
    }

    fn remove(&mut self, binding: &BindingId) -> Option<Value> {
        let at = self.0.binary_search_by_key(binding, |(b, _)| *b).ok()?;
        Some(Rc::make_mut(&mut self.0).remove(at).1)
    }

    fn assign(&mut self, binding: BindingId, value: Option<Value>) {
        let found = self.0.binary_search_by_key(&binding, |(b, _)| *b);
        match (found, value) {
            (Ok(at), Some(value)) => {
                if self.0[at].1 != value {
                    Rc::make_mut(&mut self.0)[at].1 = value;
                }
            }
            (Ok(at), None) => {
                Rc::make_mut(&mut self.0).remove(at);
            }
            (Err(at), Some(value)) => {
                Rc::make_mut(&mut self.0).insert(at, (binding, value));
            }
            (Err(_), None) => {}
        }
    }

    fn entry_or_insert(&mut self, binding: BindingId, value: Value) -> Value {
        match self.0.binary_search_by_key(&binding, |(b, _)| *b) {
            Ok(at) => self.0[at].1,
            Err(at) => {
                Rc::make_mut(&mut self.0).insert(at, (binding, value));
                value
            }
        }
    }

    fn retain(&mut self, mut keep: impl FnMut(&BindingId, &Value) -> bool) {
        if self.0.iter().all(|(b, v)| keep(b, v)) {
            return;
        }
        Rc::make_mut(&mut self.0).retain(|(b, v)| keep(b, v));
    }

    fn intersect(&mut self, other: &Self) {
        if Rc::ptr_eq(&self.0, &other.0) {
            return;
        }
        let mut kept = 0;
        let mut from = 0;
        for item in self.0.iter() {
            while from < other.0.len() && other.0[from].0 < item.0 {
                from += 1;
            }
            if from < other.0.len()
                && other.0[from].0 == item.0
                && other.0[from].1 == item.1
            {
                kept += 1;
            }
        }
        if kept == self.0.len() {
            return;
        }
        let items = Rc::make_mut(&mut self.0);
        let mut write = 0;
        let mut from = 0;
        for read in 0..items.len() {
            let item = items[read];
            while from < other.0.len() && other.0[from].0 < item.0 {
                from += 1;
            }
            if from < other.0.len()
                && other.0[from].0 == item.0
                && other.0[from].1 == item.1
            {
                items[write] = item;
                write += 1;
            }
        }
        items.truncate(write);
    }
}

/// Registers and bindings that a later read can still reach.
struct Live {
    regs: BTreeSet<Reg>,
    bindings: BTreeSet<BindingId>,
}

impl Live {
    fn value(&self, value: Value) -> bool {
        match value {
            Value::Reg(r) => self.regs.contains(&r),
            Value::Entry(b) => self.bindings.contains(&b),
            _ => true,
        }
    }

    fn place(&self, place: &Place) -> bool {
        match place.root {
            Root::Bound(b) => self.bindings.contains(&b),
            Root::Of(v) => self.value(v),
        }
    }

    fn add(&mut self, value: Value) {
        match value {
            Value::Reg(r) => {
                self.regs.insert(r);
            }
            Value::Entry(b) => {
                self.bindings.insert(b);
            }
            _ => {}
        }
    }

    fn add_place(&mut self, place: Place) {
        match place.root {
            Root::Bound(b) => {
                self.bindings.insert(b);
            }
            Root::Of(v) => self.add(v),
        }
    }

    /// A fact counts once any of its operands does. Literals do not decide.
    fn fact(&self, fact: &Predicate) -> bool {
        let literal =
            |v: Value| matches!(v, Value::Int(_) | Value::Bool(_));
        match *fact {
            Predicate::Compare(_, a, b) | Predicate::More(a, b) => {
                match (literal(a), literal(b)) {
                    (true, _) => self.value(b),
                    (_, true) => self.value(a),
                    _ => self.value(a) || self.value(b),
                }
            }
            Predicate::WithinList(v, p) | Predicate::WithinMap(v, p) => {
                !literal(v) && self.value(v) || self.place(&p)
            }
            Predicate::Present(v)
            | Predicate::NonZero(v)
            | Predicate::Truth(v) => self.value(v),
            Predicate::Is(p, _) => self.place(&p),
        }
    }

    fn add_fact(&mut self, fact: &Predicate) {
        match *fact {
            Predicate::Compare(_, a, b) | Predicate::More(a, b) => {
                self.add(a);
                self.add(b);
            }
            Predicate::WithinList(v, p) | Predicate::WithinMap(v, p) => {
                self.add(v);
                self.add_place(p);
            }
            Predicate::Present(v)
            | Predicate::NonZero(v)
            | Predicate::Truth(v) => self.add(v),
            Predicate::Is(p, _) => self.add_place(p),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct State {
    values: BTreeMap<Reg, Value>,
    bindings: Bindings,
    /// Where the aggregate in a register or a synthetic binding lives.
    places: BTreeMap<Reg, Place>,
    parked: BTreeMap<BindingId, Place>,
    /// Bindings behind reference bindings.
    views: BTreeMap<BindingId, BindingId>,
    /// Fresh aggregates that no place holds yet.
    owned: BTreeSet<Reg>,
    min_len: BTreeMap<Place, i128>,
    ranges: BTreeMap<Value, (Value, Value)>,
    tests: BTreeMap<Value, Fact>,
    pub(crate) known: Known,
    joined: BTreeMap<BindingId, Cases>,
    cases: BTreeMap<Value, Cases>,
}

impl State {
    fn value(&self, reg: Reg) -> Value {
        self.values.get(&reg).copied().unwrap_or(Value::Reg(reg))
    }

    pub(crate) fn place(&self, reg: Reg) -> Place {
        self.places
            .get(&reg)
            .copied()
            .unwrap_or_else(|| Place::of(self.value(reg)))
    }

    fn storage(&self, binding: BindingId) -> Place {
        Place::bound(
            self.views.get(&binding).copied().unwrap_or(binding),
        )
    }

    fn meet(&mut self, other: &Self, graph: &Graph, live: &BTreeSet<BindingId>) {
        fn intersect<K: Ord, V: Eq>(
            into: &mut BTreeMap<K, V>,
            from: &BTreeMap<K, V>,
        ) {
            into.retain(|k, v| from.get(k) == Some(v));
        }
        // A short-circuit or chain join can lose an unconditional fact while
        // keeping it on every predecessor where its result is true or present.
        let mut joined = BTreeMap::new();
        for b in live.iter().copied() {
            if self.bindings.get(&b).is_none()
                && !self.joined.contains_key(&b)
            {
                continue;
            }
            let Some(ty @ (Ty::Bool | Ty::Optional(..))) =
                graph.binding_types.get(&b)
            else {
                continue;
            };
            let (mine, theirs) =
                (self.bindings.get(&b), other.bindings.get(&b));
            let (saved, others) =
                (self.joined.get(&b), other.joined.get(&b));
            if theirs.is_none() && others.is_none() {
                continue;
            }
            if !graph.is_minted(b) && mine == theirs && saved == others {
                if let Some(cases) = saved {
                    joined.insert(b, cases.clone());
                }
                continue;
            }
            let present = matches!(ty, Ty::Optional(..));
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
                        a.intersect(&b);
                        Some(a)
                    }
                    (a, b) => a.or(b),
                }
            });
            joined.insert(b, cases);
        }
        self.joined = joined;
        intersect(&mut self.values, &other.values);
        self.bindings.intersect(&other.bindings);
        intersect(&mut self.places, &other.places);
        intersect(&mut self.parked, &other.parked);
        intersect(&mut self.views, &other.views);
        self.owned.retain(|r| other.owned.contains(r));
        intersect(&mut self.ranges, &other.ranges);
        intersect(&mut self.tests, &other.tests);
        intersect(&mut self.cases, &other.cases);
        self.known.intersect(&other.known);
        self.min_len.retain(|k, v| {
            let Some(&src) = other.min_len.get(k) else {
                return false;
            };
            *v = (*v).min(src);
            true
        });
    }

    /// Drops what no later read can reach, directly or through other facts.
    fn prune(
        &mut self,
        live_b: &BTreeSet<BindingId>,
        live_r: &BTreeSet<Reg>,
    ) {
        let mut live = Live { regs: live_r.clone(), bindings: live_b.clone() };
        loop {
            let before = live.regs.len() + live.bindings.len();
            for b in live.bindings.clone() {
                if let Some(v) = self.bindings.get(&b) {
                    live.add(*v);
                }
                if let Some(place) = self.parked.get(&b) {
                    live.add_place(*place);
                }
                if let Some(behind) = self.views.get(&b) {
                    live.bindings.insert(*behind);
                }
            }
            for r in live.regs.clone() {
                if let Some(v) = self.values.get(&r) {
                    live.add(*v);
                }
                if let Some(place) = self.places.get(&r) {
                    live.add_place(*place);
                }
            }
            for (place, value) in &self.known.contents {
                if live.place(place) {
                    live.add(*value);
                }
            }
            for (value, (from, to)) in &self.ranges {
                if live.value(*value) {
                    live.add(*from);
                    live.add(*to);
                }
            }
            for (value, (test, _)) in &self.tests {
                if live.value(*value) {
                    live.add_fact(test);
                }
            }
            for rule in &self.known.rules {
                for (fact, _) in rule.when.iter().chain([&rule.then]) {
                    live.add_fact(fact);
                }
            }
            // A bound can follow through values that are never read again.
            for (fact, _) in &self.known.facts {
                if live.fact(fact) {
                    live.add_fact(fact);
                }
            }
            if live.regs.len() + live.bindings.len() == before {
                break;
            }
        }
        self.values.retain(|r, _| live_r.contains(r));
        self.places.retain(|r, _| live_r.contains(r));
        self.tests.retain(|v, _| live.value(*v));
        self.cases.retain(|v, _| live.value(*v));
        self.ranges.retain(|v, _| live.value(*v));
        self.known.contents.retain(|p, _| live.place(p));
        self.owned.retain(|r| live.regs.contains(r));
        self.known.facts.retain(|(p, _)| live.fact(p));
    }

    // An SSA instruction in a loop defines a new dynamic value each time it runs.
    fn redefine(&mut self, reg: Reg) {
        let gone = |v: Value| match v {
            Value::Reg(r) | Value::Seen(r, _) => r == reg,
            _ => false,
        };
        let inside = |p: &Place| matches!(p.root, Root::Of(v) if gone(v));
        self.values.retain(|r, v| *r != reg && !gone(*v));
        self.bindings.retain(|_, v| !gone(*v));
        self.places.retain(|r, p| *r != reg && !inside(p));
        self.parked.retain(|_, p| !inside(p));
        self.owned.remove(&reg);
        self.min_len.retain(|p, _| !inside(p));
        self.ranges
            .retain(|r, (a, b)| !gone(*r) && !gone(*a) && !gone(*b));
        self.tests
            .retain(|v, (p, _)| !gone(*v) && !p.mentions(&gone));
        self.known.forget(&gone);
        self.cases.retain(|v, _| !gone(*v));
        for known in self
            .joined
            .values_mut()
            .chain(self.cases.values_mut())
            .flat_map(|c| c.iter_mut().flatten())
        {
            known.forget(&gone);
        }
    }

    /// Rewrites every described place. `None` drops what is known about it.
    fn rewrite(&mut self, to: &dyn Fn(Place) -> Option<Place>) {
        self.known.places(to);
        for known in self
            .joined
            .values_mut()
            .chain(self.cases.values_mut())
            .flat_map(|c| c.iter_mut().flatten())
        {
            known.places(to);
        }
        self.min_len = std::mem::take(&mut self.min_len)
            .into_iter()
            .filter_map(|(p, n)| Some((to(p)?, n)))
            .collect();
        self.tests = std::mem::take(&mut self.tests)
            .into_iter()
            .filter_map(|(v, (p, yes))| {
                Some((v, (p.rewritten(&|v| v, to)?, yes)))
            })
            .collect();
    }

    /// Moves a described aggregate to another place.
    fn relocate(&mut self, paths: &Paths, from: Place, to: Place) {
        let moved = |p: Place| paths.moved(p, from, to);
        self.rewrite(&|p| Some(moved(p)));
        for p in self.places.values_mut().chain(self.parked.values_mut())
        {
            *p = moved(*p);
        }
    }

    fn truth(&self, value: Value) -> Option<bool> {
        if let Value::Bool(b) = value {
            return Some(b);
        }
        let (test, positive) = self.test(value);
        if self.known.proves(test, positive) {
            Some(true)
        } else if self.known.proves(test, !positive) {
            Some(false)
        } else {
            None
        }
    }

    pub(crate) fn test(&self, value: Value) -> Fact {
        self.tests
            .get(&value)
            .copied()
            .unwrap_or((Predicate::Truth(value), true))
    }

    fn evidence(
        &self,
        value: Option<Value>,
        saved: Option<&Cases>,
        present: bool,
        yes: bool,
    ) -> Option<Known> {
        let mut known = self.known.clone();
        if let Some(v) = value {
            let (test, positive) = if present {
                (Predicate::Present(v), true)
            } else {
                self.test(v)
            };
            if known.proves(test, yes != positive)
                || (!present && self.truth(v) == Some(!yes))
            {
                return None;
            }
            if !self.assume_in(&mut known, (test, yes == positive), v, yes)
            {
                return None;
            }
            if !matches!(v, Value::Bool(_)) {
                let this = known.restated(v, Value::This);
                known.merge(this);
            }
        }
        if let Some(cases) = saved {
            known.merge(cases[usize::from(yes)].clone()?);
        }
        Some(known)
    }

    /// Adds a test answer and what the saved cases of its subject say.
    /// `false` when no path can give this answer.
    fn assume_in(
        &self,
        known: &mut Known,
        (test, holds): Fact,
        value: Value,
        yes: bool,
    ) -> bool {
        known.record(test, holds);
        let mut subjects = vec![(value, yes)];
        if let Predicate::Present(v) = test
            && v != value
        {
            subjects.push((v, holds));
        }
        for (subject, active) in subjects {
            let Some(cases) = self.cases.get(&subject) else {
                continue;
            };
            let Some(mut case) = cases[usize::from(active)].clone()
            else {
                return false;
            };
            let told = case.restated(Value::This, subject);
            case.forget(&|v| v == Value::This);
            known.merge(case);
            known.merge(told);
        }
        known.saturate();
        true
    }

    pub(crate) fn assume(&mut self, value: Value, holds: bool) {
        let (test, positive) = self.test(value);
        let mut known = std::mem::take(&mut self.known);
        known.record(Predicate::Truth(value), holds);
        self.assume_in(&mut known, (test, holds == positive), value, holds);
        self.known = known;
    }

    fn within_list(
        &self,
        paths: &Paths,
        index: Value,
        list: Place,
    ) -> bool {
        let zero = Value::Int(0);
        self.known.proves(Predicate::WithinList(index, list), true)
            || matches!(index, Value::Int(i) if i >= 0
                && self.min_len.get(&list).is_some_and(|n| i < *n))
            || (self
                .known
                .proves(Predicate::Compare(Compare::Le, zero, index), true)
                && self
                    .known
                    .contents
                    .get(&paths.step(list, LEN))
                    .is_some_and(|len| {
                        self.known.proves(
                            Predicate::Compare(Compare::Lt, index, *len),
                            true,
                        )
                    }))
    }

    pub(crate) fn suppose(&mut self, rules: Vec<Rule>) {
        self.known.rules.extend(rules);
        self.known.saturate();
    }

    /// Decides a fact, using list lengths for membership.
    pub(crate) fn holds(
        &self,
        paths: &Paths,
        (test, yes): Fact,
    ) -> bool {
        match test {
            Predicate::WithinList(index, list) if yes => {
                self.within_list(paths, index, list)
            }
            Predicate::Is(place, variant) if !yes => {
                if self.known.facts.contains(&(test, false)) {
                    return true;
                }
                self.known.facts.iter().any(|f| {
                    matches!(f, (Predicate::Is(p, v), true)
                        if *p == place && paths.disjoint(*v, variant))
                })
            }
            _ => self.known.proves(test, yes),
        }
    }
}

pub(crate) fn normalized(test: Predicate, holds: bool) -> Fact {
    use Compare::*;
    let Predicate::Compare(op, a, b) = test else {
        return (test, holds);
    };
    let (op, a, b) = match (op, holds) {
        (Eq, true) | (Ne, false) => (Eq, a.min(b), a.max(b)),
        (Ne, true) | (Eq, false) => (Ne, a.min(b), a.max(b)),
        (Lt, true) => (Lt, a, b),
        (Le, false) => (Lt, b, a),
        (Le, true) => (Le, a, b),
        (Lt, false) => (Le, b, a),
    };
    // Integers have no value between neighbours.
    let (op, a, b) = match (op, a, b) {
        (Lt, Value::Int(n), v) if n < i128::MAX => {
            (Le, Value::Int(n + 1), v)
        }
        (Lt, v, Value::Int(n)) if n > i128::MIN => {
            (Le, v, Value::Int(n - 1))
        }
        _ => (op, a, b),
    };
    (Predicate::Compare(op, a, b), true)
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

pub(crate) fn comparison(
    op: BinOp,
    a: Value,
    b: Value,
) -> Option<Predicate> {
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

/// Tracked as a value; every other type is tracked by its place.
pub fn valued(ty: Option<&Ty>) -> bool {
    scalar(ty) || matches!(ty, Some(Ty::Optional(..)))
}

/// A value that no write through an alias can change in part.
fn fixed(ty: Option<&Ty>) -> bool {
    match ty {
        Some(Ty::Optional(inner, _)) => fixed(Some(inner)),
        _ => scalar(ty),
    }
}

fn viewed(ty: Option<&Ty>) -> bool {
    matches!(ty, Some(Ty::Ref(_) | Ty::MutRef(_)))
}

pub(crate) struct Analysis<'a> {
    pub(crate) graph: &'a Graph,
    meta: &'a MirMeta,
    pub(crate) constant: &'a dyn Fn(&str) -> Option<Constant>,
    contracts: &'a Contracts,
    pub(crate) paths: Paths,
    /// Bindings that a pointer can reach.
    addressed: BTreeSet<BindingId>,
}

impl<'a> Analysis<'a> {
    pub(crate) fn new(
        graph: &'a Graph,
        meta: &'a MirMeta,
        constant: &'a dyn Fn(&str) -> Option<Constant>,
        contracts: &'a Contracts,
    ) -> Self {
        let defs: BTreeMap<Reg, &Op> = graph.blocks.iter()
            .flat_map(|b| &b.instrs)
            .filter_map(|instr| match instr {
                Instr::Set { dest, op, .. } => Some((*dest, op)),
                _ => None,
            }).collect();
        fn root_of(reg: Reg, defs: &BTreeMap<Reg, &Op>, seen: &mut BTreeSet<Reg>) -> Option<BindingId> {
            if !seen.insert(reg) { return None; }
            match defs.get(&reg)? {
                Op::Load { binding, .. } => Some(*binding),
                Op::Field { base, .. } | Op::Index { base, .. }
                | Op::Inside(base) | Op::WrapMaybe { value: base }
                | Op::FaultPart { value: base, .. } | Op::Widen { value: base }
                | Op::Fault { value: base, .. }
                | Op::Next { source: base, .. } => root_of(*base, defs, seen),
                Op::Unary { op: UnOp::Deref, value } => root_of(*value, defs, seen),
                _ => None,
            }
        }
        let mut addressed = BTreeSet::new();
        for instr in graph.blocks.iter().flat_map(|b| &b.instrs) {
            let Instr::Set { op, .. } = instr else { continue };
            match op {
                Op::Unary { op: UnOp::Addr | UnOp::AddrMut, value } => {
                    addressed.extend(root_of(*value, &defs, &mut BTreeSet::new()));
                }
                Op::MethodCall { base, name, .. } if name == "mut_ref" => {
                    addressed.extend(root_of(*base, &defs, &mut BTreeSet::new()));
                }
                _ => {}
            }
        }
        Self {
            graph,
            meta,
            constant,
            contracts,
            paths: Paths::default(),
            addressed,
        }
    }

    pub(crate) fn entry(&self) -> State {
        let mut s = State::default();
        for (b, _, ty) in &self.graph.params {
            if valued(Some(ty))
                && self.graph.binding_types.get(b).is_none_or(|t| t == ty)
            {
                s.bindings.insert(*b, Value::Entry(*b));
            }
        }
        s
    }

    fn ty(&self, r: Reg) -> Option<&Ty> {
        self.graph.reg_types.get(r.0 as usize)?.as_ref()
    }

    /// Value at `place`, named `fresh` when nothing described it before.
    pub(crate) fn read(
        &self,
        s: &mut State,
        place: Place,
        fresh: Value,
    ) -> Value {
        if let Some(v) = place
            .value()
            .or_else(|| s.known.contents.get(&place).copied())
        {
            return v;
        }
        s.known.contents.insert(place, fresh);
        if let Some((list, step)) = self.paths.last(place.path)
            && step == LEN
        {
            let list = Place { path: list, ..place };
            let least = s.min_len.get(&list).copied().unwrap_or(0);
            s.known.record(
                Predicate::Compare(Compare::Le, Value::Int(least), fresh),
                true,
            );
        }
        fresh
    }

    /// Describes a new part of an aggregate by the value written into it.
    fn put(&self, s: &mut State, place: Place, value: Reg) {
        if valued(self.ty(value)) {
            let v = s.value(value);
            let v = match self.ty(value) {
                Some(Ty::Bool) => s.truth(v).map_or(v, Value::Bool),
                _ => v,
            };
            s.known.contents.insert(place, v);
        } else if s.owned.remove(&value) {
            s.relocate(&self.paths, s.place(value), place);
        }
    }

    fn write(&self, s: &mut State) {
        self.invalidate(s, &|_| false);
        s.places.clear();
        s.parked.clear();
    }

    /// Drops facts about memory, except for places that `keep` proves apart.
    fn invalidate(&self, s: &mut State, keep: &dyn Fn(Place) -> bool) {
        // ponytail: without a proven alias partition, a write can touch any
        // collection or reference root.
        let owned = std::mem::take(&mut s.owned);
        s.rewrite(&|p| {
            let apart = match p.root {
                Root::Of(Value::Reg(r)) if owned.contains(&r) => true,
                Root::Of(_) => self.paths.pure(p.path),
                Root::Bound(_) => false,
            };
            (apart || keep(p)).then_some(p)
        });
        s.owned = owned;
        let kept = |b: &BindingId| {
            self.graph.is_minted(*b)
                || (!self.addressed.contains(b)
                    && fixed(self.graph.binding_types.get(b)))
        };
        s.bindings.retain(|b, _| kept(b));
        s.joined.retain(|b, _| kept(b));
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
            Op::Require(_) => Some(Reason::ContractUnmet),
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
                    && s.known.nonzero(s.value(right))
            }
            Op::Index { base, at } => {
                let owner = s.place(base);
                match self.ty(base).map(Ty::behind) {
                    Some(Ty::List(_))
                        if matches!(self.ty(at), Some(Ty::Int(_))) =>
                    {
                        s.within_list(&self.paths, s.value(at), owner)
                    }
                    Some(Ty::Map(..)) if scalar(self.ty(at)) => s
                        .known
                        .proves(
                            Predicate::WithinMap(s.value(at), owner),
                            true,
                        ),
                    _ => false,
                }
            }
            Op::Require(v) => s.truth(s.value(v)) == Some(true),
            _ => false,
        }
    }

    fn use_place(&self, s: &mut State, u: &crate::PlaceUse) {
        // Scalar copies are independent of their source. A moved aggregate or a
        // consumed projection may change any alias of its root.
        let ty = self.ty(u.value);
        let moves = match u.access {
            Access::Give
            | Access::Capture
            | Access::Letter
            | Access::ReturnCell => {
                ty.is_some_and(crate::lower::can_move)
            }
            Access::Take => {
                u.test.as_ref().is_none_or(crate::lower::can_move)
            }
            _ => false,
        };
        if !moves {
            return;
        }
        let from = s.place(u.value);
        // Nothing else can reach a temporary, so its move changes no place.
        if matches!(from.root, Root::Of(Value::Reg(r)) if s.owned.contains(&r))
        {
            return;
        }
        if !valued(ty) && matches!(from.root, Root::Bound(_)) {
            let to = Place::of(Value::Reg(u.value));
            s.relocate(&self.paths, from, to);
            s.places.insert(u.value, to);
            s.owned.insert(u.value);
        }
        self.invalidate(s, &|_| false);
        s.parked.clear();
    }

    fn uses(&self, s: &mut State, at: (BlockId, usize)) {
        if let Some(uses) = self.meta.place_uses.get(&(at.0.0, at.1)) {
            for u in uses {
                self.use_place(s, u);
            }
        }
    }

    fn transfer(
        &self,
        s: &mut State,
        instr: &Instr,
        at: (BlockId, usize),
    ) {
        match *instr {
            Instr::Set { dest, ref op, .. } => {
                s.redefine(dest);
                self.define(s, dest, op);
            }
            Instr::Store { binding, value, .. } => {
                self.store(s, binding, value, at);
            }
            Instr::Drop { binding, .. } => {
                self.write(s);
                s.bindings.remove(&binding);
            }
        }
    }

    fn store(
        &self,
        s: &mut State,
        binding: BindingId,
        value: Reg,
        at: (BlockId, usize),
    ) {
        let ty = self.ty(value);
        let bty = self.graph.binding_types.get(&binding);
        let atom = s.value(value);
        let stored = s.truth(atom).map_or(atom, Value::Bool);
        let from = s.place(value);
        if self.graph.is_minted(binding) {
            s.parked.remove(&binding);
            if !valued(ty) {
                s.parked.insert(binding, from);
            }
        } else if !fixed(bty) || !fixed(ty) {
            // The replacement already changed the storage it stores back.
            if !valued(ty) && from == s.storage(binding) {
                return;
            }
            if !matches!(
                self.meta.stores.get(&(at.0.0, at.1)),
                Some(StoreRole::Bind { .. } | StoreRole::BindByType)
            ) {
                self.write(s);
            }
            let to = Place::bound(binding);
            s.rewrite(&|p| (p.root != to.root).then_some(p));
            s.views.remove(&binding);
            if viewed(ty) {
                if let Root::Bound(behind) = from.root
                    && from.path == 0
                {
                    s.views.insert(binding, behind);
                }
            } else if !valued(ty)
                && matches!(from.root, Root::Of(Value::Reg(r))
                    if s.owned.contains(&r))
            {
                s.relocate(&self.paths, from, to);
            }
        }
        if let Root::Of(Value::Reg(r)) = from.root
            && !self.graph.is_minted(binding)
        {
            s.owned.remove(&r);
        }
        s.joined.remove(&binding);
        // Re-read an iteration counter under one symbolic name each time
        // the header executes, including the first trip with counter zero.
        let saved = (!self.meta.for_counters.contains(&binding)
            && bty == ty
            && valued(ty))
        .then_some(stored);
        s.bindings.assign(binding, saved);
    }

    fn define(&self, s: &mut State, dest: Reg, op: &Op) {
        let result = Value::Reg(dest);
        let ty = self.ty(dest);
        match op {
            Op::Const(text) => {
                let value = match ty {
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
                match ((self.constant)(name), ty) {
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
                        Some(Ty::Optional(..)),
                    ) => {
                        s.known.record(
                            Predicate::Present(result),
                            matches!(c, Constant::Present),
                        );
                    }
                    _ => {}
                }
            }
            Op::Load { binding, .. } => {
                if valued(ty) {
                    if self.graph.binding_types.get(binding) == ty {
                        let v = s.bindings.entry_or_insert(*binding, result);
                        s.values.insert(dest, v);
                        if let Some(cases) = s.joined.get(binding) {
                            s.cases.insert(v, cases.clone());
                        }
                    }
                } else if !self.graph.is_minted(*binding) {
                    s.places.insert(dest, s.storage(*binding));
                } else if let Some(&place) = s.parked.get(binding) {
                    s.places.insert(dest, place);
                }
            }
            Op::Field { base, name } => {
                let place = self.paths.step(s.place(*base), name);
                self.part(s, dest, place);
            }
            Op::Record { fields, .. } => {
                self.assemble(s, dest, fields, "");
            }
            Op::Variant { name, fields } => {
                let short = name.rsplit("::").next().unwrap_or(name);
                self.assemble(s, dest, fields, &format!("{short}."));
                let variant = self.paths.variant(name);
                s.known.record(
                    Predicate::Is(Place::of(result), variant),
                    true,
                );
            }
            Op::Is { value, variant } => {
                let test = Predicate::Is(
                    s.place(*value),
                    self.paths.variant(variant),
                );
                s.tests.insert(result, (test, true));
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
                        && ty == Some(&Ty::Int(w))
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
                    let (test, yes) = s.test(v);
                    s.tests.insert(result, (test, !yes));
                }
            }
            Op::Unary {
                op: UnOp::Neg,
                value,
            } => {
                if let (Some(Ty::Int(w)), Value::Int(n)) =
                    (ty, s.value(*value))
                    && let Some(n) = n.checked_neg()
                    && w.holds(n)
                {
                    s.values.insert(dest, Value::Int(n));
                }
            }
            Op::Within { at, list } => {
                if let Some(test) = self.member(s, *at, *list) {
                    s.tests.insert(result, (test, true));
                }
            }
            Op::Present(v)
                if matches!(self.ty(*v), Some(Ty::Optional(..))) =>
            {
                s.tests.insert(
                    result,
                    (Predicate::Present(s.value(*v)), true),
                );
            }
            Op::WrapMaybe { value } => {
                s.known.record(Predicate::Present(result), true);
                let place = self.paths.step(Place::of(result), PAYLOAD);
                self.put(s, place, *value);
                s.owned.insert(dest);
            }
            Op::Inside(value)
                if matches!((self.ty(*value), ty),
                    (Some(Ty::Optional(inner, _)), Some(ty))
                        if inner.as_ref() == ty) =>
            {
                let place =
                    self.paths.step(Place::of(s.value(*value)), PAYLOAD);
                self.part(s, dest, place);
            }
            Op::Fault { value, .. } => {
                s.known.record(Predicate::Present(result), false);
                if let (Some(vt), Some(Ty::Optional(_, faults))) =
                    (self.ty(*value), ty)
                    && let Some(atom) =
                        faults.types().find(|atom| *atom == vt)
                {
                    let step = format!("~{}", atom.key());
                    let place = self.paths.step(Place::of(result), &step);
                    self.put(s, place, *value);
                    let variant = self.paths.open_variant(
                        &step,
                        atom.mentions_var(None),
                    );
                    s.known.record(
                        Predicate::Is(Place::of(result), variant),
                        true,
                    );
                }
                s.owned.insert(dest);
            }
            Op::IsFault { value, fault } => {
                let name = fault
                    .as_deref()
                    .map_or_else(|| "~".to_string(), |key| format!("~{key}"));
                let open = fault.as_deref().is_some_and(|key| {
                    matches!(
                        self.ty(*value),
                        Some(Ty::Optional(_, faults))
                            if faults.types().any(|atom| {
                                atom.key() == key
                                    && atom.mentions_var(None)
                            })
                    )
                });
                let test = Predicate::Is(
                    s.place(*value),
                    self.paths.open_variant(&name, open),
                );
                s.tests.insert(result, (test, true));
            }
            Op::FaultPart { value, fault } => {
                let place = self.paths.step(
                    s.place(*value),
                    &format!("~{fault}"),
                );
                self.part(s, dest, place);
            }
            Op::Widen { value } => {
                let v = s.value(*value);
                s.values.insert(dest, v);
            }
            Op::EmptyMaybe { .. } => {
                s.known.record(Predicate::Present(result), false);
                s.known.record(
                    Predicate::Is(
                        Place::of(result),
                        self.paths.variant("~"),
                    ),
                    true,
                );
            }
            Op::List(items) => {
                let list = Place::of(result);
                let len = items.len() as i128;
                s.min_len.insert(list, len);
                s.known
                    .contents
                    .insert(self.paths.step(list, LEN), Value::Int(len));
                s.owned.insert(dest);
            }
            Op::Range {
                start,
                end: Some(end),
            } => {
                s.ranges
                    .insert(result, (s.value(*start), s.value(*end)));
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
            Op::Next { source, at, value: _ }
                if self.meta.for_steps.contains(&dest)
                    && matches!(
                        self.ty(*source),
                        Some(Ty::Range(_))
                    ) =>
            {
                let range = s.value(*source);
                let pos = s.value(*at);
                if let Some(&(start, end)) = s.ranges.get(&range)
                    && s.known.proves(Predicate::More(range, pos), true)
                {
                    for (op, a, b) in [
                        (Compare::Le, start, result),
                        (Compare::Lt, result, end),
                    ] {
                        s.known
                            .record(Predicate::Compare(op, a, b), true);
                    }
                }
            }
            Op::Next { source, value: false, .. }
                if self.meta.for_steps.contains(&dest)
                    && matches!(
                        self.ty(*source).map(Ty::behind),
                        Some(Ty::Map(..))
                    )
                    && scalar(self.ty(dest)) =>
            {
                s.known.record(
                    Predicate::WithinMap(result, s.place(*source)),
                    true,
                );
            }
            Op::MethodCall { base, name, args } => {
                self.method(s, dest, *base, name, args);
            }
            Op::Replace { base, path, value, .. } => {
                self.replace(s, dest, *base, path, *value);
            }
            // An opaque operation can write through arguments, captures, or cell
            // state.
            Op::WriteThrough { .. }
            | Op::CallValue { .. }
            | Op::Message { .. }
            | Op::Drain { .. }
            | Op::Create { .. } => self.write(s),
            Op::Call { callee, args } => {
                let contract = self.contracts.of(callee);
                let given: Vec<_> =
                    args.iter().map(|r| s.place(*r)).collect();
                let writes = match contract {
                    Some(c) => c.writes,
                    None => {
                        // Primitives and built-in constructors write
                        // nothing through their arguments.
                        let constructor =
                            crate::builtin_constructor(callee, Some(args.len()));
                        let primitive = crate::primitive(callee).is_some();
                        !(primitive || constructor)
                    }
                };
                if writes {
                    self.write(s);
                }
                s.owned.insert(dest);
                if let Some(c) = contract {
                    self.learn(
                        s,
                        c.ensures.iter().map(|(f, _)| f),
                        Some(dest),
                        &given,
                        dest,
                    );
                }
            }
            Op::Assert(value) | Op::Require(value) => {
                s.assume(s.value(*value), true)
            }
            _ => {}
        }
    }

    /// Defines `dest` as the part of an aggregate at `place`.
    fn part(&self, s: &mut State, dest: Reg, place: Place) {
        if valued(self.ty(dest)) {
            let v = self.read(s, place, Value::Reg(dest));
            s.values.insert(dest, v);
        } else {
            s.places.insert(dest, place);
        }
    }

    fn assemble(
        &self,
        s: &mut State,
        dest: Reg,
        fields: &[(String, Reg)],
        prefix: &str,
    ) {
        let whole = Place::of(Value::Reg(dest));
        for (name, value) in fields {
            let place =
                self.paths.step(whole, &format!("{prefix}{name}"));
            self.put(s, place, *value);
        }
        s.owned.insert(dest);
    }

    fn member(&self, s: &State, at: Reg, list: Reg) -> Option<Predicate> {
        let v = s.value(at);
        match self.ty(list).map(Ty::behind) {
            Some(Ty::List(_))
                if matches!(self.ty(at), Some(Ty::Int(_))) =>
            {
                Some(Predicate::WithinList(v, s.place(list)))
            }
            Some(Ty::Map(..)) if scalar(self.ty(at)) => {
                Some(Predicate::WithinMap(v, s.place(list)))
            }
            _ => None,
        }
    }

    fn replace(
        &self,
        s: &mut State,
        dest: Reg,
        base: Reg,
        path: &[Part],
        value: Reg,
    ) {
        let whole = s.place(base);
        let mut target = whole;
        let mut indexed = false;
        for part in path {
            match part {
                Part::Field(name) => {
                    target = self.paths.step(target, name);
                }
                Part::Index(_) => {
                    indexed = true;
                    break;
                }
            }
        }
        if let Root::Of(Value::Reg(r)) = whole.root {
            s.owned.remove(&r);
        }
        // Sibling fields of the written one keep their contents.
        self.invalidate(s, &|p| {
            p.root == whole.root
                && !self.paths.within(p, target)
                && !self.paths.within(target, p)
        });
        s.places.clear();
        s.parked.clear();
        if !indexed {
            self.put(s, target, value);
        }
        s.places.insert(dest, whole);
    }

    fn method(
        &self,
        s: &mut State,
        dest: Reg,
        base: Reg,
        name: &str,
        args: &[Reg],
    ) {
        let result = Value::Reg(dest);
        let place = s.place(base);
        let ty = self.ty(base).map(Ty::behind);
        let list = matches!(ty, Some(Ty::List(_)));
        let map = matches!(ty, Some(Ty::Map(..)));
        let len = self.paths.step(place, LEN);
        let zero = Value::Int(0);
        match name {
            "len" if (list || map || ty == Some(&Ty::Str))
                && args.is_empty() =>
            {
                let v = self.read(s, len, result);
                s.values.insert(dest, v);
            }
            "is_empty" if list || map => {
                let v = self.read(s, len, Value::Seen(dest, 0));
                s.tests.insert(
                    result,
                    (Predicate::Compare(Compare::Eq, v, zero), true),
                );
            }
            "ref" | "mut_ref" if viewed(self.ty(dest)) => {
                s.places.insert(dest, place);
            }
            "copy" if list || map => {
                let v = self.read(s, len, Value::Seen(dest, 0));
                let copy = Place::of(result);
                s.known.contents.insert(self.paths.step(copy, LEN), v);
                s.owned.insert(dest);
            }
            // Control goes on only with a value.
            "or_stop" if matches!(self.ty(base), Some(Ty::Optional(inner, _))
                if Some(&**inner) == self.ty(dest)) =>
            {
                let held = s.value(base);
                s.known.record(Predicate::Present(held), true);
                s.known.saturate();
                let place = self.paths.step(Place::of(held), PAYLOAD);
                self.part(s, dest, place);
            }
            // The answer about a list tells about its length or bounds.
            "first" | "last" | "at" if list && fixed(self.ty(dest)) => {
                let inside = match args {
                    [i] => Predicate::WithinList(s.value(*i), place),
                    _ => {
                        let v =
                            self.read(s, len, Value::Seen(dest, 0));
                        Predicate::Compare(Compare::Lt, zero, v)
                    }
                };
                let present = Predicate::Present(result);
                for yes in [false, true] {
                    let inside = normalized(inside, yes);
                    for (when, then) in [
                        ((present, yes), inside),
                        (inside, (present, yes)),
                    ] {
                        s.known.rules.insert(Rule { when: vec![when], then });
                    }
                }
                s.known.saturate();
            }
            // The saved slot of a key answers whether the key was in the map.
            "find~" if map => {
                if let [key] = args
                    && scalar(self.ty(*key))
                {
                    let key = s.value(*key);
                    let slot =
                        self.paths.step(Place::of(result), PAYLOAD);
                    s.known.contents.insert(slot, key);
                    for yes in [false, true] {
                        let was = Predicate::WithinMap(key, place);
                        if s.known.proves(was, yes) {
                            s.known
                                .record(Predicate::Present(result), yes);
                        }
                    }
                }
            }
            "leave~" => {
                s.known.record(Predicate::Present(result), false);
                let Some(Ty::Optional(_, faults)) =
                    self.ty(base)
                else {
                    return;
                };
                let base_place = s.place(base);
                let result_place = Place::of(result);
                let gone = s.known.proves(
                    Predicate::Present(s.value(base)),
                    false,
                );
                let named: Vec<_> = faults.types().collect();
                let only_named = faults.iter().count() == named.len()
                    && named.len() == 1;
                for atom in named {
                    let step = format!("~{}", atom.key());
                    let open = atom.mentions_var(None);
                    let variant =
                        self.paths.open_variant(&step, open);
                    let known = s.known.proves(
                        Predicate::Is(base_place, variant),
                        true,
                    ) || gone && only_named;
                    if !known {
                        continue;
                    }
                    let dest_variant =
                        self.paths.open_variant(&step, open);
                    s.known.record(
                        Predicate::Is(result_place, dest_variant),
                        true,
                    );
                    let from = self.paths.step(base_place, &step);
                    let to = self.paths.step(result_place, &step);
                    if from != to {
                        s.relocate(&self.paths, from, to);
                    }

                }
            }
            "or" if fixed(self.ty(base)) => {}
            _ => {
                if let Some(Ty::Data(data, _)) = ty
                    && self
                        .contracts
                        .of(&format!("{data}.{name}"))
                        .is_some_and(|c| !c.writes)
                {
                    return;
                }
                self.change(s, dest, base, name, args);
            }
        }
    }

    /// A method that can write. A known growth or rollback of the receiver is
    /// described after everything else is dropped.
    fn change(
        &self,
        s: &mut State,
        dest: Reg,
        base: Reg,
        name: &str,
        args: &[Reg],
    ) {
        use Compare::{Le, Lt};
        let place = s.place(base);
        let ty = self.ty(base).map(Ty::behind);
        let list = matches!(ty, Some(Ty::List(_)));
        let map = matches!(ty, Some(Ty::Map(..)));
        let len = self.paths.step(place, LEN);
        let slot = |r: &Reg| {
            self.paths.step(Place::of(s.value(*r)), PAYLOAD)
        };
        let mut told = Vec::new();
        let mut size = None;
        match (name, args) {
            ("push", _) if list => {
                let old = self.read(s, len, Value::Seen(dest, 0));
                let new = Value::Seen(dest, 1);
                size = Some(new);
                told.push((Predicate::Compare(Lt, old, new), true));
            }
            // Rollback cuts to the saved length only when the list is no
            // shorter by then.
            ("cut~", [n]) if list => {
                let n = s.value(*n);
                size = s.known.contents.get(&len).copied().filter(|v| {
                    s.known.proves(Predicate::Compare(Le, n, *v), true)
                });
                size = size.map(|_| n);
            }
            ("put" | "swap~", [key, _]) if map && scalar(self.ty(*key)) => {
                let key = s.value(*key);
                told.push((Predicate::WithinMap(key, place), true));
            }
            ("take~", [key]) if map && scalar(self.ty(*key)) => {
                let key = s.value(*key);
                told.push((Predicate::WithinMap(key, place), false));
            }
            // Rollback restores the slot unless the key left the map meanwhile.
            ("back~", [at, _]) if map => {
                if let Some(&key) = s.known.contents.get(&slot(at)) {
                    let inside = Predicate::WithinMap(key, place);
                    let was = Predicate::Present(s.value(*at));
                    for yes in [false, true] {
                        if s.known.proves(inside, true)
                            && s.known.proves(was, yes)
                        {
                            told.push((inside, yes));
                        }
                    }
                }
            }
            _ => {}
        }
        if let Root::Of(Value::Reg(r)) = place.root {
            s.owned.remove(&r);
        }
        self.write(s);
        if let Some(size) = size {
            s.known.contents.insert(len, size);
        }
        if list && name == "push" {
            s.min_len.insert(place, 1);
        }
        for (test, yes) in told {
            s.known.record(test, yes);
        }
    }

    pub(crate) fn edges(
        &self,
        at: BlockId,
        s: &State,
    ) -> Vec<(BlockId, State)> {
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
                self.use_place(state, u);
            }
        }
        edges
    }

    /// Runs a block to the point where its terminator reads the result.
    pub(crate) fn run(&self, id: BlockId, state: &mut State) {
        let block = &self.graph.blocks[id.0 as usize];
        for (i, instr) in block.instrs.iter().enumerate() {
            self.uses(state, (id, i));
            self.transfer(state, instr, (id, i));
        }
    }

    /// Follows a block to its successors.
    pub(crate) fn follow(
        &self,
        id: BlockId,
        mut state: State,
    ) -> Vec<(BlockId, State)> {
        self.run(id, &mut state);
        let end = self.graph.blocks[id.0 as usize].instrs.len();
        self.uses(&mut state, (id, end));
        self.edges(id, &state)
    }

    /// Stable facts at the start of every reachable block. `None` when the work
    /// budget runs out.
    pub(crate) fn solve(&self, start: State) -> Option<Solved> {
        let graph = self.graph;
        let mut entries = vec![None::<State>; graph.blocks.len()];
        entries[0] = Some(start.clone());
        let mut outgoing = vec![Vec::new(); graph.blocks.len()];
        let mut predecessors = vec![Vec::new(); graph.blocks.len()];
        for (b, live) in
            reachable_blocks(graph).into_iter().enumerate()
        {
            if live {
                for to in graph.after(BlockId(b as u32)) {
                    predecessors[to.0 as usize].push(b);
                }
            }
        }
        let live = crate::liveness::reachable(graph).into;
        let live_regs = crate::liveness::reachable_regs(graph);
        let mut queued = vec![false; graph.blocks.len()];
        let mut work = VecDeque::from([graph.entry()]);
        let mut budget = graph.blocks.len().saturating_mul(64);
        while let Some(id) = work.pop_front() {
            budget = budget.checked_sub(1)?;
            let b = id.0 as usize;
            queued[b] = false;
            let edges = entries[b]
                .clone()
                .map_or_else(Vec::new, |s| self.follow(id, s));
            if outgoing[b] == edges {
                continue;
            }
            outgoing[b] = edges;
            for to in graph.after(id) {
                let t = to.0 as usize;
                let mut input = (t == 0).then(|| start.clone());
                for (_, edge) in predecessors[t]
                    .iter()
                    .flat_map(|&p| &outgoing[p])
                    .filter(|(target, _)| *target == to)
                {
                    if let Some(state) = &mut input {
                        state.meet(edge, graph, &live[t]);
                    } else {
                        input = Some(edge.clone());
                    }
                }
                // The saved cases of a binding answer only when it is read. Each
                // holds a copy of every fact, so a dead one is dropped here.
                if let Some(state) = &mut input {
                    state.joined.retain(|b, _| live[t].contains(b));
                    state.prune(&live[t], &live_regs[t]);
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
        Some(Solved { entries, predecessors })
    }
}

pub(crate) struct Solved {
    pub(crate) entries: Vec<Option<State>>,
    pub(crate) predecessors: Vec<Vec<usize>>,
}

/// Analyze a typed body that knows no postconditions of its callees.
pub fn analyze(
    graph: &Graph,
    meta: &MirMeta,
    constant: &dyn Fn(&str) -> Option<Constant>,
) -> FactResult {
    analyze_with(graph, meta, constant, &Contracts::default())
}

/// Analyze a typed body. A failed verification or exhausted work budget supplies
/// no proof. Pass evaluated constants only when they are available at run time,
/// and only the contracts whose postconditions are proved.
pub fn analyze_with(
    graph: &Graph,
    meta: &MirMeta,
    constant: &dyn Fn(&str) -> Option<Constant>,
    contracts: &Contracts,
) -> FactResult {
    let analysis = Analysis::new(graph, meta, constant, contracts);
    let mut out = FactResult::default();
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
    if graph.reg_types.is_empty()
        || verify_graph_analysis(graph, None).is_err()
    {
        return out;
    }
    let mut start = analysis.entry();
    if graph.kind == "function"
        && let Some(contract) = contracts.of(&graph.name)
    {
        let fresh = Reg(u32::MAX);
        let params: Vec<_> = graph
            .params
            .iter()
            .map(|(b, _, ty)| {
                if valued(Some(ty)) {
                    Place::of(Value::Entry(*b))
                } else {
                    Place::bound(*b)
                }
            })
            .collect();
        analysis.learn(
            &mut start,
            contract.requires.iter(),
            None,
            &params,
            fresh,
        );
    }
    let Some(solved) = analysis.solve(start) else {
        return out;
    };

    // Replay the stable inputs once so an optimistic loop entry never decides a guard.
    for (b, entry) in solved.entries.into_iter().enumerate() {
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
            analysis.transfer(&mut state, instr, at);
        }
        analysis.uses(&mut state, (id, block.instrs.len()));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two lists with contents that differ at every step, and that both end in
    /// their own first cell: each level doubles the naive recursion, and the
    /// cycle never ends it.
    #[test]
    fn aliases_of_a_cyclic_structure_are_merged_once() {
        const LONG: u32 = 200;
        let paths = Paths::default();
        let node = |list: u32, at: u32| {
            Value::Entry(BindingId(2 * (at % LONG) + list))
        };
        let next = |v| paths.step(Place::of(v), "next");
        let start = Place::bound(BindingId(9999));
        let mut known = Known::default();
        known.contents.insert(start, node(0, 0));
        for list in [0, 1] {
            for at in 0..LONG {
                known.contents.insert(
                    next(node(list, at)),
                    node(list, at + 1),
                );
            }
        }
        known.record(Predicate::Truth(node(1, LONG - 1)), true);
        let mut other = Known::default();
        other.contents.insert(start, node(1, 0));
        known.merge(other);
        for at in 0..LONG {
            assert!(known.proves(
                Predicate::Compare(Compare::Eq, node(0, at), node(1, at)),
                true,
            ));
        }
        assert!(known
            .facts
            .contains(&(Predicate::Truth(node(0, LONG - 1)), true)));
    }

    #[test]
    fn named_fault_facts_are_exclusive_and_widen_keeps_them() {
        use crate::ir::{Block, End, RegionId};
        use crate::{FaultAtom, Faults};
        use fortis_diagnostics::Span;
        use fortis_tree::BindingId;

        let int = Ty::Int(IntWidth::signed(64));
        let atom_a = Ty::Data("A".into(), Vec::new());
        let atom_b = Ty::Data("B".into(), Vec::new());
        let ty_a = Ty::Optional(
            Box::new(int.clone()),
            Faults::from_atoms([FaultAtom::Type(atom_a.clone())]),
        );
        let ty_ab = Ty::Optional(
            Box::new(int.clone()),
            Faults::from_atoms([
                FaultAtom::Type(atom_a.clone()),
                FaultAtom::Type(atom_b.clone()),
            ]),
        );
        let at = Span::new(0, 0, 0);
        let g = Graph {
            kind: "function",
            name: "test".into(),
            blocks: vec![Block {
                instrs: vec![
                    Instr::Set {
                        dest: Reg(0),
                        op: Op::Const("1".into()),
                        span: at,
                    },
                    Instr::Set {
                        dest: Reg(1),
                        op: Op::Fault {
                            value: Reg(0),
                            cause: None,
                            site: 0,
                        },
                        span: at,
                    },
                    Instr::Set {
                        dest: Reg(2),
                        op: Op::Widen { value: Reg(1) },
                        span: at,
                    },
                ],
                end: End::Stop,
                region: RegionId(0),
            }],
            regions: vec![None],
            stepped: vec![],
            minted_from: 0,
            condition_calls: Default::default(),
            params: vec![],
            result: None,
            reg_types: vec![Some(atom_a.clone()), Some(ty_a), Some(ty_ab)],
            binding_types: BTreeMap::new(),
            site_ids: BTreeMap::new(),
        };
        let meta = MirMeta::default();
        let contracts = Contracts::default();
        let analysis = Analysis::new(&g, &meta, &|_| None, &contracts);
        let mut state = analysis.entry();
        for (i, instr) in g.blocks[0].instrs.iter().enumerate() {
            analysis.transfer(&mut state, instr, (BlockId(0), i));
        }
        let variant_a = analysis.paths.variant(&format!("~{}", atom_a.key()));
        let variant_b = analysis.paths.variant(&format!("~{}", atom_b.key()));
        assert!(state
            .known
            .proves(Predicate::Present(state.value(Reg(1))), false));
        assert!(state
            .known
            .proves(Predicate::Present(state.value(Reg(2))), false));
        assert!(state
            .known
            .proves(Predicate::Is(state.place(Reg(2)), variant_a), true));
        assert!(state
            .known
            .proves(Predicate::Is(state.place(Reg(2)), variant_b), false));
        assert!(!state
            .known
            .proves(Predicate::Is(state.place(Reg(2)), variant_b), true));

        let mut known = Known::default();
        let place = Place::bound(BindingId(1));
        known.record(Predicate::Is(place, variant_a), true);
        assert!(known.proves(Predicate::Is(place, variant_a), true));
        assert!(known.proves(Predicate::Is(place, variant_b), false));
        assert!(!known.proves(Predicate::Is(place, variant_b), true));
    }

    #[test]
    fn primitives_and_read_only_calls_keep_facts() {
        use crate::ir::{Block, End, RegionId};
        use fortis_diagnostics::Span;

        let at = Span::new(0, 0, 0);
        let keeps = |callee: &str, args: Vec<Reg>| {
            let graph = Graph {
                kind: "function",
                name: "test".into(),
                blocks: vec![Block {
                    instrs: vec![Instr::Set {
                        dest: Reg(2),
                        op: Op::Call { callee: callee.into(), args },
                        span: at,
                    }],
                    end: End::Stop,
                    region: RegionId(0),
                }],
                regions: vec![None],
                stepped: vec![],
                minted_from: 0,
                condition_calls: Default::default(),
                params: vec![],
                result: None,
                reg_types: vec![Some(Ty::Bool); 3],
                binding_types: BTreeMap::new(),
                site_ids: BTreeMap::new(),
            };
            let meta = MirMeta::default();
            let contracts = Contracts::default();
            let analysis =
                Analysis::new(&graph, &meta, &|_| None, &contracts);
            let mut state = analysis.entry();
            let place = Place::bound(BindingId(1));
            state.known.record(Predicate::Is(place, 1), true);
            analysis.transfer(
                &mut state,
                &graph.blocks[0].instrs[0],
                (BlockId(0), 0),
            );
            state.known.proves(Predicate::Is(place, 1), true)
        };
        assert!(keeps("fortis_utf8_byte_len", vec![Reg(0)]));
        assert!(keeps("Resource::bytes", vec![Reg(0)]));
        assert!(keeps("Map", Vec::new()));
        assert!(keeps("TreeMap", Vec::new()));
        assert!(keeps("Map::with_seed", vec![Reg(0)]));
        assert!(!keeps("print", vec![Reg(0)]));
        assert!(!keeps("bytes", vec![Reg(0)]));
        assert!(!keeps("Map", vec![Reg(0)]));
        assert!(!keeps("unknown_call", vec![Reg(0)]));
        assert!(!keeps("no_args_call", Vec::new()));
    }
}
