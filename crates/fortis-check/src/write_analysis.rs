//! Interprocedural analysis of writes to external state over typed MIR.
//!
//! Determines whether a function, method, constructor, or condition
//! (`requires`, `.when`) can mutate state supplied from outside through
//! `MutRef<T>`, `MutSpan<T>`, or the `state` receiver of a `mut` method.
//!
//! Design invariants:
//! - binding origin is keyed by `BindingId` rather than name text; `shadow`
//!   introduces a fresh binding;
//! - a cell owns its state memory for its lifetime, but each handler does not
//!   own the state's history: writes to `state` inside a `cell` handler are
//!   observable by other messages and count as `write` under `pure`,
//!   `idempotent`, and `parallel`, just like `entity`/`struct` methods;
//!   the `make` constructor builds a fresh `State` before publication (no `write`);
//! - missing origin information does not prove ownership: unknown bindings
//!   are treated as external (S7);
//! - a `for` loop element over a reference aliases the source memory and
//!   inherits its origin; an element of an owned list is owned;
//! - a value holding a mutable view (`~T`, record field, enum payload, list
//!   element) keeps its own storage and the origins of the views it holds;
//! - a module boundary is opaque: a call into another file sees only the callee's
//!   declared signature and the `(E)` declared at the call, never its body, and a
//!   missing signature counts as an unknown external write;
//! - within one module, call summaries are computed per strongly connected
//!   component in topological order, with a local fixed point for mutual
//!   recursion; summaries only grow, so iteration terminates;
//! - diagnostic call chains select the shortest path to a body with its own
//!   write, breaking ties lexicographically so explanations do not depend on
//!   traversal order.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use fortis_diagnostics::Span;
use fortis_graph::{BlockId, End, Graph, Instr, Layer, Op, Reg, StoreRole, reachable_blocks};
use fortis_tree::{
    BindingId, BindingKind, Capability, Caps, Expr, Function, InlineBlock, Program, Resolution,
    TypeKind, UnOp,
};

use crate::{
    ContractSpec, EffectParamId, EffectSubst, Signature, Ty, TypeInfo, Undone, capabilities, cost,
    mir::{MirBody, ProgramMir},
    reaches, requires_control_flow,
    types::{reaches_with_growth, Payloads},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ReceiverKind {
    ExternalEntity,
    CellState,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Origin {
    Owned(BindingId),
    BorrowedParam(usize),
    BorrowedReceiver(ReceiverKind),
    UnknownExternal,
}

impl Origin {
    fn is_external(self) -> bool {
        !matches!(self, Origin::Owned(_))
    }

    /// Whether a write here may land in the state of the handler's cell.
    fn is_state(self) -> bool {
        matches!(
            self,
            Origin::BorrowedReceiver(ReceiverKind::CellState) | Origin::UnknownExternal
        )
    }

    fn as_demand(self) -> Option<Demand> {
        match self {
            Origin::Owned(_) => None,
            Origin::BorrowedParam(i) => Some(Demand::Param(i)),
            Origin::BorrowedReceiver(_) => Some(Demand::Receiver),
            Origin::UnknownExternal => Some(Demand::Unknown),
        }
    }
}

type Origins = BTreeSet<Origin>;

/// Where a write through a value lands, and where the mutable views stored
/// inside it point. Writing a field of a record leaves the views it holds alone.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Reach {
    at: Origins,
    held: Origins,
}

impl Reach {
    /// Every place the value leads to, itself included.
    fn both(origins: Origins) -> Self {
        Self { at: origins.clone(), held: origins }
    }

    fn held(held: Origins) -> Self {
        Self { at: Origins::new(), held }
    }

    fn all(&self) -> Origins {
        self.at.union(&self.held).copied().collect()
    }

    fn extend(&mut self, other: &Self) {
        self.at.extend(&other.at);
        self.held.extend(&other.held);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Demand {
    Param(usize),
    Receiver,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct WriteSummary {
    pub written_params: BTreeSet<usize>,
    pub writes_receiver: bool,
    pub unknown_external_write: bool,
    /// Writes possible only when `WRITE` enters one of these effect parameters.
    pub(crate) conditional: BTreeMap<Demand, BTreeSet<EffectParamId>>,
}

impl WriteSummary {
    fn is_empty(&self) -> bool {
        self.written_params.is_empty()
            && !self.writes_receiver
            && !self.unknown_external_write
            && self.conditional.is_empty()
    }

    /// Records an unconditional write demand.
    fn add_unconditional(&mut self, demand: Demand) {
        match demand {
            Demand::Param(i) => {
                self.written_params.insert(i);
            }
            Demand::Receiver => self.writes_receiver = true,
            Demand::Unknown => self.unknown_external_write = true,
        }
    }

    /// Records a conditional write demand (subsumed if already unconditional).
    fn add_conditional(&mut self, demand: Demand, vars: &BTreeSet<EffectParamId>) {
        let known = match demand {
            Demand::Param(i) => self.written_params.contains(&i),
            Demand::Receiver => self.writes_receiver,
            Demand::Unknown => self.unknown_external_write,
        };
        if known || vars.is_empty() {
            self.add_unconditional(demand);
            return;
        }
        self.conditional
            .entry(demand)
            .or_default()
            .extend(vars.iter().copied());
    }
}

#[derive(Debug, Clone)]
struct CallEdge {
    at: Span,
    callee: String,
    callee_demand: Demand,
    caller_origins: Origins,
    boundary: bool,
    /// True when the write happens only if `WRITE` enters the parameter; such an edge is not itself proof of a write.
    conditional: bool,
}

#[derive(Default)]
struct BodyResult {
    summary: WriteSummary,
    own_external_write: Option<Span>,
    direct_demands: BTreeSet<Demand>,
    call_edges: Vec<CallEdge>,
    /// All bodies called by this body, whether or not the callee has a summary.
    /// Dependency ordering for recomputation is built from this set rather than
    /// from the write trace.
    targets: BTreeSet<String>,
    bindings: HashMap<BindingId, Reach>,
    /// Direct writes that may land in the state of a cell.
    state_writes: Vec<Span>,
}

/// Result of write analysis across all bodies in the program.
pub struct WriteAnalysis {
    summaries: HashMap<String, WriteSummary>,
    own_writes: HashMap<String, Span>,
    direct_demands: HashMap<String, BTreeSet<Demand>>,
    call_edges: HashMap<String, Vec<CallEdge>>,
    body_bindings: HashMap<String, HashMap<BindingId, Reach>>,
    state_writes: HashMap<String, Vec<Span>>,
    specs: HashMap<String, BodySpec>,
    interfaces: Interfaces,
    payloads: Payloads,
    /// Effect parameter `(E)` substitutions on call edges, needed to discharge conditional writes.
    substs: HashMap<(u32, u32, u32), EffectSubst>,
    mir: ProgramMir,
}

/// Write summary of every body as its signature declares it, with the file of
/// the module that owns the body.
type Interfaces = HashMap<String, (u32, WriteSummary)>;

#[derive(Default)]
struct BodySpec {
    key: String,
    /// Module that owns the body and its conditions. A field default built here
    /// is walked as code of the module that declares the type.
    file: u32,
    param_bindings: Vec<(Option<BindingId>, Ty)>,
    bounds: HashMap<String, Caps>,
    /// True when the body owns its receiver (constructor `make`). For
    /// `entity`/`struct` methods and `cell` handlers, writes to `state` are
    /// externally observable.
    receiver_owned: bool,
    receiver_kind: Option<ReceiverKind>,
    writes_receiver: bool,
    atomic: bool,
    /// The declared contract forbids writes, so calling a callback cannot write.
    forbids_write: bool,
}

/// Argument or receiver of a call: its origins and whether its type can carry
/// a mutable view after substitution.
type Passed = (Origins, bool);

struct Context<'a> {
    mir: &'a ProgramMir,
    cost: &'a cost::Cost<'a>,
    resolution: &'a Resolution,
    functions: &'a HashMap<&'a str, Signature>,
    types: &'a HashMap<String, TypeInfo>,
    payloads: &'a Payloads,
    interfaces: &'a Interfaces,
    substs: &'a HashMap<(u32, u32, u32), EffectSubst>,
}

impl WriteAnalysis {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn analyze(
        program: &Program,
        cost: &cost::Cost,
        resolution: &Resolution,
        mir: ProgramMir,
        functions: &HashMap<&str, Signature>,
        enums: &HashMap<String, Vec<String>>,
        types: &HashMap<String, TypeInfo>,
        payloads: &Payloads,
        substs: &HashMap<(u32, u32, u32), EffectSubst>,
    ) -> Self {
        let mut bodies = collect_bodies(program, resolution, functions, enums, types);
        bodies.sort_by(|a, b| a.key.cmp(&b.key));
        let body_index: HashMap<&str, usize> = bodies
            .iter()
            .enumerate()
            .map(|(i, b)| (b.key.as_str(), i))
            .collect();
        let interfaces: Interfaces = bodies
            .iter()
            .map(|spec| (spec.key.clone(), (spec.file, summary_of_signature(spec, types, payloads))))
            .collect();
        let ctx = Context {
            mir: &mir,
            cost,
            resolution,
            functions,
            types,
            payloads,
            interfaces: &interfaces,
            substs,
        };
        let summaries = fixpoint(&ctx, &bodies, &body_index);

        let mut own_writes = HashMap::new();
        let mut direct_demands = HashMap::new();
        let mut call_edges = HashMap::new();
        let mut body_bindings = HashMap::new();
        let mut state_writes = HashMap::new();
        for spec in &bodies {
            let res = eval_body(&ctx, spec, &summaries);
            if let Some(at) = res.own_external_write {
                own_writes.insert(spec.key.clone(), at);
            }
            direct_demands.insert(spec.key.clone(), res.direct_demands);
            call_edges.insert(spec.key.clone(), res.call_edges);
            body_bindings.insert(spec.key.clone(), res.bindings);
            state_writes.insert(spec.key.clone(), res.state_writes);
        }

        Self {
            summaries,
            own_writes,
            direct_demands,
            call_edges,
            body_bindings,
            state_writes,
            specs: bodies.into_iter().map(|spec| (spec.key.clone(), spec)).collect(),
            interfaces,
            payloads: payloads.clone(),
            substs: substs.clone(),
            mir,
        }
    }

    pub fn own_write(&self, body_key: &str) -> Option<Span> {
        self.own_writes.get(body_key).copied()
    }

    /// Call sites that may write cell `state` through `WriteAnalysis`.
    pub(crate) fn cell_state_call_writes(
        &self,
        body_key: &str,
        candidates: &[Span],
    ) -> Vec<(Span, String)> {
        let mut out: Vec<(Span, String)> = Vec::new();
        let Some(edges) = self.call_edges.get(body_key) else {
            return out;
        };
        for edge in edges {
            if !candidates.contains(&edge.at) {
                continue;
            }
            if !edge.caller_origins.iter().any(|o| o.is_state()) {
                continue;
            }
            if out.iter().any(|(at, _)| *at == edge.at) {
                continue;
            }
            out.push((edge.at, edge.callee.clone()));
        }
        out
    }

    /// Writes to `state` that would survive a fault of the handler: the call or
    /// the write is not in `undone`, and the handler may still answer a fault
    /// after it. A call comes with the name of the function it enters.
    pub(crate) fn lasting_state_writes(
        &self,
        body_key: &str,
        undone: &Undone,
    ) -> Vec<(Span, Option<&str>)> {
        let Some(body) = self.mir.bodies.get(body_key) else {
            return Vec::new();
        };
        let graph = &body.graph;
        let failing = faults_ahead(graph, None);
        let lasts = |at: Span| {
            let covered = undone.writes.contains(&at)
                || undone.blocks.iter().any(|b| {
                    b.span.file == at.file && b.span.start <= at.start && at.end <= b.span.end
                });
            !covered
                && graph.blocks.iter().enumerate().any(|(i, block)| {
                    failing[i]
                        && block.instrs.iter().enumerate().any(|(j, instr)| match instr {
                            Instr::Set { dest, op, span } if *span == at => match op {
                                // An absent answer of `pop` and `remove` means that
                                // this very call has changed nothing.
                                Op::MethodCall { name, .. }
                                    if matches!(name.as_str(), "pop" | "take~") =>
                                {
                                    repeats(graph, i) || faults_ahead(graph, Some(*dest))[i]
                                }
                                // The way out with a fault shares the span of its value.
                                Op::MethodCall { name, .. } => name != "leave~",
                                Op::Load { .. } | Op::Present(_) | Op::Inside(_) => false,
                                _ => true,
                            },
                            Instr::Store { span, .. } if *span == at => {
                                let role = body.meta.stores.get(&(i as u32, j));
                                matches!(role, Some(StoreRole::Assign))
                            }
                            _ => false,
                        })
                })
        };
        let own = self.state_writes[body_key].iter().map(|at| (*at, None));
        let calls = self.call_edges[body_key]
            .iter()
            .filter(|edge| edge.caller_origins.iter().any(|o| o.is_state()))
            .map(|edge| (edge.at, Some(edge.callee.as_str())));
        let mut out: Vec<(Span, Option<&str>)> = Vec::new();
        for (at, callee) in own.chain(calls) {
            if lasts(at) && !out.iter().any(|(seen, _)| *seen == at) {
                out.push((at, callee));
            }
        }
        out
    }

    /// Direct writes to `state` in the first block of a transactional `match`
    /// that the shape of the code did not show, such as one through a view
    /// answered by `find`.
    pub(crate) fn unseen_state_writes(&self, body_key: &str, undone: &Undone) -> Vec<Span> {
        let within = |spans: &[Span], at: Span| {
            spans.iter().any(|s| s.file == at.file && s.start <= at.start && at.end <= s.end)
        };
        self.state_writes
            .get(body_key)
            .into_iter()
            .flatten()
            .copied()
            .filter(|at| {
                within(&undone.matched, *at)
                    && !within(&undone.undos, *at)
                    && !undone.judged.contains(at)
            })
            .collect()
    }

    /// Returns the shortest call path `[start, ..., writer]` to a body with its
    /// own write, breaking ties lexicographically for deterministic diagnostics.
    pub fn callee_write(&self, body_key: &str) -> Option<(Vec<String>, Span)> {
        if self.own_writes.contains_key(body_key) {
            return None;
        }
        let edges = self.call_edges.get(body_key)?;
        let mut best: Option<(Vec<String>, Span)> = None;
        for edge in edges {
            if edge.conditional || !edge.caller_origins.iter().any(|o| o.is_external()) {
                continue;
            }
            let tail = if edge.boundary {
                vec![edge.callee.clone()]
            } else {
                let Some(tail) = self.shortest_writer(&edge.callee, edge.callee_demand) else {
                    continue;
                };
                tail
            };
            let mut path = Vec::with_capacity(1 + tail.len());
            path.push(body_key.to_string());
            path.extend(tail);
            let at_key = (edge.at.file, edge.at.start, edge.at.end);
            let better = match &best {
                None => true,
                Some((p, prev_at)) => {
                    let prev_key = (prev_at.file, prev_at.start, prev_at.end);
                    (path.len(), &path, at_key) < (p.len(), p, prev_key)
                }
            };
            if better {
                best = Some((path, edge.at));
            }
        }
        best
    }

    /// Searches for an external write inside a `requires ...` condition.
    pub fn requires_write(
        &self,
        f: &Function,
        cond: &Expr,
        cost: &cost::Cost,
        resolution: &Resolution,
        functions: &HashMap<&str, Signature>,
        types: &HashMap<String, TypeInfo>,
    ) -> Option<(Span, Option<String>)> {
        if requires_control_flow(cond, "`requires`").is_some() {
            return None;
        }
        let mir = self.mir.requires.get(cond.id)?;
        let mut initial = HashMap::new();
        for (i, p) in f.params.iter().enumerate() {
            if let Some(id) = resolution.declared_at(p.name_span, &p.name) {
                initial.insert(id, Reach::both(BTreeSet::from([Origin::BorrowedParam(i)])));
            }
        }
        let ctx = Context {
            mir: &self.mir,
            cost,
            resolution,
            functions,
            types,
            payloads: &self.payloads,
            interfaces: &self.interfaces,
            substs: &self.substs,
        };
        let unlisted = BodySpec { file: f.body.span.file, ..Default::default() };
        let spec = self.specs.get(f.name.as_str()).unwrap_or(&unlisted);
        let mut walker = MirWalker::new(
            &ctx,
            &self.summaries,
            initial,
            None,
            spec,
        );
        walker.run_mir_fixpoint(mir, None, spec.file);
        walker.first_external_effect()
    }

    /// Searches for an external write inside a `.when { |...| body }` condition.
    pub fn when_write(
        &self,
        enclosing_key: &str,
        block: &InlineBlock,
        cost: &cost::Cost,
        resolution: &Resolution,
        functions: &HashMap<&str, Signature>,
        types: &HashMap<String, TypeInfo>,
    ) -> Option<(Span, Option<String>)> {
        let mir = self.mir.whens.get(block.body.id)?;
        let initial = self
            .body_bindings
            .get(enclosing_key)
            .cloned()
            .unwrap_or_default();
        let ctx = Context {
            mir: &self.mir,
            cost,
            resolution,
            functions,
            types,
            payloads: &self.payloads,
            interfaces: &self.interfaces,
            substs: &self.substs,
        };
        let unlisted = BodySpec { file: block.body.span.file, ..Default::default() };
        let spec = self.specs.get(enclosing_key).unwrap_or(&unlisted);
        let mut local_ids = BTreeSet::new();
        for (name, span) in &block.params {
            if let Some(id) = resolution.declared_at(*span, name) {
                local_ids.insert(id);
            }
        }
        let mut walker = MirWalker::new(
            &ctx,
            &self.summaries,
            initial,
            Some(local_ids),
            spec,
        );
        for (name, span) in &block.params {
            if let Some(id) = resolution.declared_at(*span, name) {
                walker
                    .bindings
                    .entry(id)
                    .or_insert_with(|| Reach {
                        at: BTreeSet::from([Origin::Owned(id)]),
                        ..Default::default()
                    });
            }
        }
        walker.run_mir_fixpoint(mir, None, spec.file);
        walker.first_external_effect()
    }

    /// Searches for an external write inside a sort key expression.
    pub fn key_write(
        &self,
        enclosing_key: &str,
        key: &Expr,
        local: Option<BindingId>,
        cost: &cost::Cost,
        resolution: &Resolution,
        functions: &HashMap<&str, Signature>,
        types: &HashMap<String, TypeInfo>,
    ) -> Option<(Span, Option<String>)> {
        let mir = self.mir.whens.get(key.id)?;
        let initial = self
            .body_bindings
            .get(enclosing_key)
            .cloned()
            .unwrap_or_default();
        let ctx = Context {
            mir: &self.mir,
            cost,
            resolution,
            functions,
            types,
            payloads: &self.payloads,
            interfaces: &self.interfaces,
            substs: &self.substs,
        };
        let unlisted = BodySpec { file: key.span.file, ..Default::default() };
        let spec = self.specs.get(enclosing_key).unwrap_or(&unlisted);
        let mut local_ids = BTreeSet::new();
        if let Some(id) = local {
            local_ids.insert(id);
        }
        let mut walker = MirWalker::new(
            &ctx,
            &self.summaries,
            initial,
            Some(local_ids),
            spec,
        );
        if let Some(id) = local {
            walker.bindings.entry(id).or_insert_with(|| Reach {
                at: BTreeSet::from([Origin::Owned(id)]),
                ..Default::default()
            });
        }
        walker.run_mir_fixpoint(mir, None, spec.file);
        walker.first_external_effect()
    }

    fn shortest_writer(&self, start_callee: &str, start_demand: Demand) -> Option<Vec<String>> {
        type State = (String, Demand, bool);
        let mut prev: HashMap<State, State> = HashMap::new();
        let mut seen = BTreeSet::new();
        let mut queue = VecDeque::new();
        let root = (start_callee.to_string(), start_demand, false);
        seen.insert(root.clone());
        queue.push_back(root);
        while let Some((node, demand, boundary)) = queue.pop_front() {
            if boundary
                || self
                    .direct_demands
                    .get(&node)
                    .is_some_and(|d| d.contains(&demand))
            {
                let mut path = vec![node.clone()];
                let mut cur = (node, demand, boundary);
                while let Some(p) = prev.get(&cur) {
                    path.push(p.0.clone());
                    cur = p.clone();
                }
                path.reverse();
                return Some(path);
            }
            let Some(edges) = self.call_edges.get(&node) else {
                continue;
            };
            let mut nexts: Vec<&CallEdge> = edges
                .iter()
                .filter(|e| {
                    !e.conditional
                        && e.caller_origins
                            .iter()
                            .filter_map(|o| o.as_demand())
                            .any(|d| d == demand)
                })
                .collect();
            nexts.sort_by(|a, b| (&a.callee, a.callee_demand).cmp(&(&b.callee, b.callee_demand)));
            for edge in nexts {
                let state = (edge.callee.clone(), edge.callee_demand, edge.boundary);
                if seen.insert(state.clone()) {
                    prev.insert(state.clone(), (node.clone(), demand, boundary));
                    queue.push_back(state);
                }
            }
        }
        None
    }
}

fn eval_body(
    ctx: &Context,
    spec: &BodySpec,
    summaries: &HashMap<String, WriteSummary>,
) -> BodyResult {
    let mut initial = HashMap::new();
    for (i, (id, ty)) in spec.param_bindings.iter().enumerate() {
        let Some(id) = id else { continue };
        let own = Origin::BorrowedParam(i);
        let reach = Reach {
            at: BTreeSet::from([if ty.is_borrowed_mut_or_opt() { own } else { Origin::Owned(*id) }]),
            held: may_mutate(ty, ctx.types, ctx.payloads, &spec.bounds)
                .then_some(own)
                .into_iter()
                .collect(),
        };
        initial.insert(*id, reach);
    }
    let mut walker = MirWalker::new(ctx, summaries, initial, None, spec);
    if let Some(mir) = ctx.mir.bodies.get(&spec.key) {
        walker.run_mir_fixpoint(mir, None, spec.file);
    }
    walker.finish()
}

/// Whether control may come back to the block after leaving it.
fn repeats(graph: &Graph, block: usize) -> bool {
    let mut seen = vec![false; graph.blocks.len()];
    let mut todo = vec![block];
    while let Some(from) = todo.pop() {
        for next in graph.after(BlockId(from as u32)) {
            let next = next.0 as usize;
            if next == block {
                return true;
            }
            if !std::mem::replace(&mut seen[next], true) {
                todo.push(next);
            }
        }
    }
    false
}

/// For each block, whether the body may still answer a fault once the block has
/// run. A branch on the presence of a value known to be there, or known to be a
/// fault, has one way out; `sure` is a value the caller knows to be there.
fn faults_ahead(graph: &Graph, sure: Option<Reg>) -> Vec<bool> {
    let mut made: BTreeMap<Reg, &Op> = BTreeMap::new();
    let mut stores: BTreeMap<BindingId, Vec<Reg>> = BTreeMap::new();
    for instr in graph.blocks.iter().flat_map(|b| &b.instrs) {
        match instr {
            Instr::Set { dest, op, .. } => {
                made.insert(*dest, op);
            }
            Instr::Store { binding, value, .. } => {
                stores.entry(*binding).or_default().push(*value);
            }
            Instr::Drop { .. } => {}
        }
    }
    // Whether the value may be present and whether it may be a fault.
    let outcomes = |reg: Reg| {
        let (mut present, mut fault) = (false, false);
        let mut seen = BTreeSet::new();
        let mut todo = vec![reg];
        while let Some(reg) = todo.pop() {
            if !seen.insert(reg) {
                continue;
            }
            match made.get(&reg) {
                _ if sure == Some(reg) => present = true,
                Some(Op::WrapMaybe { .. }) => present = true,
                Some(Op::EmptyMaybe { .. } | Op::Fault { .. }) => fault = true,
                Some(Op::Widen { value }) => todo.push(*value),
                Some(Op::Load { binding, .. }) if stores.contains_key(binding) => {
                    todo.extend(&stores[binding]);
                }
                _ => return (true, true),
            }
        }
        (present, fault)
    };
    let optional = matches!(graph.result, Some(Ty::Optional(..)));
    let mut ahead = vec![false; graph.blocks.len()];
    loop {
        let mut changed = false;
        for (i, block) in graph.blocks.iter().enumerate().rev() {
            let at = |b: &BlockId| ahead[b.0 as usize];
            let next = match &block.end {
                End::Goto(b) => at(b),
                End::Branch { cond, then, other } => {
                    let (present, fault) = match made.get(cond) {
                        Some(Op::Present(value)) => outcomes(*value),
                        _ => (true, true),
                    };
                    present && at(then) || fault && at(other)
                }
                End::Return(Some(value)) => optional && outcomes(*value).1,
                End::Return(None) | End::Stop => false,
            };
            if next && !ahead[i] {
                ahead[i] = true;
                changed = true;
            }
        }
        if !changed {
            return ahead;
        }
    }
}

/// Whether a value of `ty` can reach a mutable view: directly, behind `~`, in a
/// collection, in a record field, or in an enum payload.
///
/// A type parameter counts unless one of its bounds excludes views, and so does a
/// declaration the checker cannot see.
pub(crate) fn may_mutate(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
    bounds: &HashMap<String, Caps>,
) -> bool {
    reaches(ty, types, payloads, &|t| match t {
        Ty::MutRef(_) | Ty::MutSpan(_) | Ty::MutPtr(_) => true,
        Ty::Var(name) => !bounds.get(name).is_some_and(|caps| {
            [Capability::Ordered, Capability::Copyable, Capability::Printable]
                .into_iter()
                .any(|cap| caps.has(cap))
        }),
        Ty::Data(name, _) => !types.contains_key(name),
        _ => false,
    })
}

/// Effect parameters under which calling a callback writes: `None` when its type
/// rules writes out, an empty set when it may always write.
fn callback_write(sig: Option<&fortis_graph::FnType>) -> Option<BTreeSet<EffectParamId>> {
    let Some(sig) = sig else {
        return Some(BTreeSet::new());
    };
    let writes = match sig.trace() {
        Some(trace) if trace.settled => {
            !trace.vars.is_empty() || trace.mask.contains(crate::contracts::write_bit())
        }
        _ => !sig.forbids(crate::WRITE),
    };
    writes.then(|| sig.trace_vars().collect())
}

/// The whole interface of a body across a module boundary, read from its
/// signature alone.
fn summary_of_signature(
    spec: &BodySpec,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
) -> WriteSummary {
    let mut summary = WriteSummary {
        written_params: spec
            .param_bindings
            .iter()
            .enumerate()
            .filter(|(_, (_, ty))| may_mutate(ty, types, payloads, &spec.bounds))
            .map(|(i, _)| i)
            .collect(),
        writes_receiver: spec.writes_receiver,
        unknown_external_write: spec.atomic,
        conditional: Default::default(),
    };
    if !spec.forbids_write {
        let mut callbacks = Vec::new();
        for (_, ty) in &spec.param_bindings {
            reaches_with_growth(ty, types, payloads, false, false, &mut |t| {
                if let Ty::Fn(sig) = t {
                    callbacks.extend(callback_write(Some(sig)));
                }
                false
            });
        }
        for vars in callbacks {
            summary.add_conditional(Demand::Unknown, &vars);
        }
    }
    summary
}

/// Computes summaries for all bodies to a fixed point per strongly connected component.
fn fixpoint(
    ctx: &Context,
    bodies: &[BodySpec],
    body_index: &HashMap<&str, usize>,
) -> HashMap<String, WriteSummary> {
    let mut summaries: HashMap<String, WriteSummary> = bodies
        .iter()
        .map(|b| (b.key.clone(), WriteSummary::default()))
        .collect();
    let mut targets_of: HashMap<String, BTreeSet<String>> = HashMap::new();
    for spec in bodies {
        let res = eval_body(ctx, spec, &summaries);
        let targets: BTreeSet<String> = res
            .targets
            .into_iter()
            .filter(|t| summaries.contains_key(t))
            .collect();
        targets_of.insert(spec.key.clone(), targets);
    }
    for scc in tarjan_scc(&targets_of, bodies) {
        let self_loop = scc.iter().any(|k| targets_of[k].contains(k));
        if scc.len() == 1 && !self_loop {
            let spec = &bodies[body_index[scc[0].as_str()]];
            let next = eval_body(ctx, spec, &summaries).summary;
            summaries.insert(scc[0].clone(), next);
        } else {
            let mut members = scc;
            members.sort();
            loop {
                let mut changed = false;
                for key in &members {
                    let spec = &bodies[body_index[key.as_str()]];
                    let next = eval_body(ctx, spec, &summaries).summary;
                    let cur = summaries.get_mut(key).expect("summary");
                    if *cur != next {
                        *cur = next;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
    }
    summaries
}

struct MirWalker<'a> {
    ctx: &'a Context<'a>,
    summaries: &'a HashMap<String, WriteSummary>,
    spec: &'a BodySpec,
    /// Module of the code being walked: `spec.file`, or the type's own module
    /// inside a field default.
    file: u32,
    bindings: HashMap<BindingId, Reach>,
    state_writes: Vec<Span>,
    local_ids: Option<BTreeSet<BindingId>>,
    own_external_write: Option<Span>,
    direct_demands: BTreeSet<Demand>,
    call_edges: Vec<CallEdge>,
    call_targets: BTreeSet<String>,
    written_summary: WriteSummary,
    first_ext_call: Option<(Span, String)>,
    /// Default field expressions currently being unfolded (guards against `E4040` cycles).
    unfolding: Vec<(String, String)>,
}

impl<'a> MirWalker<'a> {
    fn new(
        ctx: &'a Context<'a>,
        summaries: &'a HashMap<String, WriteSummary>,
        bindings: HashMap<BindingId, Reach>,
        local_ids: Option<BTreeSet<BindingId>>,
        spec: &'a BodySpec,
    ) -> Self {
        Self {
            ctx,
            summaries,
            spec,
            file: spec.file,
            bindings,
            state_writes: Vec::new(),
            local_ids,
            own_external_write: None,
            direct_demands: BTreeSet::new(),
            call_edges: Vec::new(),
            call_targets: BTreeSet::new(),
            written_summary: WriteSummary::default(),
            first_ext_call: None,
            unfolding: Vec::new(),
        }
    }

    /// Walks `body` until bindings and registers settle, adding its effects to
    /// those already found. Calls are resolved from `owner_file`, the module the
    /// body is written in.
    fn run_mir_fixpoint(&mut self, body: &MirBody, override_at: Option<Span>, owner_file: u32) {
        let caller_file = std::mem::replace(&mut self.file, owner_file);
        let reachable = reachable_blocks(&body.graph);
        let carried_pairs: BTreeSet<(BindingId, Reg)> = body
            .graph
            .stepped
            .iter()
            .filter(|s| s.layer == Layer::Carried)
            .map(|s| (s.binding, s.value))
            .collect();
        let mut reg_reach: BTreeMap<Reg, Reach> = BTreeMap::new();
        let mut empty_carry_regs: BTreeSet<Reg> = BTreeSet::new();
        let mut reg_load_binding: BTreeMap<Reg, BindingId> = BTreeMap::new();
        let own_external_write = self.own_external_write;
        let direct_demands = self.direct_demands.clone();
        let call_edges = self.call_edges.len();
        let call_targets = self.call_targets.clone();
        let written_summary = self.written_summary.clone();
        let first_ext_call = self.first_ext_call.clone();
        loop {
            let before_bindings = self.bindings.clone();
            let before_regs = reg_reach.clone();
            self.walk_mir_pass(
                body,
                &reachable,
                &carried_pairs,
                override_at,
                &mut reg_reach,
                &mut empty_carry_regs,
                &mut reg_load_binding,
            );
            if self.bindings == before_bindings && reg_reach == before_regs {
                break;
            }
            self.own_external_write = own_external_write;
            self.direct_demands.clone_from(&direct_demands);
            self.call_edges.truncate(call_edges);
            self.call_targets.clone_from(&call_targets);
            self.written_summary.clone_from(&written_summary);
            self.first_ext_call.clone_from(&first_ext_call);
        }
        self.file = caller_file;
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_mir_pass(
        &mut self,
        body: &MirBody,
        reachable: &[bool],
        carried_pairs: &BTreeSet<(BindingId, Reg)>,
        override_at: Option<Span>,
        reg_reach: &mut BTreeMap<Reg, Reach>,
        empty_carry_regs: &mut BTreeSet<Reg>,
        reg_load_binding: &mut BTreeMap<Reg, BindingId>,
    ) {
        let graph = &body.graph;
        let reg_ty = |r: Reg| -> Option<&Ty> {
            graph.reg_types.get(r.0 as usize).and_then(Option::as_ref)
        };
        for (b_idx, block) in graph.blocks.iter().enumerate() {
            if !reachable[b_idx] {
                continue;
            }
            let b_u32 = b_idx as u32;
            for (i_idx, instr) in block.instrs.iter().enumerate() {
                if graph.condition_calls.contains_key(&(b_u32, i_idx)) {
                    continue;
                }
                match instr {
                    Instr::Set { dest, op, span } => {
                        let call_at = override_at.unwrap_or(*span);
                        let dest_ty = reg_ty(*dest);
                        let is_view = dest_ty.is_some_and(Ty::is_borrowed_mut_or_opt);
                        let holds = dest_ty.is_some_and(|ty| self.holds(Some(ty)));
                        let reach = |r: &Reg| reg_reach.get(r).cloned().unwrap_or_default();
                        // Origins a value carries along when it is copied or moved.
                        let carried = |regs: &[Reg]| -> Origins {
                            let mut out = Origins::new();
                            for r in regs {
                                match reg_ty(*r) {
                                    Some(Ty::Arena) => out.extend(reach(r).at),
                                    Some(ty) if ty.is_borrowed_mut_or_opt() => {
                                        out.extend(reach(r).all());
                                    }
                                    ty if self.holds(ty) => out.extend(reach(r).held),
                                    _ => {}
                                }
                            }
                            out
                        };
                        let passed = |r: &Reg| (carried(&[*r]), self.holds(reg_ty(*r)));
                        // A view read out of a place points where the place's views do.
                        let part = |base: &Reg| {
                            let found = reach(base);
                            if is_view {
                                Reach::both(found.held)
                            } else if holds {
                                found
                            } else {
                                Reach { held: Origins::new(), ..found }
                            }
                        };
                        // A call answers with what its arguments held; a bare view
                        // it returns has no known owner.
                        let answer = |regs: &[Reg]| {
                            if is_view {
                                Reach::both(BTreeSet::from([Origin::UnknownExternal]))
                            } else if holds {
                                Reach::held(carried(regs))
                            } else {
                                Reach::default()
                            }
                        };
                        let out = match op {
                            Op::Load { binding, .. } => {
                                reg_load_binding.insert(*dest, *binding);
                                self.reach_of_binding(*binding)
                            }
                            Op::EmptyMaybe { .. } => {
                                empty_carry_regs.insert(*dest);
                                Reach::default()
                            }
                            Op::Field { base, .. }
                            | Op::Index { base, .. }
                            | Op::Unary { op: UnOp::Deref, value: base } => part(base),
                            Op::Unary { op: UnOp::AddrMut, value } => reach(value),
                            Op::Inside(value)
                            | Op::FaultPart { value, .. }
                            | Op::Widen { value }
                            | Op::Fault { value, .. }
                            | Op::WrapMaybe { value }
                                if is_view =>
                            {
                                reach(value)
                            }
                            Op::Replace { base, path, value, .. } => {
                                let target = reach(base);
                                let stored = carried(&[*value]);
                                let rebound = (path.is_empty()
                                    && reg_ty(*value).is_some_and(Ty::is_borrowed_mut_or_opt))
                                .then(|| reach(value));
                                self.record_place_write(&target.at, reg_ty(*base), call_at);
                                self.absorb(&target.at, &stored);
                                if let Some(value) = rebound
                                    && let Some(&bid) = reg_load_binding.get(base)
                                {
                                    self.join_binding(bid, &value);
                                }
                                target
                            }
                            Op::WriteThrough { ptr, value, .. } => {
                                let target = reach(ptr).at;
                                let stored = carried(&[*value]);
                                self.record_place_write(&target, reg_ty(*ptr), call_at);
                                self.absorb(&target, &stored);
                                Reach::default()
                            }
                            Op::SortNext { list, .. } => {
                                let target = reach(list);
                                self.record_place_write(
                                    &target.at,
                                    reg_ty(*list),
                                    call_at,
                                );
                                target
                            }
                            Op::Next { source, .. } => {
                                let aliases = reg_ty(*source).is_some_and(|ty| {
                                    matches!(ty, Ty::Ref(_) | Ty::MutRef(_))
                                        && matches!(ty.behind(), Ty::List(_) | Ty::Map(_, _, _))
                                });
                                if aliases || holds {
                                    part(source)
                                } else {
                                    Reach::default()
                                }
                            }
                            Op::MethodCall { base, name, args } => {
                                let owner = reg_ty(*base);
                                let target = reach(base);
                                let receiver: Passed = (target.all(), self.holds(owner));
                                let given: Vec<Passed> = args.iter().map(passed).collect();
                                let stored = carried(args);
                                let places = mutable_places(args, &reg_ty, reg_reach);
                                let plain = name.strip_suffix('~').unwrap_or(name);
                                if plain == "mut_ref" && args.is_empty() {
                                    target
                                } else if matches!(owner, Some(Ty::Arena)) && plain == "alloc_zeroed" {
                                    Reach::both(target.at)
                                } else {
                                    let kind = owner.map(Ty::behind);
                                    let mut found = carried(&[*base]);
                                    found.extend(&stored);
                                    let writes = matches!(
                                        (kind, plain),
                                        (Some(Ty::List(_)), "push" | "pop" | "cut" | "sort" | "sort_descending")
                                            | (Some(Ty::Map(_, _, _)), "put" | "swap" | "back" | "take")
                                            | (Some(Ty::MutSpan(_)), "set")
                                    );
                                    if writes {
                                        self.record_place_write(&target.at, owner, call_at);
                                    }
                                    let method = |data: &str, name: &str| {
                                        self.ctx
                                            .types
                                            .get(data)
                                            .is_none_or(|t| t.methods.contains_key(name))
                                            .then(|| format!("{data}.{name}"))
                                    };
                                    let callee = match kind {
                                        Some(Ty::Optional(inner, _)) if plain == "copy" => {
                                            match inner.as_ref() {
                                                Ty::Data(data, _) => method(data, "copy"),
                                                _ => None,
                                            }
                                        }
                                        Some(
                                            Ty::Data(data, _) | Ty::Cell(data) | Ty::Addr(data),
                                        ) => method(data, plain),
                                        _ => None,
                                    };
                                    if let Some(callee) = callee {
                                        self.apply_callee(
                                            &callee,
                                            Some(&receiver),
                                            &given,
                                            call_at,
                                            *span,
                                        );
                                    }
                                    self.absorb(&target.at, &stored);
                                    self.absorb(&places, &found);
                                    if name == "leave~" && receiver.0.is_empty() {
                                        empty_carry_regs.insert(*dest);
                                    }
                                    if is_view {
                                        found.extend(&target.at);
                                        Reach::both(found)
                                    } else if holds {
                                        Reach::held(found)
                                    } else {
                                        Reach::default()
                                    }
                                }
                            }
                            Op::CallValue { callee, args } => {
                                let given: Vec<Passed> = args.iter().map(passed).collect();
                                let stored = carried(args);
                                let places = mutable_places(args, &reg_ty, reg_reach);
                                let out = answer(args);
                                let sig = body
                                    .meta
                                    .call_values
                                    .get(&(b_u32, i_idx))
                                    .and_then(|cv| {
                                        cv.sig.clone().or_else(|| {
                                            cv.binding.and_then(|id| {
                                                match self.ctx.cost.binding_ty(id)? {
                                                    Ty::Fn(sig) => Some(sig),
                                                    _ => None,
                                                }
                                            })
                                        })
                                    })
                                    .or_else(|| match reg_ty(*callee) {
                                        Some(Ty::Fn(sig)) => Some(sig.clone()),
                                        _ => None,
                                    });
                                self.walk_callback_mir(sig.as_ref(), &given, call_at);
                                self.absorb(&places, &stored);
                                out
                            }
                            Op::Call { callee: name, args } | Op::Create { name, args } => {
                                let given: Vec<Passed> = args.iter().map(passed).collect();
                                let stored = carried(args);
                                let places = mutable_places(args, &reg_ty, reg_reach);
                                let out = answer(args);
                                let made = || {
                                    let info = self.ctx.types.get(name)?;
                                    info.make.is_some().then(|| format!("{name}.make"))
                                };
                                let target = match op {
                                    Op::Create { .. } => made(),
                                    _ => match self.ctx.mir.lifted_keys.get(name) {
                                        Some(target) => Some(target.clone()),
                                        None if self.ctx.functions.contains_key(name.as_str()) => {
                                            Some(name.clone())
                                        }
                                        None => made(),
                                    },
                                };
                                if let Some(target) = target {
                                    self.apply_callee(&target, None, &given, call_at, *span);
                                }
                                self.absorb(&places, &stored);
                                self.walk_defaults(name, &[], true, call_at);
                                out
                            }
                            Op::Record { name, fields } => {
                                let out = Reach::held(carried(&op.operands()));
                                let written: Vec<&str> =
                                    fields.iter().map(|(n, _)| n.as_str()).collect();
                                self.walk_defaults(name, &written, false, call_at);
                                out
                            }
                            _ if is_view => Reach::both(carried(&op.operands())),
                            _ if holds => Reach::held(carried(&op.operands())),
                            _ => Reach::default(),
                        };
                        if out != Reach::default() {
                            reg_reach.entry(*dest).or_default().extend(&out);
                        }
                    }
                    Instr::Store {
                        binding,
                        value,
                        span,
                        ..
                    } => {
                        let call_at = override_at.unwrap_or(*span);
                        let found = reg_reach.get(value).cloned().unwrap_or_default();
                        let ty = graph.binding_types.get(binding).or(reg_ty(*value));
                        let is_view = ty.is_some_and(Ty::is_borrowed_mut_or_opt);
                        let stored = match reg_ty(*value) {
                            Some(ty) if ty.is_borrowed_mut_or_opt() => found.all(),
                            ty if self.holds(ty) => found.held.clone(),
                            _ => Origins::new(),
                        };
                        match body.meta.stores.get(&(b_u32, i_idx)).copied() {
                            Some(StoreRole::Assign) => {
                                let known = self.reach_of_binding(*binding);
                                self.record_place_write(&known.at, ty, call_at);
                                if is_view {
                                    self.join_binding(*binding, &found);
                                } else if !stored.is_empty() {
                                    self.join_binding(*binding, &Reach::held(stored));
                                }
                            }
                            Some(role) => {
                                self.mark_local(*binding);
                                let inherits =
                                    is_view || matches!(role, StoreRole::Bind { inherits: true });
                                let skip_unknown = inherits
                                    && found.at.is_empty()
                                    && carried_pairs.contains(&(*binding, *value))
                                    && empty_carry_regs.contains(value);
                                if !skip_unknown {
                                    self.join_inherited(*binding, inherits, &found.at);
                                    self.join_binding(*binding, &Reach::held(stored));
                                }
                            }
                            None => {
                                if found != Reach::default() {
                                    self.join_binding(*binding, &found);
                                }
                            }
                        }
                    }
                    Instr::Drop { .. } => {}
                }
            }
        }
    }

    /// Whether a value of `ty` can carry a mutable view; an unknown type can.
    fn holds(&self, ty: Option<&Ty>) -> bool {
        ty.is_none_or(|ty| may_mutate(ty, self.ctx.types, self.ctx.payloads, &self.spec.bounds))
    }

    /// Records a write into a place. A view with no known origin writes unknown
    /// external state; a fresh value has no storage anyone else can see.
    fn record_place_write(&mut self, place: &Origins, ty: Option<&Ty>, at: Span) {
        if place.is_empty() && ty.is_none_or(Ty::is_borrowed_mut_or_opt) {
            self.record_direct_write(&BTreeSet::from([Origin::UnknownExternal]), at);
        } else {
            self.record_direct_write(place, at);
        }
    }

    /// Records that `held` views may now sit inside the places `into` points at.
    fn absorb(&mut self, into: &Origins, held: &Origins) {
        for origin in into {
            if let Origin::Owned(id) = origin
                && !held.is_empty()
                && self.holds(self.ctx.cost.binding_ty(*id).as_ref())
            {
                let mut known = self.reach_of_binding(*id);
                known.held.extend(held);
                self.bindings.insert(*id, known);
            }
        }
    }

    fn walk_callback_mir(
        &mut self,
        sig: Option<&fortis_graph::FnType>,
        args: &[Passed],
        at: Span,
    ) {
        let Some(vars) = callback_write(sig) else {
            return;
        };
        let unknown = BTreeSet::from([Origin::UnknownExternal]);
        let written = args.iter().filter(|(_, holds)| *holds).map(|(origins, _)| origins);
        for origins in written.chain([&unknown]) {
            if vars.is_empty() {
                self.record_direct_write(origins, at);
                continue;
            }
            for origin in origins {
                let Some(demand) = origin.as_demand() else {
                    continue;
                };
                self.record_conditional_write(
                    "<value>",
                    demand,
                    &BTreeSet::from([*origin]),
                    at,
                    &vars,
                    false,
                );
            }
        }
    }

    /// Walks defaults of omitted fields for a record constructed in this body at `site`.
    fn walk_defaults(&mut self, ty: &str, written: &[&str], by_call: bool, site: Span) {
        let Some(info) = self.ctx.types.get(ty) else {
            return;
        };
        if by_call && info.make.is_some() {
            return;
        }
        for (fname, _, _) in &info.fields {
            if written.contains(&fname.as_str()) {
                continue;
            }
            let key = (ty.to_string(), fname.clone());
            let Some((owner_file, default_mir)) = self.ctx.mir.defaults.get(&key) else {
                continue;
            };
            if self.unfolding.contains(&key) {
                continue;
            }
            self.unfolding.push(key);
            // Bindings of the default do not leak into the caller.
            let bindings = self.bindings.clone();
            self.run_mir_fixpoint(default_mir, Some(site), *owner_file);
            self.bindings = bindings;
            self.unfolding.pop();
        }
    }

    fn finish(self) -> BodyResult {
        BodyResult {
            summary: self.written_summary,
            own_external_write: self.own_external_write,
            direct_demands: self.direct_demands,
            call_edges: self.call_edges,
            targets: self.call_targets,
            bindings: self.bindings,
            state_writes: self.state_writes,
        }
    }

    fn first_external_effect(&self) -> Option<(Span, Option<String>)> {
        if let Some(at) = self.own_external_write {
            return Some((at, None));
        }
        self.first_ext_call
            .as_ref()
            .map(|(at, callee)| (*at, Some(callee.clone())))
    }

    fn is_external_origin(&self, origin: Origin) -> bool {
        match origin {
            Origin::BorrowedParam(_) | Origin::BorrowedReceiver(_) | Origin::UnknownExternal => {
                true
            }
            Origin::Owned(id) => self
                .local_ids
                .as_ref()
                .is_some_and(|locals| !locals.contains(&id)),
        }
    }

    fn mark_local(&mut self, id: BindingId) {
        if let Some(locals) = &mut self.local_ids {
            locals.insert(id);
        }
    }

    fn join_binding(&mut self, id: BindingId, reach: &Reach) {
        self.bindings.entry(id).or_default().extend(reach);
    }

    /// Conservatively joins a binding's origin with its source: if the type
    /// allows borrowing and `source` is empty, the binding is treated as external
    /// (S7) rather than owned.
    fn join_inherited(&mut self, id: BindingId, inherits: bool, source: &Origins) {
        let at = match (inherits, source.is_empty()) {
            (true, false) => source.clone(),
            (true, true) => BTreeSet::from([Origin::UnknownExternal]),
            (false, _) => BTreeSet::from([Origin::Owned(id)]),
        };
        self.join_binding(id, &Reach { at, ..Default::default() });
    }

    fn reach_of_binding(&self, id: BindingId) -> Reach {
        if let Some(known) = self.bindings.get(&id) {
            return known.clone();
        }
        let receiver = self
            .ctx
            .resolution
            .binding(id)
            .is_some_and(|b| b.kind == BindingKind::Receiver);
        let origin = match receiver {
            true if self.spec.receiver_owned => {
                return Reach { at: BTreeSet::from([Origin::Owned(id)]), ..Default::default() };
            }
            true => Origin::BorrowedReceiver(
                self.spec.receiver_kind.unwrap_or(ReceiverKind::ExternalEntity),
            ),
            false => Origin::UnknownExternal,
        };
        Reach::both(BTreeSet::from([origin]))
    }

    /// Adds a certain write into `origins` to the summary; true when any of them
    /// is visible outside.
    fn record_origins(&mut self, origins: &Origins) -> bool {
        let mut hits_external = false;
        for &origin in origins {
            if let Some(demand) = origin.as_demand() {
                self.written_summary.add_unconditional(demand);
            }
            hits_external |= self.is_external_origin(origin);
        }
        hits_external
    }

    fn record_direct_write(&mut self, targets: &Origins, at: Span) {
        if targets.iter().any(|o| o.is_state()) && !self.state_writes.contains(&at) {
            self.state_writes.push(at);
        }
        self.direct_demands.extend(targets.iter().filter_map(|o| o.as_demand()));
        if self.record_origins(targets) && self.own_external_write.is_none() {
            self.own_external_write = Some(at);
        }
    }

    fn record_callee_write(
        &mut self,
        callee: &str,
        callee_demand: Demand,
        caller_origins: &Origins,
        at: Span,
        boundary: bool,
    ) {
        self.call_edges.push(CallEdge {
            at,
            callee: callee.to_string(),
            callee_demand,
            caller_origins: caller_origins.clone(),
            boundary,
            conditional: false,
        });
        if self.record_origins(caller_origins) && self.first_ext_call.is_none() {
            self.first_ext_call = Some((at, callee.to_string()));
        }
    }

    fn record_conditional_write(
        &mut self,
        callee: &str,
        demand: Demand,
        caller_origins: &Origins,
        at: Span,
        vars: &BTreeSet<EffectParamId>,
        boundary: bool,
    ) {
        if vars.is_empty() {
            self.record_callee_write(callee, demand, caller_origins, at, boundary);
            return;
        }
        self.call_edges.push(CallEdge {
            at,
            callee: callee.to_string(),
            callee_demand: demand,
            caller_origins: caller_origins.clone(),
            boundary,
            conditional: true,
        });
        let mut hits_external = false;
        for &o in caller_origins {
            if let Some(d) = o.as_demand() {
                self.direct_demands.insert(d);
                self.written_summary.add_conditional(d, vars);
                hits_external = true;
            } else if self.is_external_origin(o) {
                hits_external = true;
            }
        }
        if hits_external && self.first_ext_call.is_none() {
            self.first_ext_call = Some((at, callee.to_string()));
        }
    }

    fn apply_callee(
        &mut self,
        callee: &str,
        receiver: Option<&Passed>,
        args: &[Passed],
        at: Span,
        lookup: Span,
    ) {
        let foreign = self
            .ctx
            .interfaces
            .get(callee)
            .filter(|(file, _)| *file != self.file);
        if foreign.is_none() {
            self.call_targets.insert(callee.to_string());
        }
        let known = match foreign {
            Some((_, signature)) => Some(signature),
            None => self.summaries.get(callee),
        };
        let boundary = foreign.is_some() || known.is_none();
        // A call path never descends into bodies of another module.
        let opaque = boundary || self.file != self.spec.file;
        let mut summary = known.cloned().unwrap_or(WriteSummary {
            unknown_external_write: true,
            ..Default::default()
        });
        summary.writes_receiver |= boundary && receiver.is_some_and(|(_, holds)| *holds);
        if summary.is_empty() {
            return;
        }
        let unknown = BTreeSet::from([Origin::UnknownExternal]);
        let reached = |found: Option<&Passed>| {
            found
                .map(|(origins, _)| origins)
                .filter(|origins| !boundary || origins.iter().any(|o| o.is_external()))
                .or(boundary.then_some(&unknown))
                .cloned()
        };
        // The declared type may be open; the argument's own type settles it.
        let param = |i: usize| match args.get(i) {
            Some((_, false)) => None,
            found => reached(found),
        };
        for i in summary.written_params {
            if let Some(orig) = param(i) {
                self.record_callee_write(callee, Demand::Param(i), &orig, at, opaque);
            }
        }
        if summary.writes_receiver
            && let Some(recv) = reached(receiver)
        {
            self.record_callee_write(callee, Demand::Receiver, &recv, at, opaque);
        }
        if summary.unknown_external_write {
            self.record_callee_write(callee, Demand::Unknown, &unknown, at, opaque);
        }
        for (demand, vars) in &summary.conditional {
            let found = match demand {
                Demand::Param(i) => param(*i),
                Demand::Receiver => reached(receiver),
                Demand::Unknown => Some(unknown.clone()),
            };
            let Some(orig) = found else { continue };
            match self.condition_at(vars, lookup, boundary) {
                None => {
                    self.record_callee_write(callee, *demand, &orig, at, opaque);
                }
                Some(remaining) if remaining.is_empty() => {}
                Some(remaining) => {
                    self.record_conditional_write(
                        callee,
                        *demand,
                        &orig,
                        at,
                        &remaining,
                        opaque,
                    );
                }
            }
        }
    }

    /// Effect parameters that still decide a conditional write at a call, or
    /// `None` when the write is certain. Across a boundary a parameter without a
    /// substitution stands for any effect.
    fn condition_at(
        &self,
        vars: &BTreeSet<EffectParamId>,
        at: Span,
        boundary: bool,
    ) -> Option<BTreeSet<EffectParamId>> {
        let subst = self.ctx.substs.get(&(at.file, at.start, at.end));
        let write = crate::contracts::write_bit();
        let mut remaining = BTreeSet::new();
        for id in vars {
            match subst.and_then(|subst| subst.get(id)) {
                Some(set) if set.mask.contains(write) => return None,
                Some(set) => remaining.extend(set.vars.iter().copied()),
                None if boundary => return None,
                None => {
                    remaining.insert(*id);
                }
            }
        }
        Some(remaining)
    }
}

/// Origins behind the arguments a callee can store views into.
fn mutable_places<'t>(
    args: &[Reg],
    ty: &dyn Fn(Reg) -> Option<&'t Ty>,
    reach: &BTreeMap<Reg, Reach>,
) -> Origins {
    args.iter()
        .filter(|reg| matches!(ty(**reg), Some(Ty::MutRef(_) | Ty::MutPtr(_))))
        .filter_map(|reg| reach.get(reg))
        .flat_map(|reach| reach.at.iter().copied())
        .collect()
}

fn collect_bodies(
    program: &Program,
    resolution: &Resolution,
    functions: &HashMap<&str, Signature>,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
) -> Vec<BodySpec> {
    let forbids_write = |effects: Option<&[(String, Span)]>| {
        ContractSpec::from_effects(effects, &Vec::new()).forbids(crate::WRITE)
    };
    let mut out = Vec::new();
    for f in &program.functions {
        let param_tys = functions
            .get(f.name.as_str())
            .map(|s| s.params.clone())
            .unwrap_or_default();
        let param_bindings = f
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let id = resolution.declared_at(p.name_span, &p.name);
                let ty = param_tys
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| Ty::Var("?".into()));
                (id, ty)
            })
            .collect();
        out.push(BodySpec {
            key: f.name.clone(),
            file: f.body.span.file,
            param_bindings,
            bounds: capabilities::caps_of(&f.generics),
            forbids_write: forbids_write(f.effects.as_deref()),
            ..Default::default()
        });
    }
    for d in &program.types {
        let info = types.get(&d.name);
        let kind_is_cell = info.map(|i| i.kind == TypeKind::Cell).unwrap_or(false);
        if let Some(m) = &d.make {
            let param_tys = info.and_then(|i| i.make.clone()).unwrap_or_default();
            let param_bindings = m
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let id = resolution.declared_at(p.name_span, &p.name);
                    let ty = param_tys
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| Ty::Var("?".into()));
                    (id, ty)
                })
                .collect();
            out.push(BodySpec {
                key: format!("{}.make", d.name),
                file: m.body.span.file,
                param_bindings,
                receiver_owned: true,
                forbids_write: forbids_write(m.effects.as_deref()),
                ..Default::default()
            });
        }
        for m in &d.methods {
            let param_tys = info
                .and_then(|i| i.methods.get(&m.name))
                .map(|ms| ms.params.clone())
                .unwrap_or_default();
            let param_bindings = m
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let id = resolution.declared_at(p.name_span, &p.name);
                    let ty = param_tys
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| Ty::Var("?".into()));
                    (id, ty)
                })
                .collect();
            out.push(BodySpec {
                key: format!("{}.{}", d.name, m.name),
                file: m.body.span.file,
                param_bindings,
                receiver_kind: Some(if kind_is_cell {
                    ReceiverKind::CellState
                } else {
                    ReceiverKind::ExternalEntity
                }),
                writes_receiver: m.writes,
                atomic: m.atomic,
                forbids_write: forbids_write(m.effects.as_deref()),
                ..Default::default()
            });
        }
    }
    for f in crate::nested_functions(program) {
        let generics = crate::generics_around(program, f.name_span);
        let outer = program.functions.iter().find(|outer| {
            let (body, at) = (outer.body.span, f.name_span);
            body.file == at.file && body.start <= at.start && at.end <= body.end
        });
        let param_bindings = f
            .params
            .iter()
            .map(|p| {
                let ty = crate::resolve_in(&p.ty, enums, types, &generics, &[])
                    .unwrap_or_else(|| Ty::Var("?".into()));
                (resolution.declared_at(p.name_span, &p.name), ty)
            })
            .collect();
        out.push(BodySpec {
            key: crate::nested_key(f),
            file: f.body.span.file,
            param_bindings,
            bounds: outer.map(|f| capabilities::caps_of(&f.generics)).unwrap_or_default(),
            forbids_write: forbids_write(f.effects.as_deref()),
            ..Default::default()
        });
    }
    out
}

/// Strongly connected components of the call graph via iterative Tarjan's
/// algorithm. Callees finish before callers, ready for bottom-up summary
/// computation.
fn tarjan_scc(
    targets_of: &HashMap<String, BTreeSet<String>>,
    bodies: &[BodySpec],
) -> Vec<Vec<String>> {
    #[derive(Clone, Copy)]
    struct Node {
        index: Option<usize>,
        low: usize,
        on_stack: bool,
    }
    let mut index_counter = 0usize;
    let mut nodes: HashMap<&str, Node> = HashMap::new();
    let mut stack: Vec<&str> = Vec::new();
    let mut out: Vec<Vec<String>> = Vec::new();

    for spec in bodies {
        let key = spec.key.as_str();
        if nodes.contains_key(key) {
            continue;
        }
        let mut frames: Vec<(&str, Vec<&str>, usize)> = vec![(
            key,
            targets_of
                .get(key)
                .map(|t| t.iter().map(String::as_str).collect())
                .unwrap_or_default(),
            0,
        )];
        nodes.insert(
            key,
            Node {
                index: Some(index_counter),
                low: index_counter,
                on_stack: true,
            },
        );
        index_counter += 1;
        stack.push(key);

        while let Some(frame_node) = frames.last().map(|(n, _, _)| *n) {
            let mut advanced = false;
            loop {
                let next_opt = {
                    let (_, list, pos) = frames.last_mut().unwrap();
                    if *pos < list.len() {
                        let item = list[*pos];
                        *pos += 1;
                        Some(item)
                    } else {
                        None
                    }
                };
                let Some(next) = next_opt else {
                    break;
                };
                let seen = nodes.contains_key(next);
                if !seen {
                    nodes.insert(
                        next,
                        Node {
                            index: Some(index_counter),
                            low: index_counter,
                            on_stack: true,
                        },
                    );
                    index_counter += 1;
                    stack.push(next);
                    let next_targets = targets_of
                        .get(next)
                        .map(|t| t.iter().map(String::as_str).collect())
                        .unwrap_or_default();
                    frames.push((next, next_targets, 0));
                    advanced = true;
                    break;
                }
                let (next_index, next_on_stack) = {
                    let n = nodes.get(next).unwrap();
                    (n.index.unwrap(), n.on_stack)
                };
                if next_on_stack {
                    let low = nodes.get_mut(frame_node).unwrap();
                    low.low = low.low.min(next_index);
                }
            }
            if advanced {
                continue;
            }
            let (node, _, _) = frames.pop().unwrap();
            if let Some(parent) = frames.last() {
                let node_low = nodes.get(node).unwrap().low;
                let parent_low = nodes.get_mut(parent.0).unwrap();
                parent_low.low = parent_low.low.min(node_low);
            }
            if nodes.get(node).unwrap().low == nodes.get(node).unwrap().index.unwrap() {
                let mut component = Vec::new();
                while let Some(top) = stack.pop() {
                    nodes.get_mut(top).unwrap().on_stack = false;
                    component.push(top.to_string());
                    if top == node {
                        break;
                    }
                }
                out.push(component);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use fortis_tree::NodeTable;

    #[test]
    fn conservative_unknown_external_is_fail_closed() {
        let own = Origin::Owned(BindingId(0));
        let ent = Origin::BorrowedReceiver(ReceiverKind::ExternalEntity);
        let cell = Origin::BorrowedReceiver(ReceiverKind::CellState);
        let unk = Origin::UnknownExternal;
        assert!(!own.is_external());
        assert!(ent.is_external());
        assert!(cell.is_external());
        assert!(unk.is_external());
        assert_eq!(ent.as_demand(), Some(Demand::Receiver));
        assert_eq!(cell.as_demand(), Some(Demand::Receiver));
        assert_eq!(unk.as_demand(), Some(Demand::Unknown));

        let program = Program {
            functions: Vec::new(),
            enums: Vec::new(),
            types: Vec::new(),
            uses: Vec::new(),
            imported_files: Vec::new(),
            tests: Vec::new(),
            consts: Vec::new(),
        };
        let cost = cost::Cost::with_types(&program, NodeTable::new());
        let resolution = Resolution::default();
        let mir = ProgramMir {
            bodies: BTreeMap::new(),
            lifted_keys: HashMap::new(),
            defaults: HashMap::new(),
            requires: NodeTable::new(),
            whens: NodeTable::new(),
        };
        let functions = HashMap::new();
        let types = HashMap::new();
        let summaries = HashMap::new();
        let substs = HashMap::new();
        let ctx = Context {
            mir: &mir,
            cost: &cost,
            resolution: &resolution,
            functions: &functions,
            types: &types,
            payloads: &Payloads::new(),
            interfaces: &HashMap::new(),
            substs: &substs,
        };
        let spec = BodySpec::default();
        let mut walker = MirWalker::new(&ctx, &summaries, HashMap::new(), None, &spec);
        walker.apply_callee("ops::lost", None, &[], Span::new(0, 0, 0), Span::new(0, 0, 0));
        assert!(walker.written_summary.unknown_external_write);
        assert_eq!(
            walker.reach_of_binding(BindingId(999)).at,
            BTreeSet::from([Origin::UnknownExternal])
        );
        let empty = BTreeSet::new();
        walker.join_inherited(BindingId(42), true, &empty);
        assert_eq!(
            walker.reach_of_binding(BindingId(42)).at,
            BTreeSet::from([Origin::UnknownExternal])
        );
        walker.join_inherited(BindingId(43), false, &empty);
        assert_eq!(
            walker.reach_of_binding(BindingId(43)).at,
            BTreeSet::from([Origin::Owned(BindingId(43))])
        );
    }
}
