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
//! - call summaries are computed per strongly connected component in
//!   topological order, with a local fixed point for mutual recursion;
//!   summaries only grow, so iteration terminates;
//! - diagnostic call chains select the shortest path to a body with its own
//!   write, breaking ties lexicographically so explanations do not depend on
//!   traversal order.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use fortis_diagnostics::Span;
use fortis_graph::{BlockId, Graph, Instr, Layer, Op, Reg, StoreRole};
use fortis_tree::{
    BindingId, BindingKind, Expr, Function, InlineBlock, Program, Resolution, TypeKind, UnOp,
};

use crate::{
    EffectParamId, EffectSubst, Signature, Ty, TypeInfo, cost,
    mir::{MirBody, ProgramMir},
    requires_control_flow,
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
    bindings: HashMap<BindingId, Origins>,
}

/// Result of write analysis across all bodies in the program.
pub struct WriteAnalysis {
    summaries: HashMap<String, WriteSummary>,
    own_writes: HashMap<String, Span>,
    direct_demands: HashMap<String, BTreeSet<Demand>>,
    call_edges: HashMap<String, Vec<CallEdge>>,
    body_bindings: HashMap<String, HashMap<BindingId, Origins>>,
    /// True when the body owns its receiver (constructor `make`). For
    /// `entity`/`struct` methods and `cell` handlers, writes to `state` are
    /// externally observable.
    receiver_owned: HashMap<String, bool>,
    receiver_kinds: HashMap<String, ReceiverKind>,
    interfaces: HashMap<String, (u32, Option<WriteSummary>)>,
    /// Effect parameter `(E)` substitutions on call edges, needed to discharge conditional writes.
    substs: HashMap<(u32, u32, u32), EffectSubst>,
    mir: ProgramMir,
}

struct BodySpec {
    key: String,
    file: u32,
    param_bindings: Vec<(Option<BindingId>, Ty)>,
    receiver_owned: bool,
    receiver_kind: Option<ReceiverKind>,
    public: bool,
    writes_receiver: bool,
    atomic: bool,
}

struct Context<'a> {
    mir: &'a ProgramMir,
    cost: &'a cost::Cost<'a>,
    resolution: &'a Resolution,
    functions: &'a HashMap<&'a str, Signature>,
    types: &'a HashMap<String, TypeInfo>,
    interfaces: &'a HashMap<String, (u32, Option<WriteSummary>)>,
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
        types: &HashMap<String, TypeInfo>,
        substs: &HashMap<(u32, u32, u32), EffectSubst>,
    ) -> Self {
        let mut bodies = collect_bodies(program, resolution, functions, types);
        bodies.sort_by(|a, b| a.key.cmp(&b.key));
        let body_index: HashMap<&str, usize> = bodies
            .iter()
            .enumerate()
            .map(|(i, b)| (b.key.as_str(), i))
            .collect();
        let mut interfaces: HashMap<String, (u32, Option<WriteSummary>)> = bodies
            .iter()
            .map(|spec| {
                let summary = spec.public.then(|| seed(spec));
                (spec.key.clone(), (spec.file, summary))
            })
            .collect();
        for _ in 0..=bodies.len() + 1 {
            let ctx = Context {
                mir: &mir,
                cost,
                resolution,
                functions,
                types,
                interfaces: &interfaces,
                substs,
            };
            let summaries = fixpoint(&ctx, &bodies, &body_index);
            let next: HashMap<String, (u32, Option<WriteSummary>)> = bodies
                .iter()
                .map(|spec| {
                    let summary = spec.public.then(|| {
                        let mut summary = seed(spec);
                        let body = eval_body(&ctx, spec, &summaries).summary;
                        summary
                            .written_params
                            .extend(body.written_params.iter().copied());
                        summary.writes_receiver |= body.writes_receiver;
                        summary.unknown_external_write |= body.unknown_external_write;
                        for (demand, vars) in body.conditional {
                            if let Demand::Param(i) = demand
                                && !body.written_params.contains(&i)
                            {
                                summary.written_params.remove(&i);
                            }
                            summary.add_conditional(demand, &vars);
                        }
                        summary
                    });
                    (spec.key.clone(), (spec.file, summary))
                })
                .collect();
            if next == interfaces {
                break;
            }
            interfaces = next;
        }
        let ctx = Context {
            mir: &mir,
            cost,
            resolution,
            functions,
            types,
            interfaces: &interfaces,
            substs,
        };
        let summaries = fixpoint(&ctx, &bodies, &body_index);

        let mut own_writes = HashMap::new();
        let mut direct_demands = HashMap::new();
        let mut call_edges = HashMap::new();
        let mut body_bindings = HashMap::new();
        let mut receiver_owned = HashMap::new();
        let mut receiver_kinds = HashMap::new();
        for spec in &bodies {
            let res = eval_body(&ctx, spec, &summaries);
            if let Some(at) = res.own_external_write {
                own_writes.insert(spec.key.clone(), at);
            }
            direct_demands.insert(spec.key.clone(), res.direct_demands);
            call_edges.insert(spec.key.clone(), res.call_edges);
            body_bindings.insert(spec.key.clone(), res.bindings);
            receiver_owned.insert(spec.key.clone(), spec.receiver_owned);
            if let Some(kind) = spec.receiver_kind {
                receiver_kinds.insert(spec.key.clone(), kind);
            }
        }

        Self {
            summaries,
            own_writes,
            direct_demands,
            call_edges,
            body_bindings,
            receiver_owned,
            receiver_kinds,
            interfaces,
            substs: substs.clone(),
            mir,
        }
    }

    pub fn own_write(&self, body_key: &str) -> Option<Span> {
        self.own_writes.get(body_key).copied()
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

    /// Searches for an external write inside a `requires(...)` condition.
    pub fn requires_write(
        &self,
        f: &Function,
        cond: &Expr,
        cost: &cost::Cost,
        resolution: &Resolution,
        functions: &HashMap<&str, Signature>,
        types: &HashMap<String, TypeInfo>,
    ) -> Option<(Span, Option<String>)> {
        if requires_control_flow(cond).is_some() {
            return None;
        }
        let mir = self.mir.requires.get(cond.id)?;
        let mut initial = HashMap::new();
        for (i, p) in f.params.iter().enumerate() {
            if let Some(id) = resolution.declared_at(p.name_span, &p.name) {
                initial.insert(id, BTreeSet::from([Origin::BorrowedParam(i)]));
            }
        }
        let ctx = Context {
            mir: &self.mir,
            cost,
            resolution,
            functions,
            types,
            interfaces: &self.interfaces,
            substs: &self.substs,
        };
        let receiver_owned = self
            .receiver_owned
            .get(f.name.as_str())
            .copied()
            .unwrap_or(false);
        let receiver_kind = self.receiver_kinds.get(f.name.as_str()).copied();
        let mut walker = MirWalker::new(
            &ctx,
            &self.summaries,
            initial,
            None,
            receiver_owned,
            receiver_kind,
        );
        walker.run_mir_fixpoint(mir, None);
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
            interfaces: &self.interfaces,
            substs: &self.substs,
        };
        let receiver_owned = self
            .receiver_owned
            .get(enclosing_key)
            .copied()
            .unwrap_or(false);
        let receiver_kind = self.receiver_kinds.get(enclosing_key).copied();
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
            receiver_owned,
            receiver_kind,
        );
        for (name, span) in &block.params {
            if let Some(id) = resolution.declared_at(*span, name) {
                walker
                    .bindings
                    .entry(id)
                    .or_insert_with(|| BTreeSet::from([Origin::Owned(id)]));
            }
        }
        walker.run_mir_fixpoint(mir, None);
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
        let origin = if is_borrowed_mut_ty_or_opt(ty) {
            Origin::BorrowedParam(i)
        } else {
            Origin::Owned(*id)
        };
        initial.insert(*id, BTreeSet::from([origin]));
    }
    let mut walker = MirWalker::new(
        ctx,
        summaries,
        initial,
        None,
        spec.receiver_owned,
        spec.receiver_kind,
    );
    if let Some(mir) = ctx.mir.bodies.get(&spec.key) {
        walker.run_mir_fixpoint(mir, None);
    }
    walker.finish()
}

/// Initial summary derived from a body's signature before inspecting its body.
fn seed(spec: &BodySpec) -> WriteSummary {
    WriteSummary {
        written_params: spec
            .param_bindings
            .iter()
            .enumerate()
            .filter(|(_, (_, ty))| is_borrowed_mut_ty_or_opt(ty))
            .map(|(i, _)| i)
            .collect(),
        writes_receiver: spec.writes_receiver,
        unknown_external_write: spec.atomic,
        conditional: Default::default(),
    }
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
    receiver_owned: bool,
    receiver_kind: Option<ReceiverKind>,
    bindings: HashMap<BindingId, Origins>,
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
        bindings: HashMap<BindingId, Origins>,
        local_ids: Option<BTreeSet<BindingId>>,
        receiver_owned: bool,
        receiver_kind: Option<ReceiverKind>,
    ) -> Self {
        Self {
            ctx,
            summaries,
            receiver_owned,
            receiver_kind,
            bindings,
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

    fn run_mir_fixpoint(&mut self, body: &MirBody, override_at: Option<Span>) {
        let reachable = reachable_blocks(&body.graph);
        let carried_pairs: BTreeSet<(BindingId, Reg)> = body
            .graph
            .stepped
            .iter()
            .filter(|s| s.layer == Layer::Carried)
            .map(|s| (s.binding, s.value))
            .collect();
        let mut reg_origins: BTreeMap<Reg, Origins> = BTreeMap::new();
        let mut empty_carry_regs: BTreeSet<Reg> = BTreeSet::new();
        let mut reg_load_binding: BTreeMap<Reg, BindingId> = BTreeMap::new();
        loop {
            let before_bindings = self.bindings.clone();
            let before_regs = reg_origins.clone();
            self.own_external_write = None;
            self.direct_demands.clear();
            self.call_edges.clear();
            self.call_targets.clear();
            self.written_summary = WriteSummary::default();
            self.first_ext_call = None;

            self.walk_mir_pass(
                body,
                &reachable,
                &carried_pairs,
                override_at,
                &mut reg_origins,
                &mut empty_carry_regs,
                &mut reg_load_binding,
            );
            if self.bindings == before_bindings && reg_origins == before_regs {
                break;
            }
        }
    }

    /// Evaluates a field default MIR body into the current walker's effects/calls.
    fn walk_default_mir(&mut self, default_mir: &MirBody, site: Span) {
        let reachable = reachable_blocks(&default_mir.graph);
        let carried_pairs: BTreeSet<(BindingId, Reg)> = default_mir
            .graph
            .stepped
            .iter()
            .filter(|s| s.layer == Layer::Carried)
            .map(|s| (s.binding, s.value))
            .collect();
        let mut reg_origins: BTreeMap<Reg, Origins> = BTreeMap::new();
        let mut empty_carry_regs: BTreeSet<Reg> = BTreeSet::new();
        let mut reg_load_binding: BTreeMap<Reg, BindingId> = BTreeMap::new();
        let prev_bindings = self.bindings.clone();
        loop {
            let before_bindings = self.bindings.clone();
            let before_regs = reg_origins.clone();
            let saved_own = self.own_external_write;
            let saved_demands = self.direct_demands.clone();
            let saved_edges = self.call_edges.len();
            let saved_targets = self.call_targets.clone();
            let saved_summary = self.written_summary.clone();
            let saved_ext_call = self.first_ext_call.clone();

            self.walk_mir_pass(
                default_mir,
                &reachable,
                &carried_pairs,
                Some(site),
                &mut reg_origins,
                &mut empty_carry_regs,
                &mut reg_load_binding,
            );
            if self.bindings == before_bindings && reg_origins == before_regs {
                break;
            }
            self.own_external_write = saved_own;
            self.direct_demands = saved_demands;
            self.call_edges.truncate(saved_edges);
            self.call_targets = saved_targets;
            self.written_summary = saved_summary;
            self.first_ext_call = saved_ext_call;
        }
        // Keep only caller bindings (avoid leaking default-local temporaries).
        self.bindings = prev_bindings;
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_mir_pass(
        &mut self,
        body: &MirBody,
        reachable: &[bool],
        carried_pairs: &BTreeSet<(BindingId, Reg)>,
        override_at: Option<Span>,
        reg_origins: &mut BTreeMap<Reg, Origins>,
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
                        let out = match op {
                            Op::Load { binding, .. } => {
                                reg_load_binding.insert(*dest, *binding);
                                self.origins_of_binding(*binding)
                            }
                            Op::EmptyMaybe { .. } => {
                                empty_carry_regs.insert(*dest);
                                BTreeSet::new()
                            }
                            Op::Field { base, .. } | Op::Index { base, .. } => {
                                reg_origins.get(base).cloned().unwrap_or_default()
                            }
                            Op::Unary {
                                op: UnOp::AddrMut | UnOp::Deref,
                                value,
                            } => reg_origins.get(value).cloned().unwrap_or_default(),
                            Op::Inside(value) | Op::WrapMaybe { value } => {
                                if dest_ty.is_some_and(is_borrowed_mut_ty_or_opt) {
                                    reg_origins.get(value).cloned().unwrap_or_default()
                                } else {
                                    BTreeSet::new()
                                }
                            }
                            Op::Replace { base, path, value } => {
                                let base_origins =
                                    reg_origins.get(base).cloned().unwrap_or_default();
                                self.record_direct_write(&base_origins, call_at);
                                if path.is_empty()
                                    && reg_ty(*value).is_some_and(is_borrowed_mut_ty_or_opt)
                                    && let Some(&bid) = reg_load_binding.get(base)
                                {
                                    let val_origins =
                                        reg_origins.get(value).cloned().unwrap_or_default();
                                    self.join_binding(bid, &val_origins);
                                }
                                base_origins
                            }
                            Op::WriteThrough { ptr, .. } => {
                                let ptr_origins =
                                    reg_origins.get(ptr).cloned().unwrap_or_default();
                                self.record_direct_write(&ptr_origins, call_at);
                                BTreeSet::new()
                            }
                            Op::Next { source, .. } => {
                                let aliases = reg_ty(*source).is_some_and(|ty| {
                                    matches!(ty, Ty::Ref(_) | Ty::MutRef(_))
                                        && matches!(ty.behind(), Ty::List(_) | Ty::Map(_, _))
                                });
                                if aliases {
                                    reg_origins.get(source).cloned().unwrap_or_default()
                                } else {
                                    BTreeSet::new()
                                }
                            }
                            Op::MethodCall { base, name, args } => {
                                let base_origins =
                                    reg_origins.get(base).cloned().unwrap_or_default();
                                let arg_origins: Vec<Origins> = args
                                    .iter()
                                    .map(|a| reg_origins.get(a).cloned().unwrap_or_default())
                                    .collect();
                                let plain = name.strip_suffix('~').unwrap_or(name);
                                if plain == "mut_ref" && args.is_empty() {
                                    base_origins
                                } else {
                                    let owner = reg_ty(*base);
                                    if matches!(owner, Some(Ty::Arena)) && plain == "alloc_zeroed" {
                                        base_origins
                                    } else {
                                        if let Some(owner) = owner {
                                            match owner.behind() {
                                                Ty::List(_)
                                                    if matches!(plain, "push" | "pop" | "cut") =>
                                                {
                                                    self.record_direct_write(
                                                        &base_origins,
                                                        call_at,
                                                    );
                                                }
                                                Ty::Map(_, _)
                                                    if matches!(
                                                        plain,
                                                        "put" | "swap" | "back"
                                                    ) =>
                                                {
                                                    self.record_direct_write(
                                                        &base_origins,
                                                        call_at,
                                                    );
                                                }
                                                Ty::MutSpan(_) if plain == "set" => {
                                                    self.record_direct_write(
                                                        &base_origins,
                                                        call_at,
                                                    );
                                                }
                                                Ty::Optional(inner) if plain == "copy" => {
                                                    if let Ty::Data(type_name, _) = inner.as_ref()
                                                        && self
                                                            .ctx
                                                            .types
                                                            .get(type_name)
                                                            .is_some_and(|t| {
                                                                t.methods.contains_key("copy")
                                                            })
                                                    {
                                                        let key = format!("{type_name}.copy");
                                                        self.apply_callee(
                                                            &key,
                                                            Some(&base_origins),
                                                            &[],
                                                            call_at,
                                                            *span,
                                                        );
                                                    }
                                                }
                                                Ty::Data(type_name, _)
                                                | Ty::Cell(type_name)
                                                | Ty::Addr(type_name) => {
                                                    let key = format!("{type_name}.{plain}");
                                                    self.apply_callee(
                                                        &key,
                                                        Some(&base_origins),
                                                        &arg_origins,
                                                        call_at,
                                                        *span,
                                                    );
                                                }
                                                _ => {}
                                            }
                                        }
                                        if name == "leave~" && base_origins.is_empty() {
                                            empty_carry_regs.insert(*dest);
                                        }
                                        if plain == "or"
                                            && dest_ty.is_some_and(is_borrowed_mut_ty_or_opt)
                                        {
                                            let mut out = base_origins;
                                            if let Some(first) = arg_origins.first() {
                                                out.extend(first.iter().copied());
                                            }
                                            out
                                        } else if dest_ty.is_some_and(is_borrowed_mut_ty_or_opt) {
                                            base_origins
                                        } else {
                                            BTreeSet::new()
                                        }
                                    }
                                }
                            }
                            Op::CallValue { callee, args } => {
                                let arg_origins: Vec<Origins> = args
                                    .iter()
                                    .map(|a| reg_origins.get(a).cloned().unwrap_or_default())
                                    .collect();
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
                                self.walk_callback_mir(sig.as_ref(), &arg_origins, call_at);
                                BTreeSet::new()
                            }
                            Op::Call { callee, args } => {
                                let arg_origins: Vec<Origins> = args
                                    .iter()
                                    .map(|a| reg_origins.get(a).cloned().unwrap_or_default())
                                    .collect();
                                if let Some(target) = self.ctx.mir.lifted_keys.get(callee) {
                                    self.apply_callee(target, None, &arg_origins, call_at, *span);
                                } else if self.ctx.functions.contains_key(callee.as_str()) {
                                    self.apply_callee(callee, None, &arg_origins, call_at, *span);
                                } else if self
                                    .ctx
                                    .types
                                    .get(callee)
                                    .is_some_and(|t| t.make.is_some())
                                {
                                    let target = format!("{callee}.make");
                                    self.apply_callee(&target, None, &arg_origins, call_at, *span);
                                }
                                self.walk_defaults(callee, &[], true, call_at);
                                BTreeSet::new()
                            }
                            Op::Create { name, args } => {
                                let arg_origins: Vec<Origins> = args
                                    .iter()
                                    .map(|a| reg_origins.get(a).cloned().unwrap_or_default())
                                    .collect();
                                if self
                                    .ctx
                                    .types
                                    .get(name)
                                    .is_some_and(|t| t.make.is_some())
                                {
                                    let target = format!("{name}.make");
                                    self.apply_callee(&target, None, &arg_origins, call_at, *span);
                                }
                                self.walk_defaults(name, &[], true, call_at);
                                BTreeSet::new()
                            }
                            Op::Record { name, fields } => {
                                let written: Vec<&str> =
                                    fields.iter().map(|(n, _)| n.as_str()).collect();
                                self.walk_defaults(name, &written, false, call_at);
                                BTreeSet::new()
                            }
                            Op::Const(_)
                            | Op::BeforeRun { .. }
                            | Op::Unary { .. }
                            | Op::Binary { .. }
                            | Op::FnValue { .. }
                            | Op::List(_)
                            | Op::Variant { .. }
                            | Op::Is { .. }
                            | Op::Message { .. }
                            | Op::Drain { .. }
                            | Op::Within { .. }
                            | Op::Range { .. }
                            | Op::More { .. }
                            | Op::Arena { .. }
                            | Op::Join(_)
                            | Op::Present(_)
                            | Op::Assert(_) => BTreeSet::new(),
                        };
                        if !out.is_empty() {
                            reg_origins.entry(*dest).or_default().extend(out);
                        }
                    }
                    Instr::Store {
                        binding,
                        value,
                        span,
                        ..
                    } => {
                        let call_at = override_at.unwrap_or(*span);
                        let val_origins = reg_origins.get(value).cloned().unwrap_or_default();
                        match body.meta.stores.get(&(b_u32, i_idx)).copied() {
                            Some(StoreRole::Assign) => {
                                let target_origins = self.origins_of_binding(*binding);
                                self.record_direct_write(&target_origins, call_at);
                                if reg_ty(*value).is_some_and(is_borrowed_mut_ty_or_opt) {
                                    self.join_binding(*binding, &val_origins);
                                }
                            }
                            Some(StoreRole::Bind { inherits }) => {
                                self.mark_local(*binding);
                                let skip_unknown = inherits
                                    && val_origins.is_empty()
                                    && carried_pairs.contains(&(*binding, *value))
                                    && empty_carry_regs.contains(value);
                                if !skip_unknown {
                                    self.join_inherited(*binding, inherits, &val_origins);
                                }
                            }
                            Some(StoreRole::BindByType) => {
                                self.mark_local(*binding);
                                let inherits = graph
                                    .binding_types
                                    .get(binding)
                                    .is_some_and(is_borrowed_mut_ty_or_opt);
                                let skip_unknown = inherits
                                    && val_origins.is_empty()
                                    && carried_pairs.contains(&(*binding, *value))
                                    && empty_carry_regs.contains(value);
                                if !skip_unknown {
                                    self.join_inherited(*binding, inherits, &val_origins);
                                }
                            }
                            None => {
                                if !val_origins.is_empty() {
                                    self.join_binding(*binding, &val_origins);
                                }
                            }
                        }
                    }
                    Instr::Drop { .. } => {}
                }
            }
        }
    }

    fn walk_callback_mir(
        &mut self,
        sig: Option<&fortis_graph::FnType>,
        arg_origins: &[Origins],
        at: Span,
    ) {
        let vars: BTreeSet<EffectParamId> = sig
            .map(|sig| sig.trace_vars().collect())
            .unwrap_or_default();
        let writes = sig.is_none_or(|sig| match sig.trace() {
            Some(trace) if trace.settled => {
                !trace.vars.is_empty() || trace.mask.contains(crate::contracts::write_bit())
            }
            _ => !sig.forbids(crate::WRITE),
        });
        for (i, origins) in arg_origins.iter().enumerate() {
            let place = sig.is_some_and(|sig| {
                sig.params.get(i).is_some_and(is_borrowed_mut_ty_or_opt)
            });
            if !writes || !place {
                continue;
            }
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
        if writes {
            let unknown = BTreeSet::from([Origin::UnknownExternal]);
            if vars.is_empty() {
                self.record_direct_write(&unknown, at);
            } else {
                self.record_conditional_write("<value>", Demand::Unknown, &unknown, at, &vars, false);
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
            let Some(default_mir) = self.ctx.mir.defaults.get(&key) else {
                continue;
            };
            if self.unfolding.contains(&key) {
                continue;
            }
            self.unfolding.push(key);
            self.walk_default_mir(default_mir, site);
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

    fn join_binding(&mut self, id: BindingId, origins: &Origins) {
        let entry = self.bindings.entry(id).or_default();
        for &o in origins {
            entry.insert(o);
        }
    }

    /// Conservatively joins a binding's origin with its source: if the type
    /// allows borrowing and `source` is empty, the binding is treated as external
    /// (S7) rather than owned.
    fn join_inherited(&mut self, id: BindingId, inherits: bool, src_origins: &Origins) {
        if inherits {
            if !src_origins.is_empty() {
                self.join_binding(id, src_origins);
            } else {
                self.join_binding(id, &BTreeSet::from([Origin::UnknownExternal]));
            }
        } else {
            self.join_binding(id, &BTreeSet::from([Origin::Owned(id)]));
        }
    }

    fn origins_of_binding(&self, id: BindingId) -> Origins {
        if let Some(known) = self.bindings.get(&id) {
            return known.clone();
        }
        let mut out = BTreeSet::new();
        match self.ctx.resolution.binding(id).map(|b| b.kind) {
            Some(BindingKind::Receiver) => {
                if self.receiver_owned {
                    out.insert(Origin::Owned(id));
                } else {
                    let kind = self.receiver_kind.unwrap_or(ReceiverKind::ExternalEntity);
                    out.insert(Origin::BorrowedReceiver(kind));
                }
            }
            _ => {
                out.insert(Origin::UnknownExternal);
            }
        }
        out
    }

    fn record_direct_write(&mut self, targets: &Origins, at: Span) {
        let mut hits_external = false;
        for &o in targets {
            if let Some(d) = o.as_demand() {
                self.direct_demands.insert(d);
            }
            match o {
                Origin::BorrowedParam(i) => {
                    self.written_summary.written_params.insert(i);
                    hits_external = true;
                }
                Origin::BorrowedReceiver(_) => {
                    self.written_summary.writes_receiver = true;
                    hits_external = true;
                }
                Origin::UnknownExternal => {
                    self.written_summary.unknown_external_write = true;
                    hits_external = true;
                }
                Origin::Owned(id) => {
                    if self.is_external_origin(Origin::Owned(id)) {
                        hits_external = true;
                    }
                }
            }
        }
        if hits_external && self.own_external_write.is_none() {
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
        let mut hits_external = false;
        for &o in caller_origins {
            match o {
                Origin::BorrowedParam(i) => {
                    self.written_summary.written_params.insert(i);
                    hits_external = true;
                }
                Origin::BorrowedReceiver(_) => {
                    self.written_summary.writes_receiver = true;
                    hits_external = true;
                }
                Origin::UnknownExternal => {
                    self.written_summary.unknown_external_write = true;
                    hits_external = true;
                }
                Origin::Owned(id) => {
                    if self.is_external_origin(Origin::Owned(id)) {
                        hits_external = true;
                    }
                }
            }
        }
        if hits_external && self.first_ext_call.is_none() {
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
        receiver_origins: Option<&Origins>,
        arg_origins: &[Origins],
        at: Span,
        lookup: Span,
    ) {
        let foreign = self
            .ctx
            .interfaces
            .get(callee)
            .filter(|(file, _)| *file != at.file);
        if foreign.is_none() {
            self.call_targets.insert(callee.to_string());
        }
        let summary = match foreign {
            Some((_, signature)) => signature.clone(),
            None => self.summaries.get(callee).cloned(),
        };
        let Some(summary) = summary else {
            return;
        };
        let boundary = foreign.is_some();
        if summary.is_empty() {
            return;
        }
        let unknown = BTreeSet::from([Origin::UnknownExternal]);
        let origins = |found: Option<&Origins>| {
            found
                .filter(|origins| !boundary || origins.iter().any(|o| o.is_external()))
                .cloned()
                .or_else(|| boundary.then(|| unknown.clone()))
        };
        for p_idx in summary.written_params {
            if let Some(orig) = origins(arg_origins.get(p_idx)) {
                self.record_callee_write(callee, Demand::Param(p_idx), &orig, at, boundary);
            }
        }
        if summary.writes_receiver
            && let Some(recv) = origins(receiver_origins)
        {
            self.record_callee_write(callee, Demand::Receiver, &recv, at, boundary);
        }
        if summary.unknown_external_write {
            self.record_callee_write(callee, Demand::Unknown, &unknown, at, boundary);
        }
        for (demand, vars) in &summary.conditional {
            let found = match demand {
                Demand::Param(i) => origins(arg_origins.get(*i)),
                Demand::Receiver => origins(receiver_origins),
                Demand::Unknown => Some(unknown.clone()),
            };
            let Some(orig) = found else { continue };
            match self.condition_at(vars, lookup) {
                None => {
                    self.record_callee_write(callee, *demand, &orig, at, boundary);
                }
                Some(remaining) if remaining.is_empty() => {}
                Some(remaining) => {
                    self.record_conditional_write(
                        callee,
                        *demand,
                        &orig,
                        at,
                        &remaining,
                        boundary,
                    );
                }
            }
        }
    }

    fn condition_at(
        &self,
        vars: &BTreeSet<EffectParamId>,
        at: Span,
    ) -> Option<BTreeSet<EffectParamId>> {
        let subst = self.ctx.substs.get(&(at.file, at.start, at.end));
        let write = crate::contracts::write_bit();
        let mut remaining = BTreeSet::new();
        for id in vars {
            match subst.and_then(|subst| subst.get(id)) {
                Some(set) => {
                    if set.mask.contains(write) {
                        return None;
                    }
                    remaining.extend(set.vars.iter().copied());
                }
                None => {
                    remaining.insert(*id);
                }
            }
        }
        Some(remaining)
    }
}

fn reachable_blocks(graph: &Graph) -> Vec<bool> {
    let mut seen = vec![false; graph.blocks.len()];
    if seen.is_empty() {
        return seen;
    }
    let mut queue = VecDeque::from([0usize]);
    seen[0] = true;
    while let Some(b) = queue.pop_front() {
        for succ in graph.after(BlockId(b as u32)) {
            let s = succ.0 as usize;
            if s < seen.len() && !seen[s] {
                seen[s] = true;
                queue.push_back(s);
            }
        }
    }
    seen
}

fn is_borrowed_mut_ty(ty: &Ty) -> bool {
    matches!(ty, Ty::MutRef(_) | Ty::MutSpan(_) | Ty::MutPtr(_))
}

fn is_borrowed_mut_ty_or_opt(ty: &Ty) -> bool {
    is_borrowed_mut_ty(ty) || matches!(ty, Ty::Optional(inner) if is_borrowed_mut_ty(inner))
}

fn collect_bodies(
    program: &Program,
    resolution: &Resolution,
    functions: &HashMap<&str, Signature>,
    types: &HashMap<String, TypeInfo>,
) -> Vec<BodySpec> {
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
            receiver_owned: false,
            receiver_kind: None,
            public: f.vis.is_public(),
            writes_receiver: false,
            atomic: false,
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
                receiver_kind: None,
                public: m.vis.is_public(),
                writes_receiver: false,
                atomic: false,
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
                receiver_owned: false,
                receiver_kind: Some(if kind_is_cell {
                    ReceiverKind::CellState
                } else {
                    ReceiverKind::ExternalEntity
                }),
                public: m.vis.is_public(),
                writes_receiver: m.writes,
                atomic: m.atomic,
            });
        }
    }
    let enums_empty = HashMap::new();
    for f in crate::nested_functions(program) {
        let generics = crate::generics_around(program, f.name_span);
        let param_bindings = f
            .params
            .iter()
            .map(|p| {
                let ty = crate::resolve_in(&p.ty, &enums_empty, types, &generics, &[])
                    .unwrap_or_else(|| Ty::Var("?".into()));
                (resolution.declared_at(p.name_span, &p.name), ty)
            })
            .collect();
        out.push(BodySpec {
            key: crate::nested_key(f),
            file: f.body.span.file,
            param_bindings,
            receiver_owned: false,
            receiver_kind: None,
            public: false,
            writes_receiver: false,
            atomic: false,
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
            interfaces: &HashMap::new(),
            substs: &substs,
        };
        let mut walker = MirWalker::new(&ctx, &summaries, HashMap::new(), None, false, None);
        assert_eq!(
            walker.origins_of_binding(BindingId(999)),
            BTreeSet::from([Origin::UnknownExternal])
        );
        let empty = BTreeSet::new();
        walker.join_inherited(BindingId(42), true, &empty);
        assert_eq!(
            walker.origins_of_binding(BindingId(42)),
            BTreeSet::from([Origin::UnknownExternal])
        );
        walker.join_inherited(BindingId(43), false, &empty);
        assert_eq!(
            walker.origins_of_binding(BindingId(43)),
            BTreeSet::from([Origin::Owned(BindingId(43))])
        );
    }
}
