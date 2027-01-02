//! Ownership checking on verified typed MIR.
//!
//! A forward may-analysis tracks unavailable projections and reaching loan
//! origins. Backward liveness limits loans to edges that still need the holder.
//! Diagnostics are emitted in a separate pass over the converged states.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

use fortis_diagnostics::{Diagnostic, Sink, Span, codes};
use fortis_graph::{ARMED, Access, BlockId, Graph, Instr, Op, PARKED, Part, Piece, PlaceUse, Reg, StoreRole};
use fortis_tree::{BinOp, BindingId, BindingKind, Program, Resolution, TypeKind, UnOp};

use crate::{capabilities, Checker, Payloads, Tables, Ty, TypeInfo, Walk, carries_owned, is_fallible_view, is_view, mir::{MirBody, ProgramMir}, moves_whole, reaches, variant_fields};

/// Formats a quoted key literal using the escapes accepted by the lexer.
fn format_key(raw: &str) -> String {
    let inner = raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(raw);
    let mut out = String::with_capacity(inner.len() + 2);
    out.push('"');
    for ch in inner.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            '{' => out.push_str("\\{"),
            '}' => out.push_str("\\}"),
            c if c.is_control() => {
                out.push_str(&format!("\\u{{{:x}}}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Step {
    Field(String),
    Number(i128),
    /// A text literal as a map key.
    Key(String),
    Index,
    /// Widen a projection that a traversal through recursive pointers can
    /// extend on each back edge. Any suffix may be reached.
    Tail,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Place {
    root: BindingId,
    path: Vec<Step>,
}

impl Place {
    fn local(root: BindingId) -> Self {
        Self { root, path: Vec::new() }
    }

    fn overlaps(&self, other: &Self) -> bool {
        self.root == other.root && self.path.iter().zip(&other.path).all(|(a, b)| {
            match (a, b) {
                (Step::Field(a), Step::Field(b)) => a == b,
                (Step::Number(a), Step::Number(b)) => a == b,
                (Step::Tail, _) | (_, Step::Tail) => true,
                (Step::Field(_), _) | (_, Step::Field(_)) => false,
                _ => true,
            }
        })
    }

    fn replaces(&self, other: &Self) -> bool {
        self.path.len() <= other.path.len() && self.overlaps(other)
    }

    fn projected(&self, suffix: &[Step], limit: usize) -> Self {
        let mut place = self.clone();
        if !place.path.ends_with(&[Step::Tail]) {
            place.path.extend_from_slice(suffix);
            if place.path.len() > limit {
                place.path.truncate(limit);
                place.path.push(Step::Tail);
            }
        }
        place
    }

    /// A loan into an indexed collection protects the collection, even
    /// when the source expression uses a constant index.
    fn loan_conflicts(&self, other: &Self) -> bool {
        if self.root != other.root {
            return false;
        }
        for (a, b) in self.path.iter().zip(&other.path) {
            match (a, b) {
                (Step::Field(a), Step::Field(b)) if a == b => {}
                (Step::Tail, _) | (_, Step::Tail) => return true,
                (Step::Field(_), _) | (_, Step::Field(_)) => return false,
                _ => return true,
            }
        }
        true
    }

    /// Whether a change in place at `other` may be seen in the value here.
    /// Different literal indices and keys name different elements.
    fn shares(&self, other: &Self) -> bool {
        self.root == other.root && self.path.iter().zip(&other.path).all(|(a, b)| {
            match (a, b) {
                (Step::Field(_), Step::Field(_))
                | (Step::Number(_), Step::Number(_))
                | (Step::Key(_), Step::Key(_)) => a == b,
                _ => true,
            }
        })
    }

    fn owned(&self) -> Self {
        let mut place = self.clone();
        let fields = place.path.iter().take_while(|s| matches!(s, Step::Field(_))).count();
        place.path.truncate(fields);
        place
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Moved {
    span: Span,
    place: Place,
    text: Option<String>,
    access: Access,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Loan {
    place: Place,
    change: bool,
    made: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Hold {
    Shared,
    Exclusive,
    Operand,
    Receiver,
    /// A base that its call or index reads after the later operands.
    Reader,
}

const OUT_OF_POINTER: &str = "cannot move an owned value out of a pointer";

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Held {
    place: Place,
    kind: Hold,
    made: Span,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Value {
    place: Option<Place>,
    root_span: Option<Span>,
    via: Option<BindingId>,
    span: Option<Span>,
    deref: bool,
    loans: BTreeSet<Loan>,
    /// Places a found element may be borrowed from before wrapping it into `~`.
    origins: BTreeSet<Place>,
    /// Bindings whose spans this value may hold. A span is copied by reading, so
    /// this set does not forbid touching the source; it only tells arguments of
    /// one call apart.
    spans: BTreeSet<BindingId>,
    held: BTreeSet<Held>,
    viewed: bool,
    taken: bool,
}

impl Value {
    /// Adds the binding's own spans next to those it was given on one path.
    fn keep_own(&mut self, id: BindingId) {
        if !self.spans.is_empty() {
            self.spans.insert(id);
        }
    }

    fn project(mut self, path: &[Step], limit: usize, through: bool) -> Self {
        self.place = self.place.map(|p| p.projected(path, limit));
        if !through {
            self.loans = self.loans.into_iter().map(|mut loan| {
                loan.place = loan.place.projected(path, limit);
                loan
            }).collect();
            self.origins = self.origins.into_iter()
                .map(|place| place.projected(path, limit))
                .collect();
        }
        self.held.clear();
        self
    }

    fn merge(&mut self, other: &Self) {
        if self.place != other.place {
            self.place = None;
        }
        self.root_span = self.root_span.or(other.root_span);
        if self.via != other.via { self.via = None; }
        self.span = self.span.or(other.span);
        self.deref |= other.deref;
        self.viewed |= other.viewed;
        self.taken |= other.taken;
        self.loans.extend(other.loans.iter().cloned());
        self.origins.extend(other.origins.iter().cloned());
        self.spans.extend(&other.spans);
        self.held.extend(other.held.iter().cloned());
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ScopedUse {
    value: Value,
    frozen: bool,
    step: bool,
    search: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct State {
    moved: BTreeSet<Moved>,
    bindings: BTreeMap<BindingId, Value>,
    registers: BTreeMap<Reg, Value>,
    scopes: BTreeMap<Reg, ScopedUse>,
}

impl State {
    fn merge(&mut self, other: &Self) {
        self.moved.extend(other.moved.iter().cloned());
        // A binding missing on one path still holds what it was given: itself.
        for (id, value) in &mut self.bindings {
            if !other.bindings.contains_key(id) {
                value.keep_own(*id);
            }
        }
        for (id, value) in &other.bindings {
            self.bindings.entry(*id)
                .and_modify(|old| old.merge(value))
                .or_insert_with(|| {
                    let mut value = value.clone();
                    value.keep_own(*id);
                    value
                });
        }
        for (reg, value) in &other.registers {
            self.registers.entry(*reg)
                .and_modify(|old| old.merge(value))
                .or_insert_with(|| value.clone());
        }
        for (r, walk) in &other.scopes {
            self.scopes.entry(*r)
                .and_modify(|old| old.value.merge(&walk.value))
                .or_insert_with(|| walk.clone());
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Touch {
    Read,
    Write,
    Update,
    Push,
    Pop,
    Replace,
    Give,
}

struct GiveCheck<'a> {
    program: &'a Program,
    resolution: &'a Resolution,
    enums: &'a HashMap<String, Vec<String>>,
    types: &'a HashMap<String, TypeInfo>,
    payloads: &'a Payloads,
    span_typed: HashMap<(u32, u32, u32), Ty>,
    said: HashSet<(u32, u32, u32)>,
    lent_said: HashSet<Span>,
    /// Calls whose fault may look into more than one argument.
    several_sources: HashSet<Span>,
    view_said: HashSet<Span>,
}

struct Body<'a> {
    mir: &'a MirBody,
    defs: BTreeMap<Reg, (&'a Op, Span)>,
    live: Vec<Vec<Live>>,
    successors: Vec<Vec<BlockId>>,
    /// A path longer than the number of projection operations in this body
    /// must have been composed repeatedly along a loop.
    projection_limit: usize,
}

#[derive(Clone, Default, PartialEq, Eq)]
struct Live {
    bindings: BTreeSet<BindingId>,
    regs: BTreeSet<Reg>,
}

/// Facts that can rule out a branch without evaluating user code.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact {
    Bool(bool),
    /// Slot flag of a planned rollback (`lower/plan.rs`).
    Int(i64),
    Present,
    Empty,
    EmptyList,
}

#[derive(Clone, Default, PartialEq, Eq)]
struct Facts {
    bindings: BTreeMap<BindingId, Fact>,
    registers: BTreeMap<Reg, Fact>,
}

impl Facts {
    fn merge(&mut self, other: &Self) -> bool {
        let old_len = self.bindings.len() + self.registers.len();
        self.bindings.retain(|id, fact| other.bindings.get(id) == Some(fact));
        self.registers.retain(|reg, fact| other.registers.get(reg) == Some(fact));
        self.bindings.len() + self.registers.len() != old_len
    }
}

pub(crate) fn check_given(
    source: &Program,
    program: &ProgramMir,
    resolution: &Resolution,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
    sink: &mut Sink,
) {
    let mut check = GiveCheck {
        program: source,
        resolution, enums, types, payloads,
        span_typed: HashMap::new(),
        said: HashSet::new(),
        lent_said: HashSet::new(),
        several_sources: HashSet::new(),
        view_said: HashSet::new(),
    };
    let mut bodies: Vec<_> = program.bodies.values()
        .chain(program.defaults.values().map(|(_, body)| body))
        .chain(program.requires.iter().map(|(_, body)| body))
        .collect();
    bodies.sort_by_key(|body| body.meta.place_uses.values().flatten().map(|u| u.span).min());
    for mir in bodies {
        let body = Body::new(mir);
        check.check_body(&body, sink);
    }
}

/// Reports successful exits that can be reached inside an armed local frame
/// without re-entering the frame through its dynamic entry block.
pub(crate) fn check_armed_exits(program: &ProgramMir, sink: &mut Sink) {
    fn reaches(
        graph: &Graph,
        from: BlockId,
        to: BlockId,
        banned: BlockId,
    ) -> bool {
        if from == to {
            return true;
        }
        let mut seen = vec![false; graph.blocks.len()];
        let mut queue = VecDeque::from([from]);
        seen[from.0 as usize] = true;
        while let Some(at) = queue.pop_front() {
            for next in graph.after(at) {
                if next == banned
                    || seen[next.0 as usize]
                {
                    continue;
                }
                if next == to {
                    return true;
                }
                seen[next.0 as usize] = true;
                queue.push_back(next);
            }
        }
        false
    }
    let bodies = program
        .bodies
        .values()
        .chain(program.defaults.values().map(|(_, b)| b))
        .chain(program.requires.iter().map(|(_, b)| b));
    for mir in bodies {
        let graph = &mir.graph;
        let meta = &mir.meta;
        if meta.success_exits.is_empty() {
            continue;
        }
        let reachable = fortis_graph::reachable_blocks(graph);
        for exit in &meta.success_exits {
            if !reachable[exit.block.0 as usize] {
                continue;
            }
            for &frame in &exit.frames {
                let Some(&entry) =
                    meta.frame_entries.get(&frame)
                else {
                    continue;
                };
                let mut fired = None;
                for arm in &meta.arming {
                    if arm.frame != frame
                        || !reachable[arm.block.0 as usize]
                    {
                        continue;
                    }
                    if !reaches(graph, entry, arm.block, entry) {
                        continue;
                    }
                    if reaches(
                        graph,
                        arm.block,
                        exit.block,
                        entry,
                    ) {
                        fired = Some(arm.span);
                        break;
                    }
                }
                if let Some(span) = fired {
                    sink.push(
                        Diagnostic::error(
                            codes::E5023,
                            "this exit can happen after the local \
                             rollback is armed",
                            exit.span,
                        )
                        .with_place(
                            span,
                            "a rollback is armed here on a path to \
                             this exit",
                        )
                        .with_note(
                            "an armed local frame leaves only through \
                             its branches or on a fault",
                        )
                        .with_help(
                            "leave with a fault such as `~Skip {}?;` \
                             and return in its branch, or move the \
                             exit before the first rollback",
                        ),
                    );
                }
            }
        }
    }
}

/// Registers read in a block other than the one that sets them.
fn shared_registers(graph: &Graph) -> BTreeSet<Reg> {
    let mut shared = BTreeSet::new();
    for block in &graph.blocks {
        let mut own = BTreeSet::new();
        for instr in &block.instrs {
            match instr {
                Instr::Set { dest, op, .. } => {
                    shared.extend(op.operands().into_iter().filter(|r| !own.contains(r)));
                    own.insert(*dest);
                }
                Instr::Store { value, .. } if !own.contains(value) => {
                    shared.insert(*value);
                }
                _ => {}
            }
        }
        if let fortis_graph::End::Branch { cond, .. } = &block.end
            && !own.contains(cond)
        {
            shared.insert(*cond);
        }
    }
    shared
}

impl<'a> Body<'a> {
    fn new(mir: &'a MirBody) -> Self {
        let graph = &mir.graph;
        let defs: BTreeMap<_, _> = graph.blocks.iter().flat_map(|b| &b.instrs)
            .filter_map(|i| match i {
                Instr::Set { dest, op, span } => Some((*dest, (op, *span))),
                _ => None,
            }).collect();
        let projection_limit = defs.values().filter(|(op, _)| {
            matches!(op, Op::Field { .. } | Op::Index { .. } | Op::Next { .. })
        }).count().max(1);

        let mut body = Self { mir, defs, live: Vec::new(), successors: Vec::new(), projection_limit };
        body.successors = body.reachable_edges();
        body.live = body.live_points();
        body
    }

    fn live_points(&self) -> Vec<Vec<Live>> {
        let graph = self.graph();
        let edges = fortis_graph::reachable_on(graph, |block| self.successors[block.0 as usize].clone());
        let mut points: Vec<_> = graph.blocks.iter()
            .map(|block| vec![Live::default(); block.instrs.len() + 1]).collect();
        loop {
            let mut changed = false;
            for (no, block) in graph.blocks.iter().enumerate().rev() {
                let mut needed = Live { bindings: edges.out[no].clone(), regs: BTreeSet::new() };
                for to in &self.successors[no] {
                    needed.regs.extend(&points[to.0 as usize][0].regs);
                    if let Some(usage) = self.mir.meta.edge_uses.get(&(no as u32, to.0)) {
                        needed.regs.insert(usage.value);
                    }
                }
                match &block.end {
                    fortis_graph::End::Branch { cond, .. }
                    | fortis_graph::End::Return(Some(cond)) => {
                        needed.regs.insert(*cond);
                    }
                    _ => {}
                }
                for at in (0..=block.instrs.len()).rev() {
                    match block.instrs.get(at) {
                        Some(Instr::Set { dest, op, .. }) => {
                            needed.regs.remove(dest);
                            needed.regs.extend(op.operands());
                            if let Op::Load { binding, .. } = op {
                                needed.bindings.insert(*binding);
                            }
                        }
                        Some(Instr::Store { binding, value, .. }) => {
                            needed.bindings.remove(binding);
                            needed.regs.insert(*value);
                        }
                        Some(Instr::Drop { binding, .. }) => {
                            needed.bindings.remove(binding);
                        }
                        None => {}
                    }
                    if let Some(uses) = self.mir.meta.place_uses.get(&(no as u32, at)) {
                        needed.regs.extend(uses.iter().map(|u| u.value));
                    }
                    changed |= points[no][at] != needed;
                    points[no][at] = needed.clone();
                }
            }
            if !changed {
                return points;
            }
        }
    }

    fn graph(&self) -> &Graph {
        &self.mir.graph
    }

    fn ty(&self, reg: Reg) -> Option<&Ty> {
        self.graph().reg_types.get(reg.0 as usize)?.as_ref()
    }

    fn source_ty(&self, reg: Reg) -> Option<&Ty> {
        self.mir.meta.source_types.get(&reg).or_else(|| self.ty(reg))
    }

    fn reachable_edges(&self) -> Vec<Vec<BlockId>> {
        let graph = self.graph();
        let live = fortis_graph::reachable_on(graph, |block| graph.after(block)).out;
        let shared = shared_registers(graph);
        let mut incoming = vec![None; graph.blocks.len()];
        let mut edges = vec![Vec::new(); graph.blocks.len()];
        incoming[0] = Some(Facts::default());
        let mut work = VecDeque::from([graph.entry()]);
        let mut queued = BTreeSet::from([graph.entry()]);
        while let Some(block) = work.pop_front() {
            queued.remove(&block);
            let no = block.0 as usize;
            let mut facts = incoming[no].clone().unwrap_or_default();
            for instr in &graph.blocks[no].instrs {
                match instr {
                    Instr::Set { dest, op, .. } => {
                        if let Some(fact) = self.evaluate_fact(op, &facts) {
                            facts.registers.insert(*dest, fact);
                        } else {
                            facts.registers.remove(dest);
                        }
                        // Aliases can change slots across an opaque operation.
                        // Rollback flags are minted, and nothing takes their address.
                        if self.may_mutate(op) {
                            facts.bindings.retain(|id, fact| {
                                matches!(fact, Fact::Int(_)) && graph.is_minted(*id)
                            });
                            facts.registers.retain(|_, v| *v != Fact::EmptyList);
                        }
                    }
                    Instr::Store { binding, value, .. } => {
                        if let Some(fact) = facts.registers.get(value) {
                            facts.bindings.insert(*binding, *fact);
                        } else {
                            facts.bindings.remove(binding);
                        }
                    }
                    Instr::Drop { binding, .. } => {
                        facts.bindings.remove(binding);
                    }
                }
            }
            edges[no] = match graph.blocks[no].end {
                fortis_graph::End::Branch { cond, then, other } => match facts.registers.get(&cond) {
                    Some(Fact::Bool(true)) => vec![then],
                    Some(Fact::Bool(false)) => vec![other],
                    _ => graph.after(block),
                },
                _ => graph.after(block),
            };
            // Facts nobody reads later would be copied through every block.
            facts.bindings.retain(|id, _| live[no].contains(id));
            facts.registers.retain(|reg, _| shared.contains(reg));
            for &to in &edges[no] {
                let target = &mut incoming[to.0 as usize];
                let change = match target {
                    Some(old) => old.merge(&facts),
                    None => {
                        *target = Some(facts.clone());
                        true
                    }
                };
                if change && queued.insert(to) {
                    work.push_back(to);
                }
            }
        }
        edges
    }

    fn evaluate_fact(&self, op: &Op, facts: &Facts) -> Option<Fact> {
        match op {
            Op::Const(text) if text == "true" => Some(Fact::Bool(true)),
            Op::Const(text) if text == "false" => Some(Fact::Bool(false)),
            Op::Const(text) => text.parse().ok().map(Fact::Int),
            // Every exit of a frame carries an undo for each slot of the frame. The
            // slot flag tells the exits that precede the arming from the rest.
            Op::Binary { op: op @ (BinOp::Eq | BinOp::Ne), left, right }
                if self.is_rollback_flag(*left) =>
            {
                let (Some(Fact::Int(flag)), Some(Fact::Int(mark))) =
                    (facts.registers.get(left), facts.registers.get(right))
                else {
                    return None;
                };
                Some(Fact::Bool((flag == mark) == (*op == BinOp::Eq)))
            }
            Op::List(items) if items.is_empty() => Some(Fact::EmptyList),
            Op::Load { binding, .. } => facts.bindings.get(binding).copied(),
            Op::WrapMaybe { .. } => Some(Fact::Present),
            Op::EmptyMaybe { .. } => Some(Fact::Empty),
            Op::Present(reg) => match facts.registers.get(reg) {
                Some(Fact::Present) => Some(Fact::Bool(true)),
                Some(Fact::Empty) => Some(Fact::Bool(false)),
                _ => self.ty(*reg)
                    .filter(|ty| !matches!(ty.behind(), Ty::Optional(..) | Ty::Var(_)))
                    .map(|_| Fact::Bool(true)),
            },
            Op::MethodCall { base, name, .. }
                if self.is_list_query(*base, name)
                    && facts.registers.get(base) == Some(&Fact::EmptyList) =>
            {
                Some(Fact::Empty)
            }
            _ => None,
        }
    }

    fn is_rollback_flag(&self, reg: Reg) -> bool {
        matches!(
            self.defs.get(&reg),
            Some((Op::Load { binding, name }, _))
                if name == ARMED && self.graph().is_minted(*binding)
        )
    }

    fn is_list_query(&self, base: Reg, name: &str) -> bool {
        matches!(self.ty(base), Some(Ty::List(_))) && matches!(name, "first" | "last" | "at")
    }

    fn may_mutate(&self, op: &Op) -> bool {
        match op {
            Op::MethodCall { base, name, .. } => !self.is_list_query(*base, name),
            Op::Unary { op: UnOp::AddrMut, .. } | Op::Call { .. } | Op::CallValue { .. }
            | Op::Message { .. } | Op::WriteThrough { .. } | Op::Replace { .. } => true,
            _ => false,
        }
    }

    fn part(&self, part: &Part) -> Step {
        match part {
            Part::Field(name) => Step::Field(name.clone()),
            Part::Index(reg) => self.index(*reg),
        }
    }

    fn index(&self, reg: Reg) -> Step {
        match self.defs.get(&reg) {
            Some((Op::Const(n), _)) if n.starts_with('"') => Step::Key(n.clone()),
            Some((Op::Const(n), _)) => n.replace('_', "").parse::<i128>()
                .map_or(Step::Index, Step::Number),
            _ => Step::Index,
        }
    }

    fn use_of(&self, from: BlockId, at: usize, binding: BindingId) -> Option<Span> {
        let mut todo = VecDeque::from([(from, at)]);
        let mut seen = BTreeSet::new();
        while let Some((block, index)) = todo.pop_front() {
            if !seen.insert((block, index)) {
                continue;
            }
            let mut stopped = false;
            for instr in &self.graph().blocks[block.0 as usize].instrs[index..] {
                match instr {
                    Instr::Set { op: Op::Load { binding: src, .. }, span, .. } if *src == binding => {
                        return Some(*span);
                    }
                    Instr::Store { binding: to, .. } | Instr::Drop { binding: to, .. } if *to == binding => {
                        stopped = true;
                        break;
                    }
                    _ => {}
                }
            }
            if !stopped {
                todo.extend(self.successors[block.0 as usize].iter().copied().filter(|to| {
                    self.live[to.0 as usize][0].bindings.contains(&binding)
                }).map(|to| (to, 0)));
            }
        }
        None
    }
}

impl GiveCheck<'_> {
    fn whole(&self, ty: &Ty) -> bool {
        moves_whole(ty, self.types, self.payloads)
    }

    fn owns(&self, ty: &Ty) -> bool {
        carries_owned(ty, &Tables {
            enums: self.enums,
            types: self.types,
            payloads: self.payloads,
        }) || reaches(ty, self.types, self.payloads, &|t| {
            matches!(t, Ty::Var(_))
        })
    }

    fn tables(&self) -> Tables<'_> {
        Tables { enums: self.enums, types: self.types, payloads: self.payloads }
    }

    /// A value that holds views inside a named fault.
    fn carrier(&self, ty: &Ty) -> bool {
        is_view(ty, &self.tables()) || is_fallible_view(ty, &self.tables())
    }

    /// A value whose loans outlive the instruction that made it.
    fn lends(&self, ty: &Ty) -> bool {
        carries_loan(ty) || self.carrier(ty)
    }

    /// Type of a place's root binding, or of the load that defines it.
    fn root_ty(&self, body: &Body<'_>, root: BindingId) -> Option<Ty> {
        let graph = body.graph();
        graph.binding_types.get(&root).cloned().or_else(|| {
            graph.blocks.iter().flat_map(|b| &b.instrs).find_map(|i| match i {
                Instr::Set { dest, op: Op::Load { binding, .. }, .. } if *binding == root => {
                    body.ty(*dest).cloned()
                }
                _ => None,
            })
        })
    }

    /// Places the views in `value` may look into. Empty means unknown for a bare reference.
    fn sources(&self, body: &Body<'_>, value: &Value) -> BTreeSet<Loan> {
        let Some(made) = value.span else { return BTreeSet::new() };
        let mut out: BTreeSet<_> = value.loans.iter().cloned()
            .map(|l| Loan { change: false, ..l })
            .chain(value.origins.iter().cloned().map(|place| Loan { place, change: false, made }))
            .collect();
        if let Some(place) = &value.place {
            let ty = self.root_ty(body, place.root);
            let carrier = ty.as_ref().is_some_and(|t| self.carrier(t.behind()));
            let handle = ty.as_ref().is_some_and(|t| matches!(t, Ty::Ref(_) | Ty::MutRef(_)));
            let param = body.graph().params.iter().any(|(id, _, _)| *id == place.root);
            // A local `Ref` adds nothing to its own sources. A local `MutRef` is kept:
            // a write through it must still meet this loan.
            let shared = ty.as_ref().is_some_and(|t| matches!(t, Ty::Ref(_)));
            let keep = !carrier && (!handle || param || !shared && !out.is_empty());
            if keep {
                out.insert(Loan { place: place.clone(), change: false, made });
            }
        }
        out
    }

    fn targets_of(&self, ty: &Ty, out: &mut Vec<Ty>) {
        match ty {
            Ty::Data(name, args) => {
                let Some(info) = self.types.get(name) else { return };
                let bound = crate::bind_of(&info.generics, args);
                for (_, field, _) in &info.fields {
                    if let Ty::Ref(v) = Checker::substitute(field, &bound) {
                        out.push(*v);
                    }
                }
            }
            Ty::Enum(name) => {
                for (_, field) in variant_fields(self.payloads, name) {
                    if let Ty::Ref(v) = field {
                        out.push((**v).clone());
                    }
                }
            }
            _ => {}
        }
    }

    fn targets(&self, ty: &Ty) -> Vec<Ty> {
        let mut out = Vec::new();
        match ty.behind() {
            Ty::Optional(_, faults) => {
                for atom in faults.types() {
                    self.targets_of(atom, &mut out);
                }
            }
            other => self.targets_of(other, &mut out),
        }
        out
    }

    fn may_view(&self, from: &Ty, result: &Ty) -> bool {
        self.targets(result).iter().any(|v| {
            Checker::holds_var(v)
                || reaches(from, self.types, self.payloads, &|t| t == v || matches!(t, Ty::Var(_)))
        })
    }

    fn declared_method(&self, body: &Body<'_>, base: Reg, name: &str) -> bool {
        match body.ty(base).map(Ty::behind) {
            Some(Ty::Data(owner, _)) => self.types.get(owner).is_some_and(|t| {
                t.methods.contains_key(name.trim_end_matches('~'))
            }),
            _ => false,
        }
    }

    fn inputs(&self, body: &Body<'_>, op: &Op, dest: Reg) -> Vec<Reg> {
        let result = body.ty(dest);
        match op {
            Op::Call { args, .. } => {
                let Some(result) = result else { return Vec::new() };
                args.iter().copied().filter(|r| {
                    let Some(ty) = body.ty(*r) else { return false };
                    if !matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) {
                        return false;
                    }
                    self.may_view(ty.behind(), result)
                }).collect()
            }
            Op::MethodCall { base, name, args } if self.declared_method(body, *base, name) => {
                let Some(result) = result else { return Vec::new() };
                args.iter().copied().filter(|r| {
                    let Some(ty) = body.ty(*r) else { return false };
                    if !matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) {
                        return false;
                    }
                    self.may_view(ty.behind(), result)
                }).collect()
            }
            _ => op.operands().into_iter().filter(|r| {
                body.ty(*r).is_some_and(|t| {
                    matches!(t, Ty::Ref(_) | Ty::MutRef(_)) || self.carrier(t)
                })
            }).collect(),
        }
    }

    fn check_body(&mut self, body: &Body<'_>, sink: &mut Sink) {
        let graph = body.graph();
        let mut incoming = vec![None; graph.blocks.len()];
        incoming[0] = Some(State::default());
        let mut work = VecDeque::from([graph.entry()]);
        let mut queued = BTreeSet::from([graph.entry()]);
        while let Some(block) = work.pop_front() {
            queued.remove(&block);
            let mut state = incoming[block.0 as usize].clone().unwrap_or_default();
            let regs = self.transfer(body, block, &mut state, None);
            for &to in &body.successors[block.0 as usize] {
                let input = &mut incoming[to.0 as usize];
                let live = &body.live[to.0 as usize][0];
                let mut edge = state.clone();
                self.on_edge(body, block, to, &regs, &mut edge, None);
                edge.bindings.retain(|id, _| live.bindings.contains(id));
                edge.registers = regs.iter().filter(|(reg, _)| live.regs.contains(reg))
                    .map(|(reg, value)| (*reg, value.clone())).collect();
                let changed = match input {
                    Some(old) => {
                        let was = old.clone();
                        old.merge(&edge);
                        *old != was
                    }
                    None => {
                        *input = Some(edge);
                        true
                    }
                };
                if changed && queued.insert(to) {
                    work.push_back(to);
                }
            }
        }

        for (&reg, &(_, span)) in &body.defs {
            if let Some(ty) = body.ty(reg) {
                self.span_typed.insert(span_key(span), ty.clone());
            }
        }
        for (&reg, ty) in &body.mir.meta.source_types {
            if let Some((_, span)) = body.defs.get(&reg) {
                self.span_typed.insert(span_key(*span), ty.clone());
            }
        }
        for (no, input) in incoming.into_iter().enumerate() {
            if let Some(mut state) = input {
                let block = BlockId(no as u32);
                let regs = self.transfer(body, block, &mut state, Some(sink));
                for &to in &body.successors[block.0 as usize] {
                    self.on_edge(body, block, to, &regs, &mut state.clone(), Some(sink));
                }
            }
        }
    }

    fn on_edge(
        &mut self, body: &Body<'_>, block: BlockId, to: BlockId, regs: &BTreeMap<Reg, Value>,
        state: &mut State, sink: Option<&mut Sink>,
    ) {
        if let Some(usage) = body.mir.meta.edge_uses.get(&(block.0, to.0)) {
            let at = body.graph().blocks[block.0 as usize].instrs.len();
            let point = Point { body, block, at, edge: Some(to) };
            self.access(&point, state, &mut regs.clone(), usage, sink);
        }
    }

    fn transfer(
        &mut self,
        body: &Body<'_>,
        block: BlockId,
        state: &mut State,
        mut sink: Option<&mut Sink>,
    ) -> BTreeMap<Reg, Value> {
        let mut regs = std::mem::take(&mut state.registers);
        let instrs = &body.graph().blocks[block.0 as usize].instrs;
        for at in 0..=instrs.len() {
            let point = Point { body, block, at, edge: None };
            if let Some(uses) = body.mir.meta.place_uses.get(&(block.0, at)) {
                for access in uses {
                    self.access(&point, state, &mut regs, access, sink.as_deref_mut());
                }
            }
            match instrs.get(at) {
                Some(Instr::Set { dest, op, span }) => {
                    let mut value = self.value(body, state, &regs, *dest, op, *span);
                    if let Some(sink) = sink.as_deref_mut() {
                        self.check_op(&point, state, &regs, op, *dest, *span, sink);
                    }
                    self.absorb(body, state, &regs, op);
                    if let Some(access) = body.mir.meta.operands.get(dest) {
                        self.hold(body, *dest, &mut value, *access);
                    }
                    regs.insert(*dest, value);
                }
                Some(Instr::Store { binding, name, value, span }) => {
                    let v = regs.get(value).cloned().unwrap_or_default();
                    let role = body.mir.meta.stores.get(&(block.0, at)).copied();
                    let replace = matches!(body.defs.get(value), Some((Op::Replace { .. }, _)));
                    if !replace {
                        if role == Some(StoreRole::Assign) && let Some(sink) = sink.as_deref_mut() {
                            let place = Place::local(*binding);
                            self.conflicts(&point, state, &regs, &place, *span, Touch::Replace, None, sink);
                        }
                        // A parked operand only waits for its call: the call is the access.
                        if !matches!(role, Some(StoreRole::Assign))
                            && name != PARKED
                            && mutable_handle(body.graph().binding_types.get(binding))
                            && let Some(sink) = sink.as_deref_mut()
                            && let Some(place) = v.place.as_ref()
                        {
                            let at = v.span.unwrap_or(*span);
                            self.conflicts(&point, state, &regs, place, at, Touch::Write, Some(*value), sink);
                        }
                        state.moved.retain(|m| m.place.root != *binding);
                        if role == Some(StoreRole::BindByType) && let Some(sink) = sink.as_deref_mut() {
                            self.check_cell_scope(body, *binding, *value, &v, sink);
                        }
                        let mut saved = v;
                        // A carried pre-fill holds only the absence path; the produced
                        // path writes its own value and loans.
                        let stepped = |layer| body.graph().stepped.iter().any(|s| {
                            s.binding == *binding && s.value == *value && s.layer == layer
                        });
                        if stepped(fortis_graph::Layer::Carried)
                            && body.graph().stepped.iter().any(|s| {
                                s.binding == *binding
                                    && s.layer == fortis_graph::Layer::Produced
                            })
                        {
                            saved.loans.clear();
                            saved.origins.clear();
                        }
                        if !body.graph().binding_types.get(binding).or(body.ty(*value))
                            .is_some_and(|ty| self.holds_span(ty))
                        {
                            saved.spans.clear();
                        } else if saved.spans.is_empty() {
                            saved.spans.insert(*binding);
                        }
                        if role == Some(StoreRole::Bind { inherits: true })
                            && matches!(body.defs.get(value), Some((Op::Next { .. }, _)))
                        {
                            saved.loans.clear();
                        }
                        if !body.graph().is_minted(*binding) {
                            let ty = body.graph().binding_types.get(binding);
                            let made = saved.span.unwrap_or(*span);
                            // The new reference reaches its place through the one it
                            // was read from, so it borrows that path too, next to
                            // the places the older reference borrowed.
                            if let Some(ty @ (Ty::Ref(_) | Ty::MutRef(_) | Ty::Ptr(_) | Ty::MutPtr(_))) = ty
                                && let Some(place) = saved.place.as_ref().filter(|p| p.root != *binding)
                                && !self.root_ty(body, place.root)
                                    .is_some_and(|t| self.carrier(t.behind()))
                            {
                                let change = matches!(ty, Ty::MutRef(_) | Ty::MutPtr(_));
                                saved.loans.insert(Loan { place: place.clone(), change, made });
                            }
                            if role == Some(StoreRole::BindByType) {
                                saved.loans = saved.loans.into_iter().map(|l| Loan { made, ..l }).collect();
                            }
                            let param = self.resolution.binding(*binding)
                                .is_some_and(|b| matches!(
                                    b.kind,
                                    BindingKind::BlockParam | BindingKind::PatternBinding
                                ));
                            let keep = ty.is_some_and(|t| {
                                self.lends(t) || param && self.owns(t)
                            });
                            if !keep {
                                saved.loans.clear();
                            }
                            if let Some(sink) = sink.as_deref_mut() {
                                self.check_scope_outlives(*binding, *span, ty, &saved, sink);
                            }
                            saved.place = None;
                            saved.held.clear();
                            saved.deref = false;
                        }
                        state.bindings.insert(*binding, saved);
                    }
                }
                Some(Instr::Drop { binding, .. }) => {
                    state.bindings.remove(binding);
                }
                None => {}
            }
            if let Some(Instr::Set { op: Op::Replace { base, path, .. }, .. }) = instrs.get(at)
                && let Some(place) = regs.get(base).and_then(|v| v.place.as_ref())
            {
                let parts: Vec<_> = path.iter().map(|p| body.part(p)).collect();
                if !matches!(body.ty(*base), Some(Ty::MutRef(_))) {
                    let target = place.projected(&parts, body.projection_limit);
                    if target.path.iter().all(|p| matches!(p, Step::Field(_))) {
                        state.moved.retain(|m| !target.replaces(&m.place));
                    }
                }
            }
        }
        if let Some(sink) = sink.as_deref_mut() {
            if let fortis_graph::End::Return(Some(reg)) =
                body.graph().blocks[block.0 as usize].end
            {
                self.check_return_view(body, block, reg, &regs, sink);
            }
        }
        regs
    }

    fn value(
        &self,
        body: &Body<'_>,
        state: &State,
        regs: &BTreeMap<Reg, Value>,
        dest: Reg,
        op: &Op,
        span: Span,
    ) -> Value {
        let reg = |r: &Reg| regs.get(r).cloned().unwrap_or_default();
        let mut value = match op {
            Op::Load { binding, .. } => {
                let mut v = state.bindings.get(binding).cloned().unwrap_or_default();
                if !body.graph().is_minted(*binding) {
                    v.place = Some(Place::local(*binding));
                    v.root_span = Some(span);
                    v.via = Some(*binding);
                    v.held.clear();
                    v.viewed = true;
                }
                v
            }
            Op::FnValue { captured, .. } if captured.is_empty() => {
                Value { viewed: true, ..Value::default() }
            }
            Op::BeforeRun { .. } => Value { viewed: true, ..Value::default() },
            Op::Field { base, name } => {
                let through = body.ty(*base)
                    .is_some_and(|t| self.carrier(t.behind()));
                reg(base).project(&[Step::Field(name.clone())], body.projection_limit, through)
            }
            Op::Index { base, at } => reg(base).project(&[body.index(*at)], body.projection_limit, false),
            Op::Inside(base)
            | Op::FaultPart { value: base, .. }
            | Op::Widen { value: base }
            | Op::Fault { value: base, .. } => reg(base),
            Op::WrapMaybe { value: base } => {
                let mut v = reg(base);
                for place in std::mem::take(&mut v.origins) {
                    v.loans.insert(Loan { place, change: false, made: span });
                }
                v
            }
            Op::Next { source, .. } => {
                let mut v = reg(source);
                if let Some(place) = v.place.take() {
                    v.origins.insert(place);
                }
                for loan in std::mem::take(&mut v.loans) {
                    v.origins.insert(loan.place);
                }
                v
            }
            Op::Join(pieces)
                if body.ty(dest) == Some(&Ty::Text) =>
            {
                let mut loans = BTreeSet::new();
                for piece in pieces {
                    let Piece::Value(r) = piece else { continue };
                    let copied = body.ty(*r).is_some_and(|t| {
                        t.is_number()
                            || matches!(*t, Ty::Bool | Ty::Char)
                    });
                    if copied {
                        continue;
                    }
                    if let Some(v) = regs.get(r) {
                        loans.extend(self.sources(body, v));
                    }
                }
                Value { loans, ..Value::default() }
            }
            Op::Unary { op: UnOp::Deref, value } => {
                let mut v = reg(value);
                v.deref = true;
                v
            }
            Op::Unary { op: op @ (UnOp::Addr | UnOp::AddrMut), value }
                if matches!(body.ty(dest), Some(Ty::Ptr(_) | Ty::MutPtr(_))) =>
            {
                self.borrow(reg(value), *op == UnOp::AddrMut, span)
            }
            Op::MethodCall { base, name, args } if args.is_empty() && matches!(name.as_str(), "ref" | "mut_ref") => {
                self.borrow(reg(base), name == "mut_ref", span)
            }
            Op::MethodCall { base, name, .. } if name == "leave~" => {
                let mut v = reg(base);
                v.place = None;
                v
            }
            _ if body.ty(dest).is_some_and(|t| self.carrier(t)) && !passes_through(op) => {
                let loans = self.inputs(body, op, dest).into_iter()
                    .filter_map(|r| regs.get(&r))
                    .flat_map(|v| self.sources(body, v))
                    .collect();
                Value { loans, ..Value::default() }
            }
            Op::MethodCall { base, name, args }
                if matches!(name.as_str(), "get" | "first" | "last" | "at" | "or" | "or_stop") =>
            {
                let v = reg(base);
                let mut loans: BTreeSet<Loan> = v.loans.into_iter()
                    .map(|l| Loan { change: false, ..l }).collect();
                if name == "or" {
                    for arg in args {
                        if let Some(a) = regs.get(arg) {
                            loans.extend(a.loans.iter().cloned());
                            if let Some(place) = &a.place {
                                loans.insert(Loan {
                                    place: place.clone(),
                                    change: false,
                                    made: span,
                                });
                            }
                        }
                    }
                }
                Value {
                    // An answer that looks inside keeps the path it was found by.
                    place: v.place
                        .filter(|_| body.ty(dest).is_some_and(carries_loan))
                        .map(|p| p.projected(&[Step::Index], body.projection_limit)),
                    loans,
                    via: v.via,
                    root_span: v.root_span,
                    viewed: v.viewed,
                    taken: v.taken,
                    ..Value::default()
                }
            }
            _ => Value::default(),
        };
        if body.mir.meta.owned_answers.contains(&dest) {
            value.viewed = false;
            value.place = None;
        }
        value.spans = match op {
            _ if !body.ty(dest).is_some_and(|ty| self.holds_span(ty)) => BTreeSet::new(),
            Op::Load { binding, .. } if value.spans.is_empty() => BTreeSet::from([*binding]),
            Op::Load { .. } => value.spans,
            _ => op.operands().iter().filter_map(|r| regs.get(r)).flat_map(|v| &v.spans).copied().collect(),
        };
        value.span = Some(span);
        value
    }

    fn borrow(&self, value: Value, change: bool, made: Span) -> Value {
        let loans = value.place.into_iter().chain(value.loans.into_iter().map(|l| l.place))
            .map(|place| Loan { place, change, made }).collect();
        Value { loans, ..Value::default() }
    }

    fn holds_span(&self, ty: &Ty) -> bool {
        reaches(ty, self.types, self.payloads, &|t| matches!(t, Ty::MutSpan(_)))
    }

    /// Places a value of a mutable type changes: what it points at, and the
    /// owners of the spans inside it.
    fn changes(&self, ty: Option<&Ty>, value: &Value) -> BTreeSet<Place> {
        let mut places: BTreeSet<_> = value.spans.iter().map(|id| Place::local(*id)).collect();
        if matches!(ty, Some(Ty::MutRef(_) | Ty::MutPtr(_))) {
            places.extend(value.place.iter().cloned());
            places.extend(value.loans.iter().map(|l| l.place.clone()));
        }
        places
    }

    /// An operation that can store its operands adds their spans to the owner it
    /// changes, so a span read back out of a collection keeps its origin.
    fn absorb(&self, body: &Body<'_>, state: &mut State, regs: &BTreeMap<Reg, Value>, op: &Op) {
        let base = match op {
            Op::Replace { base, .. } | Op::WriteThrough { ptr: base, .. }
            | Op::MethodCall { base, .. } => Some(*base),
            Op::Call { .. } | Op::CallValue { .. } | Op::Create { .. } => None,
            _ => return,
        };
        let operands = op.operands();
        if let Op::Replace { base: target, value: new_value, .. } = op
            && let Some(root_place) = regs.get(target).and_then(|v| v.place.as_ref())
            && self.root_ty(body, root_place.root)
                .is_some_and(|t| self.carrier(t.behind()))
            && let Some(newv) = regs.get(new_value)
        {
            let sources = self.sources(body, newv);
            if !sources.is_empty() {
                state.bindings.entry(root_place.root).or_default().loans.extend(sources);
            }
        }
        let spans: BTreeSet<_> = operands.iter().filter_map(|r| regs.get(r))
            .flat_map(|v| &v.spans).copied().collect();
        if spans.is_empty() {
            return;
        }
        let into = base.into_iter().chain(operands.iter().copied().filter(|r| {
            matches!(body.ty(*r), Some(Ty::MutRef(_) | Ty::MutPtr(_)))
        }));
        for reg in into {
            let Some(value) = regs.get(&reg) else { continue };
            // A bare span only writes scalars: it stores nothing.
            if !body.ty(reg).is_some_and(|ty| !matches!(ty, Ty::MutSpan(_)) && self.holds_span(ty)) {
                continue;
            }
            let roots = value.place.iter().map(|p| p.root).chain(value.loans.iter().map(|l| l.place.root));
            for root in roots {
                let known = &mut state.bindings.entry(root).or_default().spans;
                if known.is_empty() {
                    known.insert(root);
                }
                known.extend(&spans);
            }
        }
    }

    fn hold(&self, body: &Body<'_>, dest: Reg, value: &mut Value, access: Access) {
        let Some(made) = value.span else { return };
        value.held.extend(value.loans.iter().map(|loan| Held {
            place: loan.place.clone(),
            kind: if loan.change { Hold::Exclusive } else { Hold::Shared },
            made,
        }));
        if let Some(place) = &value.place
            && matches!(access, Access::Read | Access::Project | Access::FinishRead)
            && body.ty(dest).is_some_and(|ty| self.whole(ty.behind()) || matches!(ty, Ty::Fn(_)))
        {
            let kind = match access {
                Access::Project => Hold::Receiver,
                Access::FinishRead => Hold::Reader,
                _ => Hold::Operand,
            };
            value.held.insert(Held { place: place.clone(), kind, made });
        }
    }

    fn access(
        &mut self,
        point: &Point<'_>,
        state: &mut State,
        regs: &mut BTreeMap<Reg, Value>,
        usage: &PlaceUse,
        sink: Option<&mut Sink>,
    ) {
        let PlaceUse { value: reg, access, span, rollback, test } = usage;
        let Some(value) = regs.get(reg).cloned() else { return };
        if *access == Access::EnterStep {
            state.scopes.insert(*reg, ScopedUse { value: value.clone(), frozen: false, step: true, search: false });
        }
        let Some(place) = &value.place else { return };
        if point.body.graph().is_minted(place.root) {
            return;
        }
        let ty = point.body.source_ty(*reg);
        let root_type = point.body.graph().binding_types.get(&place.root);
        let projected = !place.path.is_empty() || value.deref;
        let whole = ty.is_some_and(|ty| self.whole(ty));
        let gives = match access {
            Access::Give | Access::ReturnCell | Access::Capture | Access::Letter => whole,
            Access::Take => test.as_ref().is_none_or(|ty| self.whole(ty)),
            Access::Walk => matches!(ty, Some(Ty::List(item)) if self.whole(item)),
            Access::Search => test.as_ref().is_some_and(|ty| self.whole(ty)),
            Access::Chain | Access::When => match ty {
                Some(Ty::Optional(t, _)) => self.whole(t),
                Some(Ty::Ref(_) | Ty::MutRef(_)) => test.as_ref().is_some_and(|t| self.whole(t)),
                _ => *access == Access::When && whole,
            },
            _ => false,
        };
        let owned = place.owned();
        let touch = if mutable_handle(ty)
            && matches!(access, Access::Give | Access::Letter | Access::Capture)
        {
            Touch::Write
        } else {
            match access {
                Access::Write | Access::MutBorrow | Access::FinishWrite => Touch::Write,
                Access::Update => Touch::Update,
                Access::Push => Touch::Push,
                Access::Pop => Touch::Pop,
                _ if gives => Touch::Give,
                _ => Touch::Read,
            }
        };
        if matches!(access, Access::Walk | Access::Search) && !gives {
            let frozen = matches!(ty, Some(Ty::Ref(t) | Ty::MutRef(t)) if matches!(t.as_ref(), Ty::Map(..))
                || matches!(t.as_ref(), Ty::List(item) if self.whole(item)));
            state.scopes.insert(*reg, ScopedUse {
                value: value.clone(),
                frozen,
                step: false,
                search: *access == Access::Search,
            });
        }
        let refusal = if !gives {
            None
        } else if value.deref
            || value.loans.iter().any(|l| point.body.graph().binding_types.get(&l.place.root)
                .is_some_and(|t| matches!(t, Ty::Ptr(_) | Ty::MutPtr(_))))
        {
            Some(OUT_OF_POINTER.to_string())
        } else if self.name_of(place.root) == "state" {
            Some(if projected { "a part of `state` stays with its owner" } else { "`state` stays with its owner" }.to_string())
        } else if let Some(loan) = value.loans.iter().find(|l| self.name_of(l.place.root) == "state") {
            Some(if loan.place.path.is_empty() { "`state` stays with its owner" } else { "a part of `state` stays with its owner" }.to_string())
        } else if point.body.mir.meta.looking.contains(&place.root) {
            Some(format!("`{}` only looks at the value the step asks about: the value stays with the answer", self.name_of(place.root)))
        } else if matches!(root_type, Some(Ty::Ref(_) | Ty::MutRef(_))) {
            Some(format!("what is behind `{}` stays with its owner", self.name_of(place.root)))
        } else {
            None
        };
        let capture = gives && self.captured(place.root);
        if let Some(sink) = sink {
            let at = match access {
                Access::Write | Access::Update | Access::Push | Access::Pop if !value.deref => value.root_span.unwrap_or(*span),
                _ if projected && gives => value.root_span.unwrap_or(*span),
                _ => *span,
            };
            let finishing = matches!(access, Access::FinishRead | Access::FinishWrite);
            if *access == Access::Rollback {
                // Compiler rollback reads still check moved places below,
                // but do not conflict with live source-level loans.
            } else if finishing {
                self.temporary_conflict(point, state, regs, place, at, touch, Some(*reg), true, sink);
            } else if gives || *access != Access::Chain || point.edge.is_none() {
                self.conflicts(point, state, regs, place, at, touch, Some(*reg), sink);
            } // Otherwise the step checked this read on entry, before its own name borrowed the place.
            let use_at = if matches!(access, Access::Borrow | Access::MutBorrow) {
                value.span.unwrap_or(*span)
            } else if finishing {
                value.root_span.unwrap_or(*span)
            } else {
                *span
            };
            let moved = state.moved.iter().find(|m| m.place.overlaps(&owned));
            if let Some(moved) = moved {
                self.moved_use(place.root, use_at, moved, *rollback, sink);
            }
            let text = self.place_text(point.body, place, value.deref, Some(*reg));
            if let Some(reason) = refusal.as_ref() {
                self.refuse_part(*span, reason.clone(), text.as_deref(), *access == Access::ReturnCell, sink);
            } else if capture {
                self.refuse_capture(*span, text.as_deref(), *access == Access::Capture, sink);
            }
        }
        if gives && refusal.is_none() && !capture {
            if !ty.is_some_and(|t| self.lends(t)) {
                for loan in &value.loans {
                    state.moved.insert(Moved {
                        span: *span,
                        place: loan.place.owned(),
                        text: self.place_text(point.body, &loan.place, false, None),
                        access: *access,
                    });
                }
            }
            state.moved.insert(Moved {
                span: *span,
                place: owned,
                text: self.place_text(point.body, place, false, Some(*reg)),
                access: *access,
            });
            if let Some(value) = regs.get_mut(reg) {
                value.taken = true;
                value.held.retain(|held| !matches!(held.kind, Hold::Receiver | Hold::Reader));
            }
        }
    }

    fn reg_text(&self, body: &Body<'_>, reg: Reg) -> Option<String> {
        let (op, _) = body.defs.get(&reg)?;
        match op {
            Op::Load { binding, name } if !body.graph().is_minted(*binding) => {
                Some(name.clone())
            }
            Op::Const(n) if n.starts_with('"') => Some(format_key(n)),
            Op::Const(n) if n.replace('_', "").parse::<i128>().is_ok() => Some(n.clone()),
            Op::Field { base, name } => {
                let mut base = self.reg_text(body, *base)?;
                base.push_str("::");
                base.push_str(name);
                Some(base)
            }
            Op::Index { base, at } => {
                let mut base = self.reg_text(body, *base)?;
                let at = self.reg_text(body, *at)?;
                base.push('[');
                base.push_str(&at);
                base.push(']');
                Some(base)
            }
            Op::Inside(base) | Op::Widen { value: base } => self.reg_text(body, *base),
            _ => None,
        }
    }

    fn collect_index_texts(&self, body: &Body<'_>, mut reg: Reg, out: &mut Vec<Option<String>>) {
        while let Some((op, _)) = body.defs.get(&reg) {
            match op {
                Op::Index { base, at } => {
                    out.push(self.reg_text(body, *at));
                    reg = *base;
                }
                Op::Field { base, .. }
                | Op::Inside(base)
                | Op::Widen { value: base } => reg = *base,
                _ => break,
            }
        }
        out.reverse();
    }

    fn place_text(
        &self,
        body: &Body<'_>,
        place: &Place,
        deref: bool,
        reg: Option<Reg>,
    ) -> Option<String> {
        let mut indices = Vec::new();
        if let Some(reg) = reg {
            self.collect_index_texts(body, reg, &mut indices);
        }
        let mut index_iter = indices.into_iter();
        let mut text = self.name_of(place.root);
        if deref {
            text = format!("(*{text})");
        }
        for step in &place.path {
            match step {
                Step::Field(f) => {
                    text.push_str("::");
                    text.push_str(f);
                }
                Step::Number(n) => {
                    let _ = index_iter.next();
                    text.push('[');
                    text.push_str(&n.to_string());
                    text.push(']');
                }
                Step::Key(k) => {
                    let _ = index_iter.next();
                    text.push('[');
                    text.push_str(&format_key(k));
                    text.push(']');
                }
                Step::Index => {
                    let shown = index_iter.next().flatten()?;
                    text.push('[');
                    text.push_str(&shown);
                    text.push(']');
                }
                Step::Tail => return None,
            }
        }
        Some(text)
    }

    fn check_cell_scope(&self, body: &Body<'_>, target: BindingId, reg: Reg, value: &Value, sink: &mut Sink) {
        let (Some(Ty::Cell(cell)), Some(place), Some(at)) = (body.ty(reg), &value.place, value.span) else { return };
        if !value.taken || !place.path.is_empty() || body.graph().is_minted(target) {
            return;
        }
        let (Some(a), Some(b)) = (self.resolution.binding(target), self.resolution.binding(place.root)) else { return };
        if a.scope != b.scope {
            sink.push(Diagnostic::error(codes::E5018, format!("cell owner `Cell<{cell}>` stays in its block"), at)
                .with_note("move a cell owner only within the same block, or pass `&c` as `Addr<...>`"));
        }
    }
}

struct Point<'a> {
    body: &'a Body<'a>,
    block: BlockId,
    at: usize,
    edge: Option<BlockId>,
}

impl Point<'_> {
    fn live(&self) -> &Live {
        let (block, at) = self.location();
        &self.body.live[block.0 as usize][at]
    }

    fn location(&self) -> (BlockId, usize) {
        self.edge.map_or((self.block, self.at), |to| (to, 0))
    }
}

fn carries_loan(ty: &Ty) -> bool {
    match ty {
        Ty::Optional(inner, _) => carries_loan(inner),
        Ty::Ref(_) | Ty::MutRef(_) | Ty::Ptr(_) | Ty::MutPtr(_)
        | Ty::Text => true,
        _ => false,
    }
}

fn passes_through(op: &Op) -> bool {
    matches!(
        op,
        Op::Load { .. }
            | Op::Field { .. }
            | Op::Index { .. }
            | Op::Inside(_)
            | Op::FaultPart { .. }
            | Op::Widen { .. }
            | Op::Fault { .. }
            | Op::WrapMaybe { .. }
            | Op::Next { .. }
    )
}

/// Types whose value can change a place it names when handed to another body.
fn mutable_handle(ty: Option<&Ty>) -> bool {
    matches!(ty, Some(Ty::MutRef(_) | Ty::MutPtr(_) | Ty::MutSpan(_)))
}

fn span_key(s: Span) -> (u32, u32, u32) {
    (s.file, s.start, s.end)
}
impl GiveCheck<'_> {
    fn check_op(
        &mut self,
        point: &Point<'_>,
        state: &State,
        regs: &BTreeMap<Reg, Value>,
        op: &Op,
        dest: Reg,
        span: Span,
        sink: &mut Sink,
    ) {
        if point.body.ty(dest).is_some_and(|t| self.carrier(t))
            && !passes_through(op)
        {
            let inputs = self.inputs(point.body, op, dest);
            if inputs.len() > 1 && matches!(op, Op::Call { .. } | Op::MethodCall { .. }) {
                self.several_sources.insert(span);
            }
            for input in inputs {
                let Some(ty) = point.body.ty(input) else { continue };
                if !matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) {
                    continue;
                }
                if matches!(point.body.defs.get(&input), Some((Op::Const(_), _))) {
                    continue;
                }
                let empty = regs.get(&input)
                    .is_none_or(|v| self.sources(point.body, v).is_empty());
                if empty {
                    sink.push(
                        Diagnostic::error(
                            codes::E5030,
                            "the source of this view is not known, and a fault may carry it out",
                            span,
                        )
                        .with_help(
                            "take the value as a `Ref` parameter, or pass a copy",
                        ),
                    );
                    break;
                }
            }
        }
        match op {
            Op::Replace { base, path, .. } | Op::WriteThrough { ptr: base, path, .. } => {
                let Some(v) = regs.get(base) else { return };
                let Some(place) = &v.place else { return };
                let suffix: Vec<_> = path.iter().map(|part| point.body.part(part)).collect();
                let target = place.projected(&suffix, point.body.projection_limit);
                self.conflicts(point, state, regs, &target, span, Touch::Write, Some(*base), sink);
                self.check_walk(point, state, &target, span, Touch::Replace, sink);
                if matches!(op, Op::Replace { .. }) {
                    let owned = target.owned();
                    let blocked = state.moved.iter().find(|m| m.place.overlaps(&owned)
                        && (owned.path.len() < target.path.len() || m.place.path.len() < owned.path.len()));
                    if let Some(moved) = blocked {
                        self.moved_use(place.root, span, moved, None, sink);
                    }
                }
            }
            Op::MethodCall { base, name, args } => {
                if matches!(name.as_str(), "cut~" | "back~")
                    && let Some(receiver) = regs.get(base)
                {
                    if let Some(place) = receiver.place.as_ref() {
                        self.undone(point, state, regs, place, span, sink);
                    } else {
                        for loan in &receiver.loans {
                            self.undone(point, state, regs, &loan.place, span, sink);
                        }
                    }
                }
                let own = match point.body.ty(*base).map(Ty::behind) {
                    Some(Ty::Data(owner, _)) => self.types.get(owner)
                        .is_some_and(|t| t.methods.contains_key(name.trim_end_matches('~'))),
                    _ => false,
                };
                let passed: Vec<_> = own.then_some(*base).into_iter().chain(args.iter().copied()).collect();
                if !self.check_twice(point, regs, &passed, sink) {
                    self.check_mutable_args(point, state, regs, args, None, span, sink);
                }
                let Some(receiver) = regs.get(base) else { return };
                if name == "or"
                    && receiver.viewed && !receiver.taken
                    && matches!(point.body.ty(*base).map(Ty::behind), Some(Ty::Optional(..)))
                    && args.iter().any(|a| regs.get(a).is_some_and(|v| !v.viewed)
                        && !matches!(point.body.defs.get(a), Some((Op::EmptyMaybe { .. }, _))))
                {
                    let ty = point.body.ty(dest).map_or_else(|| "T".to_string(), Ty::name);
                    if let Some(lacks) = self.no_copy(span, &ty) && self.said.insert(span_key(span)) {
                        sink.push(Diagnostic::error(codes::E5016, format!("the answer of `.or` would be a copy: {lacks}"), span)
                            .with_note("the value stays with its owner, and the default is new: the answer would be one or the other")
                            .with_help(format!("name the default, `spare as {ty} = ...;`, and ask `.or(spare)`: the answer then looks at one of the two")));
                    }
                }
            }
            Op::Call { args, .. } | Op::CallValue { args, .. } | Op::Create { args, .. }
            | Op::Message { args, .. } => {
                if !self.check_twice(point, regs, args, sink) {
                    self.check_mutable_args(point, state, regs, args, Some(op), span, sink);
                }
            }
            _ => {}
        }
    }

    fn check_mutable_args(
        &mut self,
        point: &Point<'_>,
        state: &State,
        regs: &BTreeMap<Reg, Value>,
        args: &[Reg],
        call: Option<&Op>,
        span: Span,
        sink: &mut Sink,
    ) {
        for (index, arg) in args.iter().enumerate() {
            if matches!(call, Some(Op::Call { callee, .. }) if fortis_graph::builtin_reads(callee, index)) {
                continue;
            }
            let ty = point.body.ty(*arg);
            if !mutable_handle(ty) {
                continue;
            }
            let Some(v) = regs.get(arg) else { continue };
            let at = v.span.unwrap_or(span);
            let places: BTreeSet<Place> = if matches!(ty, Some(Ty::MutSpan(_))) {
                self.changes(ty, v)
            } else if let Some(place) = &v.place {
                BTreeSet::from([place.clone()])
            } else {
                v.loans.iter().map(|l| l.place.clone()).collect()
            };
            for place in places {
                self.conflicts(point, state, regs, &place, at, Touch::Write, Some(*arg), sink);
            }
        }
    }

    fn check_twice(
        &mut self,
        point: &Point<'_>,
        regs: &BTreeMap<Reg, Value>,
        args: &[Reg],
        sink: &mut Sink,
    ) -> bool {
        let mut seen = Vec::<Place>::new();
        let mut found = false;
        for arg in args {
            let Some(v) = regs.get(arg) else { continue };
            let Some(at) = v.span else { continue };
            let places = self.changes(point.body.ty(*arg), v);
            let clash = places.iter().find(|p| seen.iter().any(|q| p.loan_conflicts(q)));
            if let Some(clash) = clash {
                found = true;
                if self.lent_said.insert(at) {
                    let name = self.name_of(v.place.as_ref().unwrap_or(clash).root);
                    sink.push(Diagnostic::error(
                        codes::E5020, format!("`{name}` is passed twice: two names would change one place"), at,
                    ).with_note("one place has one name that changes it"));
                }
            }
            seen.extend(places);
        }
        found
    }

    fn conflicts(
        &mut self,
        point: &Point<'_>,
        state: &State,
        regs: &BTreeMap<Reg, Value>,
        place: &Place,
        at: Span,
        touch: Touch,
        own: Option<Reg>,
        sink: &mut Sink,
    ) {
        self.check_walk(point, state, place, at, touch, sink);
        if self.lent_said.contains(&at) {
            return;
        }
        let live = point.live();
        if self.temporary_conflict(point, state, regs, place, at, touch, own, false, sink) {
            return;
        }
        for id in &live.bindings {
            if point.body.graph().is_minted(*id) {
                continue;
            }
            let Some(value) = state.bindings.get(id) else { continue };
            let Some(loan) = value.loans.iter().find(|l| {
                l.place.loan_conflicts(place) && (l.change || touch != Touch::Read)
            }) else { continue };
            let (block, need_at) = point.location();
            let Some(last) = point.body.use_of(block, need_at, *id) else { continue };
            self.report_loan(loan, *id, at, last, sink);
            return;
        }
        // An assignment can evaluate its pointer before evaluating the
        // value to store. The pointer's origin stays live until the store,
        // even if its named binding has already had its last load.
        for reg in &live.regs {
            if Some(*reg) == own {
                continue;
            }
            let Some(ty) = point.body.ty(*reg) else { continue };
            if !self.lends(ty) {
                continue;
            }
            let Some(value) = regs.get(reg) else { continue };
            let Some(loan) = value.loans.iter().find(|l| {
                l.place.loan_conflicts(place) && (l.change || touch != Touch::Read)
            }) else { continue };
            if self.carrier(ty.behind()) {
                self.rollback_view(loan, at, sink);
                return;
            }
            if let (Some(by), Some(last)) = (value.via, value.root_span) {
                self.report_loan(loan, by, at, last, sink);
                return;
            }
        }
        for id in &live.bindings {
            if !point.body.graph().is_minted(*id) {
                continue;
            }
            let Some(ty) = point.body.graph().binding_types.get(id) else { continue };
            if !self.lends(ty) {
                continue;
            }
            let Some(value) = state.bindings.get(id) else { continue };
            let Some(loan) = value.loans.iter().find(|l| {
                l.place.loan_conflicts(place) && (l.change || touch != Touch::Read)
            }) else { continue };
            if self.carrier(ty.behind()) {
                self.rollback_view(loan, at, sink);
                return;
            }
            if let (Some(by), Some(last)) = (value.via, value.root_span) {
                self.report_loan(loan, by, at, last, sink);
                return;
            }
        }
    }

    fn rollback_view(&mut self, loan: &Loan, primary: Span, sink: &mut Sink) {
        if !self.view_said.insert(loan.made) {
            return;
        }
        sink.push(
            Diagnostic::error(
                codes::E5030,
                "the fault carries a view of a value that rollback destroys",
                primary,
            )
            .with_place(loan.made, "the view starts here")
            .with_help("declare the field as an owned type and pass a copy"),
        );
    }

    fn undone(
        &mut self,
        point: &Point<'_>,
        state: &State,
        regs: &BTreeMap<Reg, Value>,
        place: &Place,
        span: Span,
        sink: &mut Sink,
    ) {
        let live = point.live();
        // The collection itself outlives the rollback, its elements may not. A
        // fault leaves the block and must not look at it either.
        let lost = |loan: &Loan, ty: &Ty| {
            loan.place.loan_conflicts(place)
                && (self.carrier(ty.behind())
                    || loan.place.path.len() > place.path.len()
                    || loan.place.path.ends_with(&[Step::Tail]))
        };
        let mut found: Option<(Loan, Ty, Span)> = None;
        for id in &live.bindings {
            let Some(ty) = point.body.graph().binding_types.get(id) else { continue };
            if !self.lends(ty) {
                continue;
            }
            let Some(value) = state.bindings.get(id) else { continue };
            if let Some(loan) = value.loans.iter().find(|l| lost(l, ty)) {
                found = Some((loan.clone(), ty.clone(), value.span.unwrap_or(span)));
                break;
            }
        }
        if found.is_none() {
            for reg in &live.regs {
                let Some(ty) = point.body.ty(*reg) else { continue };
                if !self.lends(ty) {
                    continue;
                }
                let Some(value) = regs.get(reg) else { continue };
                if let Some(loan) = value.loans.iter().find(|l| lost(l, ty)) {
                    found = Some((loan.clone(), ty.clone(), value.span.unwrap_or(span)));
                    break;
                }
            }
        }
        let Some((loan, ty, primary)) = found else { return };
        if !self.view_said.insert(loan.made) {
            return;
        }
        let local = point.body.mir.meta.arming.iter().any(|arm| arm.span == span);
        let label = if local {
            "undone when the block leaves with a fault"
        } else {
            "undone when the function leaves with a fault"
        };
        sink.push(
            Diagnostic::error(
                codes::E5030,
                "the fault carries a view of a value that rollback destroys",
                primary,
            )
            .with_label(format!("`{}` carries it out", ty.name()))
            .with_place(span, label)
            .with_place(loan.made, "the view starts here")
            .with_help("declare the field as an owned type and pass a copy"),
        );
    }

    fn check_scope_outlives(
        &mut self,
        binding: BindingId,
        span: Span,
        ty: Option<&Ty>,
        saved: &Value,
        sink: &mut Sink,
    ) {
        let carrier = ty.is_some_and(|t| self.carrier(t.behind()));
        let ref_pattern = ty.is_some_and(|t| matches!(t, Ty::Ref(_) | Ty::MutRef(_)))
            && self.resolution.binding(binding).is_some_and(|b| {
                b.kind == BindingKind::PatternBinding
            });
        if !carrier && !ref_pattern {
            return;
        }
        let outlives = |root: BindingId| match (
            self.resolution.binding(root),
            self.resolution.binding(binding),
        ) {
            (Some(from), Some(to)) => self.resolution.scope_contains(from.scope, to.scope),
            _ => true,
        };
        let Some(loan) = saved.loans.iter().find(|l| !outlives(l.place.root)) else {
            return;
        };
        if !self.view_said.insert(loan.made) {
            return;
        }
        let to = self.name_of(binding);
        let root = self.name_of(loan.place.root);
        sink.push(
            Diagnostic::error(
                codes::E5030,
                format!(
                    "the fault in `{to}` looks into `{root}`, which ends with its block"
                ),
                span,
            )
            .with_place(loan.made, "the view starts here")
            .with_help(format!(
                "declare `{root}` next to `{to}`, or keep a copy in the fault"
            )),
        );
    }

    fn check_return_view(
        &mut self,
        body: &Body<'_>,
        block: BlockId,
        reg: Reg,
        regs: &BTreeMap<Reg, Value>,
        sink: &mut Sink,
    ) {
        let Some(ty) = body.ty(reg) else { return };
        if !self.carrier(ty.behind()) {
            return;
        }
        let Some(value) = regs.get(&reg) else { return };
        let Some(loan) = value.loans.iter().find(|loan| {
            !matches!(
                self.root_ty(body, loan.place.root).as_ref(),
                Some(Ty::Ref(_) | Ty::MutRef(_))
            )
        }) else {
            return;
        };
        if !self.view_said.insert(loan.made) {
            return;
        }
        let root = self.name_of(loan.place.root);
        let at = body.mir.meta.exits.get(&block).copied().unwrap_or(loan.made);
        sink.push(
            Diagnostic::error(
                codes::E5030,
                format!(
                    "the fault carries a view of `{root}`, which ends with this function"
                ),
                at,
            )
            .with_label(format!("`{}` carries it out", ty.name()))
            .with_place(loan.made, "the view starts here")
            .with_help("declare the field as an owned type and pass a copy"),
        );
    }

    fn temporary_conflict(
        &mut self,
        point: &Point<'_>,
        state: &State,
        regs: &BTreeMap<Reg, Value>,
        place: &Place,
        at: Span,
        touch: Touch,
        own: Option<Reg>,
        finishing: bool,
        sink: &mut Sink,
    ) -> bool {
        if self.lent_said.contains(&at) {
            return true;
        }
        let live = point.live();
        let held = live.regs.iter().filter(|r| Some(**r) != own).filter_map(|r| regs.get(r))
            .chain(live.bindings.iter().filter_map(|id| state.bindings.get(id)))
            .flat_map(|v| &v.held)
            .find(|hold| {
                !(finishing && !matches!(hold.kind, Hold::Exclusive | Hold::Shared))
                    && hold.made != at && hold.place.loan_conflicts(place) && match (hold.kind, touch) {
                    (Hold::Exclusive, _) => true,
                    (Hold::Receiver | Hold::Reader, Touch::Give) => false,
                    // A call that changes its receiver finds it after the arguments.
                    (Hold::Receiver, Touch::Update | Touch::Push | Touch::Pop) => place.path.len() < hold.place.path.len(),
                    (Hold::Operand | Hold::Reader, Touch::Update | Touch::Push | Touch::Pop) => {
                        place.path.len() < hold.place.path.len() || hold.place.shares(place)
                    }
                    (_, Touch::Read) => false,
                    _ => true,
                }
            });
        if let Some(hold) = held {
            self.lent_said.insert(at);
            let root = self.name_of(place.root);
            let said = if hold.kind == Hold::Exclusive {
                format!("`{root}` is already borrowed mutably in this call: nothing else touches it at the same time")
            } else {
                format!("`{root}` is already borrowed for reading in this call: it cannot change at the same time")
            };
            sink.push(Diagnostic::error(codes::E5020, said, at)
                .with_place(hold.made, "borrowed here")
                .with_note("one place cannot have an exclusive borrow alongside another access"));
            return true;
        }
        false
    }

    fn report_loan(&mut self, loan: &Loan, id: BindingId, at: Span, last: Span, sink: &mut Sink) {
        self.lent_said.insert(at);
        let by = self.name_of(id);
        let mut root = self.name_of(loan.place.root);
        for part in &loan.place.path {
            match part {
                Step::Field(name) => {
                    root.push_str("::");
                    root.push_str(name);
                }
                Step::Number(index) => {
                    root.push('[');
                    root.push_str(&index.to_string());
                    root.push(']');
                }
                Step::Key(_) | Step::Index | Step::Tail => root.push_str("[?]"),
            }
        }
        let said = if loan.change {
            format!("`{root}` is lent to `{by}`, which changes it: nothing else touches it while `{by}` lives")
        } else {
            format!("`{root}` is lent to `{by}` for reading: it does not change while `{by}` lives")
        };
        let mut said = Diagnostic::error(codes::E5020, said, at)
            .with_place(loan.made, "lent here")
            .with_place(last, format!("`{by}` is still used here"))
            .with_note("a reference lives until its last use");
        if self.several_sources.contains(&loan.made) {
            said = said.with_note(
                "the fault of a call may look into every argument its types allow: \
                 the declaration decides, not the body",
            );
        }
        sink.push(said);
    }

    /// Type of a place, stepping from its root binding along its path.
    fn place_ty(&self, body: &Body<'_>, place: &Place) -> Option<Ty> {
        let mut ty = self.root_ty(body, place.root)?;
        for step in &place.path {
            while let Ty::Ref(inner) | Ty::MutRef(inner) | Ty::Ptr(inner) | Ty::MutPtr(inner) = ty {
                ty = *inner;
            }
            ty = match step {
                Step::Field(name) => {
                    let Ty::Data(owner, args) = &ty else { return None };
                    let info = self.types.get(owner)?;
                    let bound = crate::bind_of(&info.generics, args);
                    let (_, field, _) = info.fields.iter().find(|(n, _, _)| n == name)?;
                    Checker::substitute(field, &bound)
                }
                Step::Number(_) | Step::Key(_) | Step::Index => match &ty {
                    Ty::List(item) => (**item).clone(),
                    Ty::Map(_, value, _) => (**value).clone(),
                    _ => return None,
                },
                Step::Tail => return None,
            };
        }
        while let Ty::Ref(inner) | Ty::MutRef(inner) | Ty::Ptr(inner) | Ty::MutPtr(inner) = ty {
            ty = *inner;
        }
        Some(ty)
    }

    fn check_walk(&mut self, point: &Point<'_>, state: &State, place: &Place, at: Span, touch: Touch, sink: &mut Sink) {
        if self.lent_said.contains(&at) {
            return;
        }
        let Some(walks) = point.body.mir.meta.scopes.get(&(point.block.0, point.at)) else { return };
        for reg in walks.iter().rev() {
            let Some(walk) = state.scopes.get(reg) else { continue };
            if walk.step {
                // A fault's last read ends its loans; only its drop remains, and
                // dropping a payload never reads through a `Ref`.
                if point.body.ty(*reg).is_some_and(|t| self.carrier(t.behind())) {
                    continue;
                }
                if let (Some(by), Some(source)) = (walk.value.via, walk.value.root_span)
                    && let Some(loan) = walk.value.loans.iter().find(|l| l.place.loan_conflicts(place) && (l.change || touch != Touch::Read))
                {
                    self.report_loan(loan, by, at, source, sink);
                    return;
                }
                continue;
            }
            if touch == Touch::Read {
                continue;
            }
            let Some(source) = walk.value.span else { continue };
            let helds: Vec<&Place> = walk.value.place.iter()
                .chain(walk.value.loans.iter().map(|l| &l.place))
                .collect();
            if helds.is_empty() {
                continue;
            }
            let root = self.name_of(place.root);
            let aliases: Vec<Place> = state.bindings.get(&place.root).into_iter()
                .flat_map(|v| v.loans.iter())
                .map(|loan| loan.place.projected(&place.path, point.body.projection_limit))
                .collect();
            let candidates: Vec<Place> = std::iter::once(place.clone()).chain(aliases).collect();
            let frozen = walk.frozen && candidates.iter().any(|p| {
                walk.value.place.as_ref().is_some_and(|held| p.loan_conflicts(held))
                    || walk.value.loans.iter().any(|l| l.place.loan_conflicts(p))
            });
            let replaces = candidates.iter()
                .any(|p| helds.iter().any(|held| p.replaces(held)));
            let strictly_above = candidates.iter().any(|p| {
                helds.iter().any(|held| {
                    p.replaces(held) && p.path.len() < held.path.len()
                })
            });
            let same = helds.iter().any(|held| held.root == place.root);
            let map_owner = candidates.iter()
                .any(|p| matches!(self.place_ty(point.body, p), Some(Ty::Map(..))));
            let triggered = if walk.search {
                frozen
                    || (same && matches!(touch, Touch::Give | Touch::Push | Touch::Pop))
                    || (touch == Touch::Replace && helds.iter().any(|held| place.replaces(held)))
                    || strictly_above
            } else {
                frozen
                    || (matches!(touch, Touch::Write | Touch::Replace | Touch::Give | Touch::Push | Touch::Pop)
                        && replaces)
                    || (touch == Touch::Update && strictly_above && map_owner)
            };
            if !triggered {
                continue;
            }
            let (said, note) = if frozen {
                (format!("`{root}` is walked: it is not changed until the walk ends"),
                    "a walk holds its place to the end of the loop")
            } else if matches!(touch, Touch::Push | Touch::Pop) {
                (format!("`{root}` is walked: its length does not change until the walk ends"),
                    "a walk visits every element it started with")
            } else if touch == Touch::Update {
                (format!("`{root}` is walked: its map does not change until the walk ends"),
                    "a walk holds its place to the end of the loop")
            } else if touch == Touch::Replace && !walk.search {
                match self.place_text(point.body, place, false, None) {
                    Some(name) => (
                        format!("`{name}` is walked: it is not replaced until the walk ends"),
                        "a walk holds its place to the end of the loop; an element may be written, the whole place may not",
                    ),
                    None => (
                        format!("a part of `{root}` is walked: it is not replaced until the walk ends"),
                        "a walk holds its place to the end of the loop; an element may be written, the whole place may not",
                    ),
                }
            } else {
                (format!("`{root}` is walked: it is not given away or replaced until the walk ends"),
                    "a walk holds its place to the end of the loop")
            };
            self.lent_said.insert(at);
            sink.push(Diagnostic::error(codes::E5020, said, at).with_place(source, "walked here").with_note(note));
            return;
        }
    }
}

impl GiveCheck<'_> {
    fn moved_use(
        &mut self,
        id: BindingId,
        at: Span,
        m: &Moved,
        rollback: Option<Span>,
        sink: &mut Sink,
    ) {
        let (gone, part) = (m.span, m.text.clone());
        if let Some(undo) = rollback {
            self.gone_before_undo(id, gone, undo, sink);
            return;
        }
        if !self.said.insert((gone.file, gone.start, gone.end)) {
            return;
        }
        let fallback = self.name_of(id);
        let exact = part.as_deref().filter(|t| !t.is_empty());
        let what = exact.unwrap_or(&fallback);
        let ty = [gone, at]
            .into_iter()
            .find_map(|s| self.span_typed.get(&(s.file, s.start, s.end)))
            .map_or_else(|| "T".to_string(), Ty::name);
        let is_ptr = [gone, at]
            .into_iter()
            .find_map(|s| self.span_typed.get(&(s.file, s.start, s.end)))
            .is_some_and(|t| matches!(t, Ty::Ptr(_) | Ty::MutPtr(_)));
        let function = [gone, at]
            .into_iter()
            .find_map(|s| self.span_typed.get(&(s.file, s.start, s.end)))
            .is_some_and(|t| {
                matches!(t, Ty::Fn(sig) if sig.may_capture())
            });
        let cell_owner = [gone, at]
            .into_iter()
            .find_map(|s| self.span_typed.get(&(s.file, s.start, s.end)))
            .and_then(|mut t| {
                let mut optional = false;
                loop {
                    match t.behind() {
                        Ty::Cell(cell) => {
                            return Some((cell.clone(), optional));
                        }
                        Ty::Optional(inner, _) => {
                            optional = true;
                            t = inner;
                        }
                        _ => return None,
                    }
                }
            });
        let note = if is_ptr {
            format!(
                "a pointer is moved on use; reborrow with `&*{what}` \
                 or `&mut *{what}`"
            )
        } else if let Some((cell, false)) = cell_owner {
            format!(
                "`Cell<{cell}>` has one owner and no copy: take a \
                 copyable address with `&{what}` (`Addr<{cell}>`)"
            )
        } else if let Some((cell, true)) = cell_owner {
            format!(
                "`~Cell<{cell}>` holds a cell owner and has no copy: \
                 unwrap it first, then take a copyable address \
                 (`Addr<{cell}>`)"
            )
        } else if m.access == Access::Walk {
            format!(
                "the walk gives the elements away, and the list \
                 with them; walk it through a reference: \
                 `items as Ref<{ty}> = {what}.ref();`"
            )
        } else if function {
            format!(
                "a function value is moved on use, not copied; only a \
                 function without captures, declared `{ty} \
                 (no_capture)`, copies"
            )
        } else if let Some(lacks) = self.lacks_copy(gone, &ty) {
            if self.holds_cell(gone) {
                format!(
                    "{lacks}: unwrap the cell owner and take a \
                     copyable address (`Addr<...>`)"
                )
            } else if m.access == Access::Letter {
                format!(
                    "{lacks}, and a reference does not cross into a \
                     cell: build a new value for each letter"
                )
            } else {
                format!(
                    "{lacks}: look at it through a reference, \
                     `view as Ref<{ty}> = {what}.ref();`"
                )
            }
        } else {
            match exact {
                Some(what) => format!(
                    "a copy must be asked for by name: `{what}.copy()`"
                ),
                None => "a copy must be asked for by name: write \
                         `.copy()` after the underlined place"
                    .to_string(),
            }
        };
        sink.push(
            Diagnostic::error(
                codes::E5001,
                "value was moved; name still needed".to_string(),
                gone,
            )
            .with_place(at, "and it is still needed here")
            .with_note(note),
        );
    }

    /// Reports whether `id` is captured by a closure and owned by its environment.
    fn captured(&self, id: BindingId) -> bool {
        self.resolution
            .binding(id)
            .is_some_and(|b| b.kind == fortis_tree::BindingKind::Capture)
    }

    /// Rejects moving a captured binding whose environment retains ownership.
    fn refuse_capture(&mut self, at: Span, what: Option<&str>, in_capture_list: bool, sink: &mut Sink) {
        if !self.said.insert((at.file, at.start, at.end)) {
            return;
        }
        let function = self
            .span_typed
            .get(&(at.file, at.start, at.end))
            .is_some_and(|t| {
                matches!(t, Ty::Fn(sig) if sig.may_capture())
            });
        let help = if function {
            "a closure with captures has no `.copy()`: copy the values \
             it holds, or keep a function without captures"
                .to_string()
        } else if in_capture_list {
            match what {
                Some(what) => format!(
                    "copy it where it is owned and capture the copy: \
                     `capture({what}.copy())`"
                ),
                None => "copy it where it is owned and capture the copy"
                    .to_string(),
            }
        } else {
            match what {
                Some(what) => format!(
                    "use `{what}.copy()` inside the body if you need an \
                     owned value"
                ),
                None => "write `.copy()` after the underlined place inside \
                         the body if you need an owned value"
                    .to_string(),
            }
        };
        let msg = match what {
            Some(what) => format!(
                "`{what}` is borrowed from the closure's environment"
            ),
            None => "this value is borrowed from the closure's environment"
                .to_string(),
        };
        sink.push(
            Diagnostic::error(codes::E5001, msg, at)
            .with_note(
                "the closure owns what it captured; the body only reads \
                 it",
            )
            .with_help(help),
        );
    }

    /// Rejects moving out a part that must stay with its owner, suggesting `.copy()` or a reference for objects.
    fn refuse_part(
        &mut self,
        at: Span,
        said: String,
        name: Option<&str>,
        leaving: bool,
        sink: &mut Sink,
    ) {
        if !self.said.insert((at.file, at.start, at.end)) {
            return;
        }
        let typed = self.span_typed.get(&(at.file, at.start, at.end));
        let behind = matches!(typed, Some(Ty::Ref(_) | Ty::MutRef(_)));
        let ty = typed.map_or_else(
            || "T".to_string(),
            |t| t.behind().name(),
        );
        let help = match self.lacks_copy(at, &ty) {
            Some(lacks) if behind => match name {
                Some(name) => format!(
                    "{lacks}: look inside with a step, \
                     `{name}.then {{ |v| ... }}`"
                ),
                None => format!(
                    "{lacks}: look inside with a step, \
                     `.then {{ |v| ... }}` after the underlined place"
                ),
            },
            Some(lacks) if self.holds_cell(at) => format!(
                "{lacks}: a reference to a cell owner is not allowed; \
                 take a copyable address (`Addr<...>`)"
            ),
            Some(lacks) if said == OUT_OF_POINTER => format!(
                "{lacks}: take a `Ref` instead of the pointer and look at \
                 the value through it"
            ),
            Some(lacks) if leaving => format!(
                "{lacks}, and a reference does not leave the cell: \
                 build a new value from its parts"
            ),
            Some(lacks) => match name {
                Some(name) => format!(
                    "{lacks}: leave it there and look at it through a \
                     reference, `view as Ref<{ty}> = {name}.ref();`"
                ),
                None => format!(
                    "{lacks}: leave it there and look at it through a \
                     reference (`.ref()`)"
                ),
            },
            None => match name {
                Some(name) => format!("copy it: `{name}.copy()`"),
                None => "copy it: write `.copy()` after the underlined place"
                    .to_string(),
            },
        };
        sink.push(
            Diagnostic::error(codes::E5015, said, at).with_help(help),
        );
    }

    /// [`Self::no_copy`], except that a value made of parameters declared
    /// `copyable` and flat types is copied in one word.
    fn lacks_copy(&self, at: Span, ty: &str) -> Option<String> {
        let typed = self.span_typed.get(&(at.file, at.start, at.end));
        let flat = typed.is_some_and(|t| {
            let t = capabilities::flattened(self.program, at, t);
            !reaches(&t, self.types, self.payloads, &|x| {
                matches!(x, Ty::Var(_))
            }) && !self.storage_inside(&t)
        });
        if self.holds_var(at) && !self.holds_cell(at) && !self.holds_object(at) && flat {
            return None;
        }
        self.no_copy(at, ty)
    }

    /// Checks whether the value at `at` lacks `.copy()`, returning the diagnostic hint prefix or `None`.
    fn no_copy(&self, at: Span, ty: &str) -> Option<String> {
        if self.holds_cell(at) {
            Some("a cell has one owner and no copy".to_string())
        } else if self.holds_object(at) {
            Some("an object has no copy".to_string())
        } else if self.holds_var(at) {
            Some(
                "a type parameter not declared `copyable` has no copy"
                    .to_string(),
            )
        } else if self.copy_refused(at) {
            Some(format!("one word does not copy `{ty}`"))
        } else {
            None
        }
    }

    /// Reports whether the expression at `at` holds a `Cell<C>` owner (single owner, non-copyable).
    fn holds_cell(&self, at: Span) -> bool {
        let key = (at.file, at.start, at.end);
        self.span_typed.get(&key).is_some_and(|t| {
            reaches(t, self.types, self.payloads, &|x| {
                matches!(x, Ty::Cell(_))
            })
        })
    }

    /// Reports whether `.copy()` is rejected at `at` due to owned storage or a self-holding type.
    fn copy_refused(&self, at: Span) -> bool {
        let key = (at.file, at.start, at.end);
        self.span_typed.get(&key).is_some_and(|t| self.storage_inside(t))
    }

    fn storage_inside(&self, t: &Ty) -> bool {
        let t = match t.behind() {
            Ty::Optional(inner, faults)
                if faults.is_unnamed_only() && **inner == Ty::Str =>
            {
                &Ty::Str
            }
            t => t,
        };
        let inside: Vec<&Ty> = match t {
            Ty::Str => return false,
            Ty::List(item) => vec![item],
            Ty::Map(k, v, _) => vec![k, v],
            t => vec![t],
        };
        let storage = |x: &Ty| {
            matches!(
                x,
                Ty::Str
                    | Ty::List(_)
                    | Ty::Map(_, _, _)
                    | Ty::Arena
                    | Ty::Span(_)
                    | Ty::MutSpan(_)
            ) || matches!(x, Ty::Fn(sig) if sig.may_capture())
        };
        inside.into_iter().any(|x| {
            reaches(x, self.types, self.payloads, &storage)
                || Checker::ring_in(
                    x,
                    self.types,
                    self.payloads,
                    &mut Walk::default(),
                )
                .is_some()
        })
    }

    /// Reports whether `at` holds a generic type parameter `T` (copied only when declared `copyable`).
    fn holds_var(&self, at: Span) -> bool {
        let key = (at.file, at.start, at.end);
        self.span_typed.get(&key).is_some_and(|t| {
            reaches(t, self.types, self.payloads, &|x| {
                matches!(x, Ty::Var(_))
            })
        })
    }

    /// Reports whether `at` holds an object (non-copyable; diagnostics suggest a reference instead).
    fn holds_object(&self, at: Span) -> bool {
        let key = (at.file, at.start, at.end);
        self.span_typed.get(&key).is_some_and(|t| {
            reaches(t, self.types, self.payloads, &|x| {
                matches!(x, Ty::Data(n, _) if self.types.get(n)
                    .is_some_and(|i| i.kind == TypeKind::Entity))
            })
        })
    }
    fn gone_before_undo(&mut self, id: BindingId, at: Span, undo: Span, sink: &mut Sink) {
        if !self.said.insert((at.file, at.start, at.end)) {
            return;
        }
        let name = self.name_of(id);
        sink.push(
            Diagnostic::error(
                codes::E5022,
                format!("`{name}` is gone before the rollback reads \
                         it"),
                at,
            )
            .with_place(undo, "this rollback reads it on an absence")
            .with_help(
                "read a copy in the rollback, or arm it after the last \
                 change of the name",
            ),
        );
    }

    fn name_of(&self, id: BindingId) -> String {
        self.resolution.binding(id).map(|b| b.name.clone()).unwrap_or_default()
    }
}

#[cfg(test)]
mod tests {
    use crate::tests::{diagnostics, ok};
    use fortis_diagnostics::{codes, Code};

    const POINT: &str = "struct Point { x as mut int; y as int; }
        struct Line { start as Point; end as Point; }
        take(p as Point) { fortis_print(\"{p::x}\"); }";

    fn said(body: &str) -> Vec<Code> {
        diagnostics(&format!("{POINT} main() {{ {body} }}"))
            .iter()
            .map(|d| d.code)
            .collect()
    }

    #[test]
    fn may_view_follows_reachable_types_only() {
        use super::GiveCheck;
        use crate::*;
        use fortis_diagnostics::{Sink, SourceFile};
        use fortis_lexer::Lexer;
        use std::collections::{HashMap, HashSet};

        let src = "struct Bad<T> { text as Ref<T>; }
                   struct Phantom<T> { tag as int; }
                   struct Box<T> { value as T; }
                   struct Grow<T> { next as ~Grow<List<T>>; }";
        let file = SourceFile::new(0, "probe", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        let enums = collect_enums(&program, &mut sink);
        let types = collect_types(&program, &enums, &mut sink);
        let payloads = collect_payloads(&program, &enums, &types, &mut sink);
        assert!(sink.diagnostics().is_empty());
        let resolution = fortis_tree::Resolution::default();
        let check = GiveCheck {
            program: &program,
            resolution: &resolution,
            enums: &enums,
            types: &types,
            payloads: &payloads,
            span_typed: HashMap::new(),
            said: HashSet::new(),
            lent_said: HashSet::new(),
            several_sources: HashSet::new(),
            view_said: HashSet::new(),
        };
        let generics = ["T".to_string()];
        let ty = |text: &str| {
            let written = fortis_tree::parse_canonical(text).unwrap();
            resolve_in(&written, &enums, &types, &generics, &[]).expect(text)
        };
        let result = ty("int ~ Bad<string>");
        assert!(!check.may_view(&ty("Phantom<string>"), &result));
        assert!(check.may_view(&ty("Box<T>"), &result));
        assert!(check.may_view(&ty("Box<string>"), &result));
        assert!(!check.may_view(&ty("Box<int>"), &result));
        assert!(check.may_view(&ty("Grow<int>"), &result));
    }

    #[test]
    fn a_fault_view_of_an_old_fault_owning_field_does_not_leave() {
        use super::check_given;
        use crate::mir::{MirBody, ProgramMir};
        use crate::*;
        use fortis_diagnostics::{Sink, SourceFile};
        use fortis_graph::{Block as MirBlock, End, Graph, Instr, MirMeta, Op, Reg, RegionId};
        use fortis_lexer::Lexer;
        use fortis_tree::{BindingId, NodeTable};
        use std::collections::{BTreeMap, HashMap};

        let src = "struct Old { note as string; }
                   struct ViewErr { text as Ref<string>; note as string; }";
        let file = SourceFile::new(0, "probe", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        let enums = collect_enums(&program, &mut sink);
        let types = collect_types(&program, &enums, &mut sink);
        let payloads = collect_payloads(&program, &enums, &types, &mut sink);
        assert!(sink.diagnostics().is_empty());
        let resolution = fortis_tree::Resolution::default();
        let generics: [String; 0] = [];
        let ty = |text: &str| {
            let written = fortis_tree::parse_canonical(text).unwrap();
            resolve_in(&written, &enums, &types, &generics, &[]).expect(text)
        };
        let old_ty = ty("int ~ Old");
        let view_ty = ty("ViewErr");
        let fault_ty = ty("int ~ ViewErr");
        let string_ty = ty("string");
        let ref_string_ty = ty("Ref<string>");
        let owner = BindingId(1);
        let sp = || fortis_diagnostics::Span::new(0, 0, 0);
        let graph = Graph {
            kind: "function",
            name: "old_fault".into(),
            blocks: vec![MirBlock {
                instrs: vec![
                    Instr::Set {
                        dest: Reg(0),
                        op: Op::Load { binding: owner, name: "old".into() },
                        span: sp(),
                    },
                    Instr::Set {
                        dest: Reg(1),
                        op: Op::FaultPart {
                            value: Reg(0),
                            fault: "Old".into(),
                        },
                        span: sp(),
                    },
                    Instr::Set {
                        dest: Reg(2),
                        op: Op::Field { base: Reg(1), name: "note".into() },
                        span: sp(),
                    },
                    Instr::Set {
                        dest: Reg(3),
                        op: Op::MethodCall {
                            base: Reg(2),
                            name: "ref".into(),
                            args: Vec::new(),
                        },
                        span: sp(),
                    },
                    Instr::Set {
                        dest: Reg(4),
                        op: Op::Const("\"new\"".into()),
                        span: sp(),
                    },
                    Instr::Set {
                        dest: Reg(5),
                        op: Op::Record {
                            name: "ViewErr".into(),
                            fields: vec![
                                ("text".into(), Reg(3)),
                                ("note".into(), Reg(4)),
                            ],
                        },
                        span: sp(),
                    },
                    Instr::Set {
                        dest: Reg(6),
                        op: Op::Fault { value: Reg(5), cause: None, site: 0 },
                        span: sp(),
                    },
                    Instr::Drop { binding: owner, span: sp() },
                ],
                end: End::Return(Some(Reg(6))),
                region: RegionId(0),
            }],
            regions: vec![None],
            stepped: Vec::new(),
            minted_from: 100,
            condition_calls: HashMap::new(),
            params: Vec::new(),
            result: Some(fault_ty),
            reg_types: vec![
                Some(old_ty),
                Some(ty("Old")),
                Some(string_ty),
                Some(ref_string_ty),
                Some(ty("string")),
                Some(view_ty),
                Some(ty("int ~ ViewErr")),
            ],
            binding_types: BTreeMap::from([(owner, ty("int ~ Old"))]),
            site_ids: BTreeMap::new(),
        };
        let mut meta = MirMeta::default();
        meta.exits.insert(fortis_graph::BlockId(0), sp());
        let mir = ProgramMir {
            bodies: BTreeMap::from([(
                "old_fault".to_string(),
                MirBody { graph, meta },
            )]),
            lifted_keys: HashMap::new(),
            defaults: HashMap::new(),
            requires: NodeTable::new(),
            whens: NodeTable::new(),
        };
        let mut sink = Sink::new();
        check_given(
            &program,
            &mir,
            &resolution,
            &enums,
            &types,
            &payloads,
            &mut sink,
        );
        assert!(
            sink.diagnostics().iter().any(|d| d.code == codes::E5030),
            "{:?}",
            sink.diagnostics()
        );
    }

    fn fine(body: &str) {
        ok(&format!("{POINT} main() {{ {body} }}"));
    }

    const P: &str = "p as mut Point = Point { x = 1, y = 2 };";

    #[test]
    fn assignment_gives_the_value_away() {
        assert_eq!(
            said(&format!("{P} q as Point = p; fortis_print(\"{{p::x}}\");")),
            vec![codes::E5001]
        );
    }

    #[test]
    fn one_move_is_refused_once() {
        assert_eq!(
            said(&format!(
                "{P} q as Point = p; fortis_print(\"{{p::x}}\");
                 fortis_print(\"{{p::y}}\");"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn a_receiver_is_needed_in_its_own_call() {
        let found: Vec<Code> = diagnostics(
            "entity Node { next as mut ~Node;
                 make() as State { State { next~ } }
                 mut state.hold(n as Node) { state::next = n; } }
             main() { a as mut Node = Node(); a.hold(a); }",
        )
        .iter()
        .map(|d| d.code)
        .collect();
        assert_eq!(found, vec![codes::E5001]);
    }

    #[test]
    fn a_copy_is_asked_for_by_name() {
        fine(&format!(
            "{P} q as mut Point = p.copy(); q::x = 5;
             fortis_print(\"{{p::x}} {{q::x}}\");"
        ));
    }

    #[test]
    fn an_argument_gives_the_value_away() {
        assert_eq!(
            said(&format!("{P} take(p); fortis_print(\"{{p::x}}\");")),
            vec![codes::E5001]
        );
        fine(&format!("{P} take(p.copy()); fortis_print(\"{{p::x}}\");"));
    }

    #[test]
    fn push_gives_the_value_away() {
        assert_eq!(
            said(&format!(
                "{P} ps as mut List<Point> = []; ps.push(p);
                 fortis_print(\"{{p::x}}\");"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn a_map_key_goes_into_the_map() {
        assert_eq!(
            said(&format!(
                "{P} m as mut Map<Point, int> = Map(); m[p] = 1;
                 fortis_print(\"{{p::x}}\");"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{P} m as mut Map<Point, int> = Map(); m[p.copy()] = 1;
             fortis_print(\"{{p::x}}\");"
        ));
    }

    #[test]
    fn giving_a_part_gives_only_that_part() {
        let line = "line as Line = Line {
            start = Point { x = 1, y = 2 },
            end = Point { x = 3, y = 4 } };";
        fine(&format!(
            "{line} s as Point = line::start;
             fortis_print(\"{{s::x}} {{line::end::x}}\");"
        ));
        assert_eq!(
            said(&format!(
                "{line} s as Point = line::start;
                 fortis_print(\"{{line::start::x}}\");"
            )),
            vec![codes::E5001]
        );
        assert_eq!(
            said(&format!(
                "{line} s as Point = line::start;
                 q as Line = line;"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{line} s as Point = line::start.copy();
             fortis_print(\"{{s::x}} {{line::end::x}}\");"
        ));
    }

    #[test]
    fn a_part_of_the_receiver_stays_with_the_caller() {
        assert_eq!(
            diagnostics(
                "struct Point { x as mut int; y as int; }
                 struct Line { start as Point; end as Point;
                     state.first() as Point { return state::start; } }
                 main() {}"
            )
            .iter()
            .map(|d| d.code)
            .collect::<Vec<_>>(),
            vec![codes::E5015]
        );
    }

    #[test]
    fn a_condition_parameter_only_looks() {
        let c = "c as ~Point = Point { x = 1, y = 2 };";
        let ps = "ps as List<Point> = [Point { x = 1, y = 2 }];";
        assert_eq!(
            said(&format!(
                "{c} d as ~Point = c.when {{ |p| r as Point = p;
                     r::x > 0 }};"
            )),
            vec![codes::E5015]
        );
        let eat = "eat(p as Point) as bool { fortis_print(\"{p::x}\"); return
                   true; }";
        let got: Vec<Code> = diagnostics(&format!(
            "{POINT} {eat} main() {{ {ps} q as ~Point =
             ps.find[p](eat(p)); }}"
        ))
        .iter()
        .map(|d| d.code)
        .collect();
        assert!(got.contains(&codes::E5015), "{got:?}");
        fine(&format!(
            "{c} d as ~Point = c.when {{ |p| p::x > 0 }};"
        ));
    }

    #[test]
    fn a_walk_gives_the_elements_away() {
        let ps = "ps as List<Point> = [Point { x = 1, y = 2 }];";
        fine(&format!("{ps} for p in ps {{ take(p); }}"));
        assert_eq!(
            said(&format!(
                "{ps} for p in ps {{ take(p); }}
                 fortis_print(\"{{ps.len()}}\");"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{ps} for p in ps.copy() {{ take(p); }}
             fortis_print(\"{{ps.len()}}\");"
        ));
    }

    #[test]
    fn a_question_to_a_list_gives_the_list_away() {
        let ps = "ps as List<Point> = [Point { x = 1, y = 2 }];";
        assert_eq!(
            said(&format!(
                "{ps} p as ~Point = ps.first();
                 fortis_print(\"{{ps.len()}}\");"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{ps} p as ~Point = ps.copy().first();
             fortis_print(\"{{ps.len()}}\");"
        ));
    }

    #[test]
    fn a_branch_that_gives_gives_for_good() {
        assert_eq!(
            said(&format!(
                "{P} if p::x > 0 {{ take(p); }} fortis_print(\"{{p::x}}\");"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn a_loop_gives_on_its_first_pass() {
        assert_eq!(
            said(&format!(
                "{P} n as mut int = 0;
                 while n < 2 {{ take(p); n = n + 1; }}"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn a_loop_condition_gives_on_every_pass() {
        let found: Vec<Code> = diagnostics(
            "struct Point { x as mut int; y as int; }
             eats(p as Point) as bool { return p::x > 5; }
             main() {
                 p as mut Point = Point { x = 1, y = 2 };
                 n as mut int = 0;
                 while n < 2 && !eats(p) { n = n + 1; }
             }",
        )
        .iter()
        .map(|d| d.code)
        .collect();
        assert_eq!(found, vec![codes::E5001]);
    }

    #[test]
    fn a_loop_condition_that_reads_is_fine() {
        fine(&format!(
            "{P} while p::x < 5 {{ p::x = p::x + 1; }}"
        ));
    }

    #[test]
    fn a_new_value_makes_the_name_good_again() {
        fine(&format!(
            "{P} take(p); p = Point {{ x = 7, y = 8 }};
             fortis_print(\"{{p::x}}\");"
        ));
    }

    #[test]
    fn a_copy_stops_at_storage_of_its_own() {
        assert_eq!(
            said(
                "outer as List<List<int>> = [[1]];
                 twin as List<List<int>> = outer.copy();"
            ),
            vec![codes::E5016]
        );
        assert_eq!(
            diagnostics(
                "struct Holder { items as List<int>; tag as int; }
                 main() {
                     h as Holder = Holder { items = [1], tag = 7 };
                     g as Holder = h.copy();
                 }"
            )
            .iter()
            .map(|d| d.code)
            .collect::<Vec<_>>(),
            vec![codes::E5016]
        );
        fine(
            "line as Line = Line { start = Point { x = 1, y = 2 },
                                   end = Point { x = 3, y = 4 } };
             twin as Line = line.copy(); fortis_print(\"{line::start::x}\");",
        );
        ok("struct Box<T> { value as T; }
            main() {
                b as Box<int> = Box { value = 2 };
                c as Box<int> = b.copy();
                fortis_print(\"{b::value}\");
            }");
    }

    #[test]
    fn an_enum_holding_itself_moves_and_has_no_word_copy() {
        const SELF_HOLDING: &str =
            "enum E { x(n as List<E>), y(k as int) }";
        let codes = |body: &str| {
            diagnostics(&format!("{SELF_HOLDING} main() {{ {body} }}"))
                .iter()
                .map(|d| d.code)
                .collect::<Vec<_>>()
        };
        let a = "a as E = E::y { k = 5 };";
        assert_eq!(
            codes(&format!(
                "{a} b as E = E::x {{ n = [a] }};
                 c as E = E::x {{ n = [a] }};"
            )),
            vec![codes::E5001]
        );
        assert_eq!(
            codes(&format!("{a} b as E = a.copy();")),
            vec![codes::E5016]
        );
    }

    const LEND: &str = "struct Box { n as mut int; }
        bump(w as MutRef<Box>) { w::n = w::n + 1; }
        two(a as MutRef<Box>, b as MutRef<Box>) { a::n = b::n; }
        put(w as MutRef<Box>, b as Box) { w::n = b::n; }";

    fn lend(body: &str) -> Vec<Code> {
        diagnostics(&format!("{LEND} main() {{ {body} }}"))
            .iter()
            .map(|d| d.code)
            .collect()
    }

    const HELD: &str = "b as mut Box = Box { n = 1 };";

    #[test]
    fn a_mut_ref_keeps_the_place_to_itself() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref();
                 fortis_print(\"{{b::n}}\"); bump(w);"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_reference_to_an_element_holds_the_list() {
        assert_eq!(
            lend(
                "xs as mut List<Box> = [Box { n = 1 }];
                 v as Ref<Box> = xs[0].ref();
                 xs.push(Box { n = 2 }); fortis_print(\"{v::n}\");"
            ),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_ref_keeps_the_place_unchanged() {
        assert_eq!(
            lend(&format!(
                "{HELD} r as Ref<Box> = b.ref(); fortis_print(\"{{b::n}}\");
                 b::n = 5; fortis_print(\"{{r::n}}\");"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn an_argument_holds_the_place_to_the_end_of_the_call() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref(); put(w, b);"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn after_the_last_use_the_place_is_free() {
        assert!(lend(&format!(
            "{HELD} w as MutRef<Box> = b.mut_ref(); bump(w);
             fortis_print(\"{{b::n}}\");"
        ))
        .is_empty());
    }

    #[test]
    fn a_reference_in_a_loop_holds_to_its_end() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref();
                 n as mut int = 0;
                 while n < 2 {{
                     bump(w);
                     fortis_print(\"{{b::n}}\");
                     n = n + 1;
                 }}"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_use_in_the_other_branch_does_not_hold_this_one() {
        assert!(lend(&format!(
            "{HELD} w as MutRef<Box> = b.mut_ref();
             c as bool = true;
             if c {{
                 bump(w);
                 fortis_print(\"{{b::n}}\");
             }} else {{
                 bump(w);
             }}"
        ))
        .is_empty());
    }

    #[test]
    fn a_use_after_the_branches_holds_both() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref();
                 c as bool = true;
                 if c {{
                     fortis_print(\"{{b::n}}\");
                 }}
                 bump(w);"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn in_a_loop_the_other_branch_is_reached_next_time() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref();
                 n as mut int = 0;
                 while n < 2 {{
                     if n == 0 {{
                         fortis_print(\"{{b::n}}\");
                     }} else {{
                         bump(w);
                     }}
                     n = n + 1;
                 }}"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_mut_ref_is_not_passed_twice() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref(); two(w, w);"
            )),
            vec![codes::E5020]
        );
    }

    const SPANS: &str = "struct H { r as MutSpan<int>; q as MutSpan<int>;
            state.join(o as MutSpan<int>) { o.set(0, 1)~; } }
        entity Ent { n as mut int; state.look(o as MutRef<Ent>) as int { return state::n; } }
        two(a as MutSpan<int>, b as MutSpan<int>) { b.set(0, 2)~; }
        maybe(a as ~MutSpan<int>, b as MutSpan<int>) { b.set(0, 2)~; }
        hold(h as H, b as MutSpan<int>) { }
        keep(xs as MutRef<List<MutSpan<int>>>, s as MutSpan<int>) { xs.push(s); }
        same(s as MutSpan<int>) as MutSpan<int> { return s; }
        ptrs(a as *mut int, b as *mut int) { *a = *b; }";

    fn spans(body: &str) -> Vec<Code> {
        diagnostics(&format!(
            "{SPANS} main() {{ arena(Resource::bytes(256), \"t\") {{ |a|
                 s as MutSpan<int> = a.alloc_zeroed(4);
                 t as MutSpan<int> = a.alloc_zeroed(4);
                 {body}
             }}; }}"
        ))
        .iter()
        .map(|d| d.code)
        .collect()
    }

    #[test]
    fn a_pair_of_mutable_arguments_may_not_share_a_place() {
        let list = "xs as mut List<MutSpan<int>> = [];";
        for body in [
            "two(s, s);".to_string(),
            "maybe(s, s);".to_string(),
            "u as MutSpan<int> = s; two(u, s);".to_string(),
            "u as ~MutSpan<int> = s; two(s, u.or(t));".to_string(),
            "two(same(s), s);".to_string(),
            "two(same(s), same(s));".to_string(),
            "u as MutSpan<int> = match true { true => s, _ => t }; two(u, t);".to_string(),
            "u as mut MutSpan<int> = s; if s.get(0).or(0) > 9 { u = t; } two(u, s);".to_string(),
            "f as (MutSpan<int>, MutSpan<int>) as () = two; f(s, s);".to_string(),
            "h as H = H { r = s, q = t }; two(h::r, s);".to_string(),
            "h as H = H { r = s, q = t }; h.join(t);".to_string(),
            "h as H = H { r = s, q = t }; hold(h, s);".to_string(),
            format!("{list} xs.push(s); two(xs[0], s);"),
            format!(
                "{list} v as MutRef<List<MutSpan<int>>> = xs.mut_ref();
                 keep(v, s); two(xs[0], s);"
            ),
            "x as mut int = 1; ptrs(&mut x, &mut x);".to_string(),
            "xs as mut List<int> = [1, 2]; ptrs(&mut xs[0], &mut xs[1]);".to_string(),
            "e as mut Ent = Ent { n = 1 }; v as MutRef<Ent> = e.mut_ref(); v.look(v);"
                .to_string(),
        ] {
            assert_eq!(spans(&body), vec![codes::E5020], "{body}");
        }
    }

    #[test]
    fn a_pair_of_mutable_arguments_may_name_disjoint_places() {
        for body in [
            "two(s, t); two(t, s); for i in 0..2 { two(s, t); }",
            "two(a.alloc_zeroed(4), a.alloc_zeroed(4));",
            "two(same(s), same(t));",
            "u as mut MutSpan<int> = s; u = t; two(u, s);",
            "u as MutSpan<int> = a.alloc_zeroed(4); h as H = H { r = s, q = t }; hold(h, u);",
            "xs as mut List<MutSpan<int>> = []; xs.push(s); xs.push(s);",
            "x as mut int = 1; y as mut int = 1; ptrs(&mut x, &mut y);",
        ] {
            assert_eq!(spans(body), vec![], "{body}");
        }
        assert_eq!(
            diagnostics(
                "struct P { n as mut int; m as mut int; }
                 ptrs(a as *mut int, b as *mut int) { *a = *b; }
                 main() { p as mut P = P { n = 1, m = 2 }; ptrs(&mut p::n, &mut p::m); }"
            )
            .len(),
            0
        );
    }

    #[test]
    fn taking_out_of_an_own_optional_gives_it_away() {
        let f = "found as ~Point = Point { x = 1, y = 2 };";
        assert_eq!(
            said(&format!(
                "{f} p as Point = found.or(Point {{ x = 0, y = 0 }});
                 q as Point = found.or(p);"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn what_is_behind_a_reference_stays_with_its_owner() {
        let f = "found as ~Point = Point { x = 1, y = 2 };
                 view as Ref<~Point> = found.ref();";
        assert_eq!(
            said(&format!(
                "{f} p as Point = view.or(Point {{ x = 0, y = 0 }});"
            )),
            vec![codes::E5015]
        );
    }

    #[test]
    fn a_step_holds_the_place_to_its_end() {
        assert_eq!(
            lend(
                "f as mut ~Box = Box { n = 1 };
                 z as Box = Box { n = 0 };
                 w as MutRef<~Box> = f.mut_ref();
                 w.then { |b|
                     bump(b);
                     fortis_print(\"{f.or(z)::n}\");
                 }~;"
            ),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_question_over_a_question_gives_the_collection() {
        let m = "m as mut Map<string, string> = Map();
                 m.put(\"a\", \"x\");";
        assert_eq!(
            said(&format!("{m} s as ~string = m.get(\"a\");")),
            vec![codes::E5028]
        );
        let xs = "xs as List<string> = [\"x\"];";
        assert_eq!(
            said(&format!(
                "{xs} s as string = xs.first().or(\"\");
                 fortis_print(\"{{xs}}\");"
            )),
            vec![codes::E5028]
        );
        fine(&format!(
            "{xs} view as Ref<List<string>> = xs.ref();
             s as string = view.first().then {{ |r| r.copy() }}.or(\"\");
             fortis_print(\"{{s}} {{xs}}\");"
        ));
    }

    #[test]
    fn the_default_goes_where_the_answer_goes() {
        let x = "x_from as List<Point> = []; x as ~Point =
                 x_from.first();
                 spare as Point = Point { x = 0, y = 0 };";
        assert_eq!(
            said(&format!(
                "{x} p as Point = x.or(spare);
                 fortis_print(\"{{spare::x}}\");"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{x} fortis_print(\"{{x.or(spare)::y}}\");
             fortis_print(\"{{spare::x}}\");"
        ));
    }

    #[test]
    fn an_answer_read_over_a_view_is_not_copied_deep() {
        let names = "names as List<List<string>> = [[\"а\"]];
                     view as Ref<List<List<string>>> = names.ref();";
        assert_eq!(
            said(&format!(
                "{names} fortis_print(\"{{view.at(0).or([\"б\"]).len()}}\");"
            )),
            vec![codes::E4001]
        );
        let got = advice(&format!(
            "main() {{ {names}
                 n as int = view.at(0).or([\"б\"]).len(); }}"
        ));
        let named = got.iter().any(|n| n.contains(".or(seen)"));
        assert!(named, "{got:?}");
        fine(&format!(
            "{names} spare as List<string> = [\"б\"];
             spare_view as Ref<List<string>> = spare.ref();
             fortis_print(\"{{view.at(0).or(spare_view).len()}} {{names}}\");"
        ));
        fine(
            "words as List<string> = [\"а\"]; k as int = 1;
             nums as List<int> = [1];
             fortis_print(\"{nums.at(5).or(k)}\");
             fortis_print(\"{nums.at(0).or(k)} {words} {nums}\");",
        );
    }

    #[test]
    fn a_walk_holds_its_place() {
        let xs = "xs as mut List<int> = [1, 2];";
        assert_eq!(
            said(&format!("{xs} for x in xs {{ xs = [9]; }}")),
            vec![codes::E5020]
        );
        fine(&format!(
            "{xs} for x in xs {{ xs[0] = x + 1; }}
             xs = [9]; fortis_print(\"{{xs}}\");"
        ));
    }

    #[test]
    fn a_walk_through_a_view_protects_the_collection() {
        let maps = [
            ("string", "view.put(\"b\", 2);"),
            ("int", "view.put(2, 2);"),
            ("string", "view[\"b\"] = 2;"),
            ("int", "view[k] += 1;"),
            ("string", "edit(view);"),
        ];
        for (key, edit) in maps {
            let source = format!(
                "edit(m as MutRef<Map<string, int>>) {{
                     m.put(\"b\", 2);
                 }}
                 walk(view as MutRef<Map<{key}, int>>) {{
                     for k in view {{
                         {edit}
                         fortis_print(\"{{k}}\");
                     }}
                 }}
                 main() {{}}"
            );
            let found = diagnostics(&source);
            assert!(
                found.iter().any(|d| d.code == codes::E5020),
                "{edit}: {found:?}"
            );
        }
        assert_eq!(
            said(
                "xs as mut List<string> = [\"a\"];
                 view as MutRef<List<string>> = xs.mut_ref();
                 for s in view { view.push(\"b\"); fortis_print(\"{s}\"); }",
            ),
            vec![codes::E5020]
        );
        fine(
            "xs as mut List<string> = [\"a\"];
             view as MutRef<List<string>> = xs.mut_ref();
             for s in view { fortis_print(\"{view}\"); fortis_print(\"{s}\"); }",
        );
    }

    #[test]
    fn a_walk_protects_a_field_through_other_views() {
        for (edit, rejected) in [
            ("alias.put(\"b\", 2);", true),
            ("edit(alias);", true),
            ("s::m.put(\"b\", 2);", true),
            ("edit_box(s);", true),
            ("s::other.put(\"b\", 2);", false),
        ] {
            let source = format!(
                "struct Box {{
                     m as mut Map<string, int>;
                     other as mut Map<string, int>;
                 }}
                 edit(m as MutRef<Map<string, int>>) {{
                     m.put(\"b\", 2);
                 }}
                 edit_box(s as MutRef<Box>) {{ s::m.put(\"b\", 2); }}
                 walk(s as MutRef<Box>) {{
                     view as MutRef<Map<string, int>> = s::m.mut_ref();
                     alias as MutRef<Map<string, int>> = view;
                     for k in view {{
                         {edit}
                         fortis_print(\"{{k}}\");
                     }}
                 }}
                 main() {{}}"
            );
            let found = diagnostics(&source);
            assert_eq!(
                !found.is_empty(),
                rejected,
                "{edit}: {found:?}"
            );
            assert!(
                found.iter().all(|d| d.code == codes::E5020),
                "{edit}: {found:?}"
            );
        }
    }

    fn refuses_walk_change(source: &str) {
        let found = diagnostics(source);
        assert!(
            found.iter().any(|d| {
                d.code == codes::E5020
                    && d.secondary.iter().any(|place| {
                        place.text == "walked here"
                    })
            }),
            "{source}\n{found:?}"
        );
    }

    const BAG: &str = "struct Bag {
            ys as mut List<string>;
            zs as mut List<string>;
        }
        enum Wrap { empty, full(bag as Bag), }
        none() as ~Bag { return ~; }
        grow(b as MutRef<Bag>) { b::ys.push(\"q\"); }";

    fn bag(params: &str, body: &str) -> Vec<Code> {
        diagnostics(&format!("{BAG} f({params}) {{ {body} }} main() {{}}"))
            .iter()
            .map(|d| d.code)
            .collect()
    }

    /// A reference read out of another one borrows the path through it.
    #[test]
    fn a_field_bound_by_match_is_lent_by_the_matched_reference() {
        let owner = "b as mut Bag = Bag { ys = [\"a\"], zs = [] };";
        let made = format!("{owner} r as MutRef<Bag> = b.mut_ref();");
        let matched = |edit: &str| {
            format!("match r {{ Bag {{ ys, zs }} => {{ {edit} }}, _ => {{}}, }};")
        };
        for (params, head) in [("", made.as_str()), ("r as MutRef<Bag>", "")] {
            for edit in [
                r#"r::ys[0] = "z";"#,
                r#"r::ys.push("z");"#,
                "r::ys = [];",
                "grow(r);",
                "fortis_print(\"{r::ys.len()}\");",
            ] {
                let used = matched(&format!("{edit} fortis_print(\"{{ys.len()}}\");"));
                assert_eq!(
                    bag(params, &format!("{head} {used}")),
                    vec![codes::E5020],
                    "{head} {used}"
                );
                let last = matched(&format!("fortis_print(\"{{ys.len()}}\"); {edit}"));
                assert_eq!(bag(params, &format!("{head} {last}")), vec![], "{head} {last}");
            }
            for edit in [
                r#"r::zs.push("z"); fortis_print("{ys.len()}");"#,
                r#"ys.push("a"); zs.push("b"); ys.push("c");"#,
            ] {
                assert_eq!(bag(params, &format!("{head} {}", matched(edit))), vec![], "{edit}");
            }
        }
        for (make, edit) in [
            ("mut_ref", r#"b::ys[0] = "z";"#),
            ("ref", r#"b::ys[0] = "z";"#),
            ("ref", r#"b::ys.push("z");"#),
        ] {
            let view = if make == "ref" { "Ref" } else { "MutRef" };
            let head = format!("{owner} r as {view}<Bag> = b.{make}();");
            let used = matched(&format!("{edit} fortis_print(\"{{ys.len()}}\");"));
            assert_eq!(bag("", &format!("{head} {used}")), vec![codes::E5020], "{head} {used}");
            let last = matched(&format!("fortis_print(\"{{ys.len()}}\"); {edit}"));
            assert_eq!(bag("", &format!("{head} {last}")), vec![], "{head} {last}");
        }
        assert_eq!(
            bag("r as Ref<Bag>", &matched("fortis_print(\"{r::ys.len()}\"); fortis_print(\"{ys.len()}\");")),
            vec![]
        );
    }

    #[test]
    fn every_way_through_a_reference_keeps_the_place() {
        for (params, body) in [
            ("r as MutRef<Wrap>", "match r {
                Wrap::full(bag) => { r = Wrap::empty; fortis_print(\"{bag::ys.len()}\"); }, _ => {}, };"),
            ("r as MutRef<~Bag>", "match r {
                bag as Bag => { r = none(); fortis_print(\"{bag::ys.len()}\"); }, ~ => {}, };"),
            ("r as MutRef<~Bag>", "r.then { |bag| r = none(); fortis_print(\"{bag::ys.len()}\"); }~;"),
            ("r as MutRef<List<string>>",
                r#"r.first().then { |s| r.push("z"); fortis_print("{s}"); }~;"#),
            ("r as MutRef<Map<string, string>>",
                r#"r.get("a").then { |s| r.put("a", "z"); fortis_print("{s}"); }~;"#),
            ("r as MutRef<Bag>", r#"v as MutRef<Bag> = r; w as MutRef<Bag> = v;
                s as Ref<string> = w::ys[0].ref(); r::ys.push("z"); fortis_print("{s}");"#),
            ("", r#"b as mut Bag = Bag { ys = ["a"], zs = [] };
                r as MutRef<Bag> = b.mut_ref(); v as MutRef<Bag> = r;
                s as Ref<string> = v::ys[0].ref(); r::ys.push("z"); fortis_print("{s}");"#),
        ] {
            assert_eq!(bag(params, body), vec![codes::E5020], "{body}");
        }
        for (params, body) in [
            ("r as MutRef<~Bag>", "r.then { |bag| fortis_print(\"{bag::ys.len()}\"); r = none(); }~;"),
            ("r as MutRef<List<string>>",
                r#"r.first().then { |s| fortis_print("{s}"); r.push("z"); }~;"#),
            ("r as MutRef<List<int>>",
                "r.first().then { |n| r.push(n + 1); fortis_print(\"{n}\"); }~;"),
            ("r as MutRef<Bag>", r#"v as MutRef<Bag> = r; v::ys.push("a");
                r::ys.push("z");"#),
        ] {
            assert_eq!(bag(params, body), vec![], "{body}");
        }
    }

    #[test]
    fn a_walk_holds_a_list_bound_by_match() {
        for edit in [r#"r::ys.push("z");"#, r#"r::ys[0] = "z";"#] {
            let src = format!(
                r#"struct Bag {{ ys as mut List<string>; }}
                main() {{
                    b as mut Bag = Bag {{ ys = ["alpha", "beta"] }};
                    r as MutRef<Bag> = b.mut_ref();
                    u as int = match r {{
                        Bag {{ ys }} => {{
                            for s in ys {{
                                {edit}
                                fortis_print("{{s.len()}}");
                            }}
                            1
                        }},
                        _ => 0,
                    }};
                    fortis_print("{{b::ys.len()}} {{u}}");
                }}"#
            );
            refuses_walk_change(&src);
        }
    }

    #[test]
    fn a_walk_holds_a_map_bound_by_match_through_either_alias() {
        let before = "v as MutRef<Map<string, string>> =
                      r::m.mut_ref();";
        for (decl, walk, edit) in [
            ("", "m", r#"r::m.put("a", "changed");"#),
            (before, "v", r#"m.put("a", "changed");"#),
            (before, "m", r#"v.put("a", "changed");"#),
        ] {
            let src = format!(
                r#"struct Bag {{ m as mut Map<string, string>; }}
                main() {{
                    b as mut Bag = Bag {{ m = Map() }};
                    b::m.put("a", "original");
                    r as MutRef<Bag> = b.mut_ref();
                    u as int = match r {{
                        Bag {{ m }} => {{
                            {decl}
                            for k in {walk} {{
                                {edit}
                                fortis_print("{{k}}");
                            }}
                            1
                        }},
                        _ => 0,
                    }};
                    fortis_print("{{u}}");
                }}"#
            );
            refuses_walk_change(&src);
        }
    }

    #[test]
    fn a_walk_holds_only_the_matched_field_until_the_walk_ends() {
        let source = r#"struct Bag {
            a as mut Map<string, int>;
            b as mut Map<string, int>;
        }
        main() {
            bag as mut Bag = Bag { a = Map(), b = Map() };
            bag::a.put("a", 1);
            r as MutRef<Bag> = bag.mut_ref();
            u as int = match r {
                Bag { a, b } => {
                    for k in a {
                        b.put("b", 2);
                        fortis_print("{k}");
                    }
                    r::a.put("a", 4);
                    1
                },
                _ => 0,
            };
            fortis_print("{u}");
        }"#;
        ok(source);
    }

    #[test]
    fn a_walk_holds_a_nested_variant_field_bound_by_match() {
        refuses_walk_change(
            r#"struct Bag { xs as mut List<string>; }
            enum Wrap { empty, full(bag as Bag), }
            struct Slot { wrap as mut Wrap; }
            main() {
                slot as mut Slot = Slot {
                    wrap = Wrap::full { bag = Bag { xs = ["x"] } },
                };
                r as Ref<Slot> = slot.ref();
                u as int = match r {
                    Slot { wrap = Wrap::full(Bag { xs }) } => {
                        for s in xs {
                            slot::wrap = Wrap::empty;
                            fortis_print("{s.len()}");
                        }
                        1
                    },
                    _ => 0,
                };
                fortis_print("{u}");
            }"#,
        );
    }

    #[test]
    fn a_search_holds_the_buffer_of_a_borrowed_list() {
        refuses_walk_change(
            r#"grow(v as MutRef<List<string>>) as bool {
                v.push("z");
                return true;
            }
            main() {
                xs as mut List<string> = ["x"];
                v as MutRef<List<string>> = xs.mut_ref();
                hit as bool = v.any[s](grow(v) && s.len() > 0);
                fortis_print("{hit}");
            }"#,
        );
    }

    #[test]
    fn a_search_pattern_holds_the_buffer_of_a_borrowed_list() {
        refuses_walk_change(
            r#"struct Word { text as string; tag as int; }
            query(v as MutRef<List<Word>>) as int { return v.len(); }
            main() {
                xs as mut List<Word> = [Word { text = "1", tag = 0 }];
                v as MutRef<List<Word>> = xs.mut_ref();
                hit as bool = v.any[Word { text, .. }](
                    text.len() > 0 && query(v) >= 0);
                fortis_print("{hit}");
            }"#,
        );
    }

    #[test]
    fn an_element_yielded_by_reference_excludes_indexed_writes() {
        assert_eq!(
            said(
                "xs as mut List<Point> = [Point { x = 1, y = 2 }];
                 v as MutRef<List<Point>> = xs.mut_ref();
                 for item in v { v[0]::x = 9; item::x = 8; }",
            ),
            vec![codes::E5020],
        );
        fine(
            "xs as mut List<int> = [1, 2];
             for n in xs { xs[0] = 9; fortis_print(\"{n}\"); }
             v as MutRef<List<int>> = xs.mut_ref();
             for n in v { v[0] = 9; fortis_print(\"{n}\"); }",
        );
    }

    #[test]
    fn numbers_are_copied_by_reading() {
        fine("a as int = 1; b as int = a; fortis_print(\"{a} {b}\");");
    }

    #[test]
    fn a_string_is_given_away_like_a_list() {
        assert_eq!(
            said("a as string = \"x\"; b as string = a; fortis_print(\"{a}\");"),
            vec![codes::E5001]
        );
        fine(
            "a as string = \"x\"; b as string = a.copy();
             fortis_print(\"{a} {b}\");",
        );
    }

    /// Diagnostic notes for `E5001` errors on a program defining `POINT`.
    fn notes(body: &str) -> Vec<String> {
        diagnostics(&format!("{POINT} main() {{ {body} }}"))
            .into_iter()
            .filter(|d| d.code == codes::E5001)
            .flat_map(|d| d.notes)
            .collect()
    }

    #[test]
    fn the_note_copies_the_part_that_was_given() {
        let got = notes(
            "l as Line = Line { start = Point { x = 1, y = 2 },
                               end = Point { x = 3, y = 4 } };
             s as Point = l::start;
             take(s);
             fortis_print(\"{l::start::x}\");",
        );
        assert!(
            got.iter().any(|n| n.contains("`l::start.copy()`")),
            "{got:?}"
        );
    }

    #[test]
    fn the_note_after_a_walk_offers_a_reference() {
        let got = notes(
            "ps as List<Point> = [Point { x = 1, y = 2 }];
             for p in ps { take(p); }
             fortis_print(\"{ps.len()}\");",
        );
        assert!(
            got.iter().any(|n| n.contains(
                "`items as Ref<List<Point>> = ps.ref();`"
            )),
            "{got:?}"
        );
    }

    #[test]
    fn a_part_of_a_type_parameter_is_offered_a_reference() {
        let found = diagnostics(
            "struct Pair<A> { left as A;
                 state.first() as A { return state::left; } }
             main() { p as Pair<int> = Pair { left = 1 };
                 fortis_print(\"{p.first()}\"); }",
        );
        let help: Vec<&String> = found
            .iter()
            .filter(|d| d.code == codes::E5015)
            .flat_map(|d| &d.help)
            .collect();
        assert!(
            help.iter().any(|h| h.contains("Ref<A>")),
            "{help:?}"
        );
        assert!(
            help.iter().all(|h| !h.contains(".copy()")),
            "{help:?}"
        );
    }

    #[test]
    fn the_note_names_no_assignment() {
        let got = notes(&format!("{P} take(p); fortis_print(\"{{p::x}}\");"));
        assert!(
            got.iter().any(|n| n.contains("`p.copy()`")),
            "{got:?}"
        );
        assert!(
            got.iter().all(|n| !n.contains("assignment")),
            "{got:?}"
        );
    }

    /// Diagnostic notes and hints for all errors in `src`.
    fn advice(src: &str) -> Vec<String> {
        diagnostics(src)
            .into_iter()
            .flat_map(|d| d.notes.into_iter().chain(d.help))
            .collect()
    }

    #[test]
    fn no_copy_is_offered_where_one_word_does_not_copy() {
        let got = advice(
            "struct Holder { items as List<int>; tag as int; }
             keep(h as Holder) { fortis_print(\"{h::tag}\"); }
             main() {
                 h as Holder = Holder { items = [1], tag = 7 };
                 keep(h);
                 fortis_print(\"{h::tag}\");
             }",
        );
        assert!(
            got.iter().any(|n| n.contains("`view as Ref<Holder>")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".copy()")), "{got:?}");
        let got = advice(
            "main() {
                 a as ~List<int> = [1];
                 b as ~List<int> = a;
                 fortis_print(\"{a.or([])}\");
             }",
        );
        assert!(got.iter().all(|n| !n.contains(".copy()")), "{got:?}");
        let got = advice(
            "struct Holder { items as List<int>; tag as int; }
             main() {
                 f as ~Holder = Holder { items = [1], tag = 7 };
                 view as Ref<~Holder> = f.ref();
                 h as Holder = view.or(Holder { items = [], tag = 0 });
             }",
        );
        assert!(
            got.iter().any(|n| n.contains("`view.then")),
            "{got:?}"
        );
    }

    #[test]
    fn no_copy_is_offered_for_cell_owner() {
        let got = advice(
            "cell Worker {
                 seen as mut int = 0;
                 mut state.tick() { state::seen = state::seen + 1; }
             }
             main() {
                 w as Cell<Worker> = create Worker();
                 w2 as Cell<Worker> = w;
                 w.drain();
                 w2.drain();
             }",
        );
        assert!(
            got.iter().any(|n| n.contains("Addr<Worker>")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".copy()")), "{got:?}");
        assert!(got.iter().all(|n| !n.contains(".ref()")), "{got:?}");
    }

    #[test]
    fn no_copy_or_ref_is_offered_for_optional_cell_owner() {
        let got = advice(
            "cell Worker {
                 seen as mut int = 0;
                 mut state.tick() { state::seen = state::seen + 1; }
             }
             main() {
                 w as ~Cell<Worker> = create Worker();
                 w2 as ~Cell<Worker> = w;
                 w3 as ~Cell<Worker> = w;
                 w2~;
                 w3~;
             }",
        );
        assert!(
            got.iter().any(|n| n.contains("Addr<Worker>")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".copy()")), "{got:?}");
        assert!(got.iter().all(|n| !n.contains(".ref()")), "{got:?}");
    }

    const SHARED: &str = "entity Shared { n as mut int; }";

    #[test]
    fn a_reference_is_not_offered_across_a_cell() {
        let got = advice(&format!(
            "{SHARED}
             cell Worker {{
                 seen as mut int = 0;
                 mut state.take(s as Shared) {{ state::seen = 1; }}
             }}
             main() {{
                 w as Cell<Worker> = create Worker();
                 s as Shared = Shared {{ n = 1 }};
                 w.post().take(s);
                 w.post().take(s);
                 w.drain();
             }}"
        ));
        assert!(
            got.iter().any(|n| n.contains("for each letter")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".ref()")), "{got:?}");
        let got = advice(&format!(
            "{SHARED}
             cell Keeper {{
                 kept as Shared = Shared {{ n = 1 }};
                 state.give() as Shared {{ return state::kept; }}
             }}
             main() {{ }}"
        ));
        assert!(
            got.iter().any(|n| n.contains("does not leave the cell")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".ref()")), "{got:?}");
        ok(&format!(
            "{SHARED}
             cell Keeper {{
                 kept as Shared = Shared {{ n = 1 }};
                 state.give() as Shared {{
                     return Shared {{ n = state::kept::n }};
                 }}
             }}
             main() {{
                 w as Cell<Keeper> = create Keeper();
                 s as Shared = w.ask().give();
                 fortis_print(\"{{s::n}}\");
                 w.drain();
             }}"
        ));
    }

    const GROUP: &str = "struct Group { items as mut List<int>;
                         other as mut List<int>; }";

    fn walk(body: &str) -> Vec<Code> {
        diagnostics(&format!("{GROUP} main() {{ {body} }}"))
            .iter()
            .map(|d| d.code)
            .collect()
    }

    const BOX: &str =
        "b as mut Group = Group { items = [1, 2], other = [] };";

    #[test]
    fn a_walked_field_is_not_replaced() {
        assert_eq!(
            walk(&format!(
                "{BOX} for n in b::items {{ fortis_print(\"{{n}}\");
                 b::items = [7, 8]; }}"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn find_holds_the_place_it_walks() {
        assert_eq!(
            walk(
                "xs as mut List<int> = [1, 2];
                 f as ~int = xs.find[n]((Group { items = xs,
                     other = [] })::items.len() > n);
                 fortis_print(\"{f.or(-1)}\");"
            ),
            vec![codes::E5020, codes::E5001]
        );
        assert_eq!(
            walk(&format!(
                "{BOX} f as ~int = b::items.find[n]((Group {{
                 items = b::items, other = [] }})::items.len() > n);
                 fortis_print(\"{{f.or(-1)}}\");"
            )),
            vec![codes::E5020, codes::E5001]
        );
    }

    #[test]
    fn a_walk_lets_its_element_and_neighbours_be_written() {
        assert_eq!(
            walk(&format!(
                "{BOX} for n in b::items {{ b::items[1] = 8; b::other = [n]; }}
                 b::items = [7]; fortis_print(\"{{b::items.len()}} {{b::other.len()}}\");"
            )),
            vec![]
        );
    }

    #[test]
    fn break_flows_to_the_exit_and_continue_flows_to_the_header() {
        fine(&format!(
            "{P} while true {{ take(p); break; }} p = Point {{ x = 3, y = 4 }}; fortis_print(\"{{p::x}}\");"
        ));
        assert_eq!(
            said(&format!("{P} while true {{ take(p); break; }} fortis_print(\"{{p::x}}\");")),
            vec![codes::E5001]
        );
        fine(&format!(
            "{P} while p::x < 2 {{ take(p); p = Point {{ x = 3, y = 4 }}; continue; }} fortis_print(\"{{p::x}}\");"
        ));
        assert_eq!(
            said(&format!("{P} while p::x < 2 {{ take(p); continue; }}")),
            vec![codes::E5001]
        );
    }

    #[test]
    fn only_paths_that_reach_the_join_contribute_moves() {
        fine(&format!("{P} if p::x == 1 {{ take(p); return; }} fortis_print(\"{{p::x}}\");"));
        assert_eq!(
            said(&format!("{P} if p::x == 1 {{ take(p); }} fortis_print(\"{{p::x}}\");")),
            vec![codes::E5001]
        );
    }

    #[test]
    fn rollback_reads_the_absence_edge_in_reverse_registration_order() {
        let head = "keep(s as string) { fortis_print(\"{s}\"); }";
        ok(&format!(
            "{head} f(s as string, n as ~int) as ~int {{
                ~{{ fortis_print(\"{{s}}\"); }}
                x as int = n.or_return();
                keep(s);
                return x;
            }} main() {{}}"
        ));
        ok(&format!(
            "{head} f(n as ~int) as ~int {{
                s as mut string = \"first\";
                ~{{ fortis_print(\"{{s}}\"); }}
                ~{{ s = \"restored\"; }}
                keep(s);
                return n;
            }} main() {{}}"
        ));
        assert_eq!(
            diagnostics(&format!(
                "{head} f(n as ~int) as ~int {{
                    s as mut string = \"first\";
                    ~{{ s = \"restored\"; }}
                    ~{{ fortis_print(\"{{s}}\"); }}
                    keep(s);
                    return n;
                }} main() {{}}"
            )).iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::E5022]
        );
    }

    #[test]
    fn a_rollback_cannot_read_a_string_taken_by_or() {
        let said = diagnostics(
            r#"f(s as ~string) as ~string {
                   ~{ fortis_print("u {s.or("z")}"); }
                   a as string = s.or("q");
                   fortis_print("{a}");
                   return ~;
               }
               main() { }"#,
        );
        let found: Vec<Code> = said.iter().map(|d| d.code).collect();
        assert_eq!(found, vec![codes::E5022]);
        assert!(
            said[0].help.iter().any(|h| h.contains("read a copy")),
            "{:?}",
            said[0].help
        );
    }

    #[test]
    fn numbers_written_apart_are_different_places() {
        assert_eq!(
            walk(
                "rows as mut List<List<int>> = [[1, 2], [3]];
                 for n in rows[0] { rows[1] = [n]; }
                 fortis_print(\"{rows.len()}\");"
            ),
            vec![]
        );
        assert_eq!(
            walk(
                "rows as mut List<List<int>> = [[1, 2], [3]];
                 i as int = 0;
                 for n in rows[i] { rows[1] = [n]; }
                 fortis_print(\"{rows.len()}\");"
            ),
            vec![codes::E5020]
        );
    }
}
