use std::collections::{BTreeMap, HashMap};

use fortis_diagnostics::Span;
use fortis_tree::{
    const_index_text, BinOp, BindingId, BindingKind, NodeId, PlaceKey,
    PlaceStep, Program, Resolution, UnOp,
};

use crate::{IntWidth, Ty, substituted};
use crate::ir::{
    Block, BlockId, End, Graph, Instr, Layer, Letter, Op, Part, Piece,
    Reg, RegionId, Stepped,
};

use fortis_tree::{
    pattern_span, ArenaExpr, AssignStmt, Block as TreeBlock, Capture,
    ChainOp,
    Expr, ExprKind, ForStmt, Function, IfStmt, InlineBlock, MatchExpr,
    Pattern, SearchHead, SearchOp, Step, Stmt, StrPart, WhileStmt,
};

mod core;
mod expr;
mod flow;
mod meta;
mod nodes;
mod patterns;
mod plan;
mod stmt;
mod undo;

pub use expr::text_at_its_turn;
pub use meta::{Access, CallValueMeta, Instances, LowerMeta, MirMeta, PlaceUse, RequiresClause, StoreRole};
pub use nodes::{NodesBySpan, node_spans};

/// Synthetic binding holding an argument across a branch that follows it.
///
/// Owns the value when the argument moves; retains the borrow when it only views.
pub const PARKED: &str = "parked";

/// Store marker for a name that only views a search step's element owner.
pub const SEARCH_VIEW: &str = "$search_view";

/// Synthetic binding tracking cell liveness (`1` alive, `0` closed) across
/// branches where only some paths close the cell explicitly.
const ALIVE: &str = "alive";
/// Synthetic binding holding the flag of a planned rollback slot: `0` until the
/// slot is armed.
pub const ARMED: &str = "armed";

/// Span where lowering could not proceed.
///
/// Lowering fails explicitly rather than approximating unsupported AST nodes,
/// because downstream analyses rely on exact CFG semantics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Untranslated(pub Span);

/// In-progress basic block whose terminator may not be set yet.
///
/// Finished graphs forbid missing terminators; lowering ensures every block ends
/// with an [`End`].
struct Raw {
    instrs: Vec<Instr>,
    end: Option<End>,
    region: RegionId,
}

/// Enclosing loop context specifying `continue` and `break` targets.
struct Loop {
    again: BlockId,
    after: BlockId,
    /// Active walk checked on function exit to verify container length consistency.
    walk: Option<Walk>,
    /// Number of walks active before entering this loop; `break` and `continue` check
    /// only walks opened inside it.
    depth: usize,
    /// Number of cell-owner frames active before this loop; `break` and `continue`
    /// close only cells opened inside it.
    cell_depth: usize,
    /// Number of active rollback frames at loop entry; transitions crossing
    /// inner transactional frames leave them first.
    frame_depth: usize,
}

/// Planned cut slot of one list place in one frame epoch segment.
#[derive(Clone)]
struct CutSlot {
    flag: BindingId,
    len: BindingId,
    mark: usize,
    action_index: usize,
    segment: usize,
}

/// Planned rollback slot of one `put~` site.
#[derive(Clone)]
struct PutSlot {
    flag: BindingId,
    index: BindingId,
    old: BindingId,
    old_ty: Option<Ty>,
    action_index: usize,
    segment: usize,
}

/// Planned rollback slot of one `~{ ... }` statement.
#[derive(Clone)]
struct UndoSlot {
    action_index: usize,
}

/// One open rollback frame during lowering.
#[derive(Clone)]
struct Frame {
    key: Option<NodeId>,
    local: bool,
    armed_from: usize,
    armed_end: usize,
    subject: Option<BindingId>,
    subject_ty: Option<Ty>,
    walks: usize,
    cells: usize,
    epoch: usize,
    segment: usize,
    slots: Vec<(usize, usize, PlaceKey, CutSlot)>,
    bases: HashMap<PlaceKey, Expr>,
    live: Vec<(BlockId, Vec<Vec<CellOwner>>)>,
    ok: Option<BlockId>,
    fail: Option<BlockId>,
}

/// Live cell owner opened in the current block; closed in LIFO order on block exit.
#[derive(Clone)]
struct CellOwner {
    binding: BindingId,
    name: String,
    span: Span,
    optional: bool,
    /// Block where the cell was created; sets its liveness flag to `1` once per cell
    /// lifetime rather than per loop iteration.
    decl: BlockId,
    /// Optional liveness flag binding. `None` when the cell is live on all paths
    /// reaching this point; otherwise checked before emitting `drain`.
    alive: Option<BindingId>,
}

impl CellOwner {
    /// Empty span for synthetic flag instructions (type comes from the value, not AST).
    fn at(&self) -> Span {
        Span::new(self.span.file, self.span.start, self.span.start)
    }
}

/// Walk state needed to query `has_more`: source, backing binding, position, and
/// header span.
#[derive(Clone)]
struct Walk {
    source: Expr,
    held: Option<BindingId>,
    pos: BindingId,
    span: Span,
}

/// Optional semantic facts used to produce typed MIR during lowering.
pub struct TypedContext<'a> {
    pub params: &'a [(BindingId, String, Ty)],
    pub result: Option<&'a Ty>,
    pub meta: LowerMeta<'a>,
    pub bound: &'a HashMap<String, Ty>,
    pub program: Option<&'a Program>,
    /// Looks up a resolved field on a non-reference receiver type.
    pub field_type: fn(&Program, &Ty, &str) -> Option<Ty>,
    pub nodes: &'a NodesBySpan,
}

/// A nested body and the call sites that determine its type arguments.
pub struct Lifted {
    pub name: String,
    pub function: Function,
    pub captures: Vec<Capture>,
    pub condition_calls: Vec<fortis_tree::NodeId>,
}

/// Lowering state for a single function body.
struct Lower<'a> {
    resolution: &'a Resolution,
    meta: LowerMeta<'a>,
    mut_ref: &'a dyn Fn(Span) -> bool,
    typed: Option<&'a TypedContext<'a>>,
    condition_bound: Option<HashMap<String, Ty>>,
    params: Vec<(BindingId, String, Ty)>,
    result: Option<Ty>,
    reg_types: Vec<Option<Ty>>,
    binding_types: std::collections::BTreeMap<BindingId, Ty>,
    site_ids: std::collections::BTreeMap<(u32, usize), u32>,
    /// Names of lifted nested-function bodies keyed by declaration binding.
    lifted: HashMap<BindingId, String>,
    /// Prefix used when naming lifted bodies (e.g. `wrap<int>` or enclosing nested
    /// function name).
    base: String,
    /// Next sequence number for lifted nested bodies.
    next_lifted: u32,
    /// Lifted declarations.
    decls: Vec<Lifted>,
    blocks: Vec<Raw>,
    at: usize,
    next: u32,
    loops: Vec<Loop>,
    /// Active walks (`for` and `.find`) from outermost to innermost. Exits leaving a
    /// walk verify its length without changing `break`/`continue` targets.
    walks: Vec<Walk>,
    /// Region tree and the region currently being lowered.
    regions: Vec<Option<RegionId>>,
    region: RegionId,
    /// Next synthetic `BindingId` used for compiler-introduced temporaries.
    minted: u32,
    /// Recorded chain-step writes (`Produced` or `Carried`).
    stepped: Vec<Stepped>,
    /// Maps callee parameter bindings to caller argument bindings while lowering a
    /// `requires` precondition at a call site.
    params_at_call: HashMap<BindingId, BindingId>,
    /// Rollback actions armed for empty-value exits in registration order (`~{ ... }`,
    /// `push~`, `put~`). Executed in reverse order on empty exits.
    armed: Vec<Armed>,
    /// Stack of bindings holding the active empty reason inside `.or_else` or `~`
    /// arms so `{~}` can read it across block boundaries.
    reasons: Vec<BindingId>,
    /// Stack of open block frames and their live cell owners (LIFO).
    cell_frames: Vec<Vec<CellOwner>>,
    /// Span of a `create` expression already bound to a user/step binding (`let`,
    /// `.then`, `match`), avoiding an extra temporary `$cell`.
    bound_create: Option<Span>,
    /// Stack of call sites whose `requires` conditions are currently being lowered.
    in_condition: Vec<fortis_tree::NodeId>,
    /// Maps `(block, instr_index)` to the active stack of `requires` call sites.
    condition_calls: HashMap<(u32, usize), Vec<fortis_tree::NodeId>>,
    /// Extra metadata populated only by [`lower_body_for_analysis`].
    mir_meta: Option<MirMeta>,
    /// Clause boundaries for callers that consume proof results.
    requires: Option<Vec<RequiresClause>>,
    ownership_scopes: Vec<Reg>,
    rollback: Option<Span>,
    cell_return: bool,
    /// Role attached to subsequent stores targeting the given binding inside `lower_into`.
    store_target: Option<(BindingId, StoreRole)>,
    /// Pending metadata for the next emitted `Op::CallValue`.
    pending_call_value: Option<CallValueMeta>,
    /// Reason binding opened for each shown match arm, keyed by arm id.
    arm_reasons: HashMap<fortis_tree::NodeId, BindingId>,
    /// Open rollback frames from the root function frame to inner match blocks.
    frames: Vec<Frame>,
    /// Planned rollback slots keyed by reversible mutation call node.
    push_plan: HashMap<NodeId, CutSlot>,
    put_plan: HashMap<NodeId, PutSlot>,
    /// Planned undo slots keyed by block id.
    undo_plan: HashMap<NodeId, UndoSlot>,
    /// Nonzero while lowering a compensation body, where reversible mutations
    /// run once and register no rollback.
    in_compensation: u32,
    /// Indices of rollback actions whose compensation is being lowered.
    executing: Vec<usize>,
    /// Undo actions already reached in textual order in the current activation,
    /// with the region each one is declared in.
    active_undo: BTreeMap<usize, RegionId>,
    /// Shared bindings caching evaluated index values for rollback bases,
    /// keyed by index expression node id.
    index_values: HashMap<u32, BindingId>,
    /// Whether rollback index cache bindings were prepared for this body.
    index_ready: bool,
}


fn deep_irrefutable(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Wildcard | Pattern::Bind { .. } => true,
        Pattern::Record { fields, .. } => {
            fields.iter().all(|f| deep_irrefutable(&f.pattern))
        }
        Pattern::VariantWith { .. }
        | Pattern::Literal(_)
        | Pattern::Range { .. }
        | Pattern::Absent(_)
        | Pattern::Unit(_)
        | Pattern::Fault { .. }
        | Pattern::Typed { .. } => false,
    }
}

/// Reports whether `e` lowers via multiple blocks or forks (such as branches or
/// arenas).
fn is_fork(e: &Expr, checked: &LowerMeta<'_>) -> bool {
    if let ExprKind::Call { callee, .. } = &e.kind {
        if checked.resolution.checks_entry(callee, e.span) {
            return true;
        }
    }
    if let ExprKind::MethodCall { name, args, .. } = &e.kind
        && name == "or_stop"
        && let [message] = &args[..]
        && checked.is_lazy_stop(message.id)
    {
        return true;
    }
    matches!(
        e.kind,
        ExprKind::Match(_)
            | ExprKind::Arena(_)
            | ExprKind::Block(_)
            | ExprKind::Try { .. }
            | ExprKind::ChainCall { .. }
            | ExprKind::SearchCall { .. }
            | ExprKind::Chain { .. }
            | ExprKind::Binary {
                op: BinOp::And | BinOp::Or,
                ..
            }
    )
}

/// Matches `a.with(b)` and returns both receiver expressions.
fn with_call(e: &Expr) -> Option<(&Expr, &Expr)> {
    match &e.kind {
        ExprKind::MethodCall {
            base, name, args, ..
        } if name == "with" && args.len() == 1 => {
            Some((base, &args[0]))
        }
        _ => None,
    }
}

/// Rollback action registered for empty-value exits.
#[derive(Clone)]
enum Armed {
    /// Explicit rollback block `~{ ... }`.
    Undo {
        block: TreeBlock,
        span: Span,
    },
    /// `push~`: truncate the list back to its saved length.
    Cut {
        base: Expr,
        saved: HashMap<u32, BindingId>,
        flag: BindingId,
        len: BindingId,
        mark: usize,
        at: Span,
        whole: Span,
    },
    /// `put~`: restore the previous entry at the saved slot or remove it.
    Back {
        base: Expr,
        saved: HashMap<u32, BindingId>,
        flag: BindingId,
        index: BindingId,
        old: BindingId,
        old_ty: Option<Ty>,
        at: Span,
        whole: Span,
    },
}

/// Whether an expression type can require a move. Ownership of nominal types
/// is decided by the checker after lowering.
pub(crate) fn can_move(ty: &Ty) -> bool {
    match ty {
        Ty::Optional(inner, faults) => {
            can_move(inner) || faults.types().any(can_move)
        }
        Ty::Data(..) | Ty::Enum(_) | Ty::Fn(_) | Ty::Var(_) | Ty::Str | Ty::List(_)
        | Ty::Map(..) | Ty::Cell(_) | Ty::Ptr(_) | Ty::MutPtr(_) => true,
        _ => false,
    }
}

/// A source place can include an index, even when its evaluation cannot be replayed.
fn source_place(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Name(_) | ExprKind::Unary { op: UnOp::Deref, .. } => true,
        ExprKind::Member { base, .. } | ExprKind::Index { base, .. } => source_place(base),
        _ => false,
    }
}

/// Returns the synthetic binding name used for a given fork expression.
fn fork_name(e: &Expr) -> &'static str {
    match e.kind {
        ExprKind::Match(_) => "match",
        ExprKind::Arena(_) => "arena",
        _ => "branch",
    }
}

/// Collects index expressions along a write path from left to right.
fn index_exprs(a: &AssignStmt) -> Vec<&Expr> {
    a.path
        .iter()
        .filter_map(|step| match step {
            Step::Index(at) => Some(at),
            Step::Field(..) => None,
        })
        .collect()
}

/// Returns the full span of a compound assignment from target to RHS end.
fn compound_span(a: &AssignStmt) -> Span {
    a.whole_span()
}

/// Reports whether `e` is or contains a fork expression.
fn forks(e: &Expr, checked: &LowerMeta<'_>) -> bool {
    if is_fork(e, checked) {
        return true;
    }
    match &e.kind {
        ExprKind::Unary { value, .. } => forks(value, checked),
        ExprKind::Binary { left, right, .. } => {
            forks(left, checked) || forks(right, checked)
        }
        ExprKind::Index { base, at } => {
            forks(base, checked) || forks(at, checked)
        }
        ExprKind::Member { base, .. } => forks(base, checked),
        ExprKind::Ask(inner) => forks(inner, checked),
        ExprKind::Call { args, .. }
        | ExprKind::ListLit(args)
        | ExprKind::Create { args, .. } => {
            args.iter().any(|x| forks(x, checked))
        }
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            forks(base, checked) || args.iter().any(|x| forks(x, checked))
        }
        ExprKind::Range { start, end } => {
            start
                .as_deref()
                .is_some_and(|x| forks(x, checked))
                || end.as_deref().is_some_and(|x| forks(x, checked))
        }
        ExprKind::Str(parts) => parts.iter().any(|p| match p {
            StrPart::Expr(x) => forks(x, checked),
            StrPart::Text(_) | StrPart::Why(_) => false,
        }),
        ExprKind::Fault(inner) => forks(inner, checked),
        ExprKind::StructLit { fields, .. }
        | ExprKind::VariantLit { fields, .. } => {
            fields.iter().any(|f| forks(&f.2, checked))
        }
        _ => false,
    }
}

/// Lowers a single function into a [`Graph`].
pub fn lower(
    f: &Function,
    meta: LowerMeta<'_>,
) -> Result<Graph, Untranslated> {
    lower_body("function", &f.name, &f.body, meta)
}

/// Lowers any callable body (function, method, constructor, or test).
///
/// Method receivers are ordinary bindings and field updates are path writes;
/// `kind` affects only printed output.
pub fn lower_body(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    meta: LowerMeta<'_>,
) -> Result<Graph, Untranslated> {
    lower_body_with_refs(kind, name, body, meta, &|_| false)
}

/// Lowers a body using assignment-target types recorded by the type checker.
pub fn lower_body_with_refs(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    meta: LowerMeta<'_>,
    mut_ref: &dyn Fn(Span) -> bool,
) -> Result<Graph, Untranslated> {
    let mut low = Lower::new(meta, mut_ref, name, None);
    low.start_body(body);
    low.lower_block(body)?;
    low.finish_body(body.span);
    Ok(low.into_graph(kind, name.to_string()))
}

/// Lowers a body while lifting nested functions under `<signature>$<index>`.
///
/// Uses the instantiated signature name (important for generic copies). `binding`
/// identifies the body itself when lifted, allowing direct recursion.
pub fn lower_body_lifted(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    meta: LowerMeta<'_>,
    mut_ref: &dyn Fn(Span) -> bool,
    binding: Option<BindingId>,
) -> Result<(Graph, Vec<Lifted>), Untranslated> {
    let mut low = Lower::new(meta, mut_ref, name, binding);
    low.start_body(body);
    low.lower_block(body)?;
    low.finish_body(body.span);
    let decls = std::mem::take(&mut low.decls);
    Ok((low.into_graph(kind, name.to_string()), decls))
}

/// Lowers a body while populating typed MIR fields and emitting explicit
/// [`Op::WrapMaybe`] / [`Op::EmptyMaybe`] operations.
pub fn lower_body_typed<'a>(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    binding: Option<BindingId>,
    typed: &'a TypedContext<'a>,
) -> Result<(Graph, Vec<Lifted>), Untranslated> {
    let mut low = Lower::new(typed.meta, &|_| false, name, binding);
    low.attach_typed(typed);
    low.start_body(body);
    low.lower_block(body)?;
    low.finish_body(body.span);
    let decls = std::mem::take(&mut low.decls);
    Ok((low.into_graph(kind, name.to_string()), decls))
}

/// A scenario evaluates every `invariant` again after each later step, so the
/// analyses see those reads as well.
fn with_repeated_invariants(body: &TreeBlock) -> TreeBlock {
    let mut repeated = body.clone();
    repeated.statements.clear();
    let mut invariants = Vec::new();
    for s in &body.statements {
        repeated.statements.push(s.clone());
        repeated.statements.extend(invariants.iter().cloned());
        if matches!(s, Stmt::Invariant(_)) {
            invariants.push(s.clone());
        }
    }
    repeated
}

/// Lowers a body into typed MIR and returns extra [`MirMeta`] for semantic analyses.
pub fn lower_body_for_analysis<'a>(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    binding: Option<BindingId>,
    typed: &'a TypedContext<'a>,
) -> Result<(Graph, Vec<Lifted>, MirMeta), Untranslated> {
    let mut low = Lower::new(typed.meta, &|_| false, name, binding);
    low.attach_typed(typed);
    low.mir_meta = Some(MirMeta::default());
    low.requires = Some(Vec::new());
    low.cell_return = kind == "cell handler";
    let repeated;
    let body = if kind == "scenario" {
        repeated = with_repeated_invariants(body);
        &repeated
    } else {
        body
    };
    low.start_body(body);
    if kind == "when" {
        // The block may leave a loop of the enclosing body; that path ends here.
        let outside = low.opened();
        low.loops.push(Loop {
            again: outside,
            after: outside,
            walk: None,
            depth: 0,
            cell_depth: low.cell_frames.len(),
            frame_depth: low.frames.len(),
        });
    }
    low.lower_block(body)?;
    low.finish_body(body.span);
    Ok(low.into_analysis(kind, name))
}

/// Lowers a single top-level scenario statement with typed MIR metadata and
/// no enclosing cell frame, so cells created by the step stay alive until the
/// scenario finishes while nested blocks still close their own cells.
pub fn lower_stmt_typed<'a>(
    kind: &'static str,
    name: &str,
    stmt: &Stmt,
    typed: &'a TypedContext<'a>,
) -> Result<(Graph, Vec<Lifted>), Untranslated> {
    let mut low = Lower::new(typed.meta, &|_| false, name, None);
    low.attach_typed(typed);
    low.start_statements(std::slice::from_ref(stmt));
    low.lower_stmt(stmt)?;
    let decls = std::mem::take(&mut low.decls);
    Ok((low.into_graph(kind, name.to_string()), decls))
}

/// Lowers a scenario step with analysis metadata and no enclosing cell frame.
pub fn lower_stmt_for_analysis<'a>(
    kind: &'static str,
    name: &str,
    stmt: &Stmt,
    typed: &'a TypedContext<'a>,
) -> Result<(Graph, Vec<Lifted>, MirMeta), Untranslated> {
    let mut low = Lower::new(typed.meta, &|_| false, name, None);
    low.attach_typed(typed);
    low.mir_meta = Some(MirMeta::default());
    low.requires = Some(Vec::new());
    low.start_statements(std::slice::from_ref(stmt));
    low.lower_stmt(stmt)?;
    Ok(low.into_analysis(kind, name))
}
