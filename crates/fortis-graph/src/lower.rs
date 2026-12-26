use std::collections::HashMap;

use fortis_diagnostics::Span;
use fortis_tree::{BinOp, BindingId, BindingKind, Resolution, UnOp};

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
mod loop_walk;
mod patterns;
mod stmt;
mod undo;

/// Synthetic binding holding an argument across a branch that follows it.
///
/// Owns the value when the argument moves; retains the borrow when it only views.
pub const PARKED: &str = "parked";

/// Synthetic binding tracking cell liveness (`1` alive, `0` closed) across
/// branches where only some paths close the cell explicitly.
const ALIVE: &str = "alive";
const ARMED: &str = "armed";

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
    pub params: &'a [(BindingId, String, fortis_check::Ty)],
    pub result: Option<&'a fortis_check::Ty>,
    pub checked: &'a fortis_check::CheckArtifact,
    pub bound: &'a HashMap<String, fortis_check::Ty>,
}

/// Lowering state for a single function body.
struct Lower<'a> {
    resolution: &'a Resolution,
    mut_ref: &'a dyn Fn(Span) -> bool,
    typed: Option<&'a TypedContext<'a>>,
    site_by_span: HashMap<(u32, u32, u32), u32>,
    params: Vec<(BindingId, String, fortis_check::Ty)>,
    result: Option<fortis_check::Ty>,
    reg_types: Vec<Option<fortis_check::Ty>>,
    binding_types: std::collections::BTreeMap<BindingId, fortis_check::Ty>,
    site_ids: std::collections::BTreeMap<(u32, usize), u32>,
    /// Names of lifted nested-function bodies keyed by declaration binding.
    lifted: HashMap<BindingId, String>,
    /// Prefix used when naming lifted bodies (e.g. `wrap<int>` or enclosing nested
    /// function name).
    base: String,
    /// Next sequence number for lifted nested bodies.
    next_lifted: u32,
    /// Lifted declarations as `(body_name, function_ast, captures)`.
    decls: Vec<(String, Function, Vec<Capture>)>,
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
    in_condition: Vec<Span>,
    /// Maps `(block, instr_index)` to the active stack of `requires` call sites.
    condition_calls: HashMap<(u32, usize), Vec<Span>>,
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
        | Pattern::Typed { .. } => false,
    }
}

/// Reports whether `e` lowers via multiple blocks or forks (such as branches or
/// arenas).
fn is_fork(e: &Expr, r: &Resolution) -> bool {
    if let ExprKind::Call { callee, .. } = &e.kind {
        if r.checks_entry(callee, e.span) {
            return true;
        }
    }
    if let ExprKind::MethodCall { name, args, .. } = &e.kind
        && name == "or_stop"
        && let [message] = &args[..]
        && r.is_lazy_stop(message.span)
    {
        return true;
    }
    matches!(
        e.kind,
        ExprKind::Match(_)
            | ExprKind::Arena(_)
            | ExprKind::Block(_)
            | ExprKind::Maybe { .. }
            | ExprKind::ChainCall { .. }
            | ExprKind::SearchCall { .. }
            | ExprKind::OrReturn { .. }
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
    Undo(TreeBlock),
    /// `push~`: truncate the list back to its saved length.
    Cut {
        base: Expr,
        flag: BindingId,
        len: BindingId,
        mark: usize,
        at: Span,
        whole: Span,
    },
    /// `put~`: restore the previous entry at the saved slot or remove it.
    Back {
        base: Expr,
        flag: BindingId,
        index: BindingId,
        old: BindingId,
        at: Span,
        whole: Span,
    },
}

/// Zero-length span at the boundary of an action where type checking stores the
/// saved value's type.
fn edge(at: Span, end: bool) -> Span {
    let p = if end { at.end } else { at.start };
    Span::new(at.file, p, p)
}

/// Reports whether two expressions refer to the same binding and field path.
fn same_place(resolution: &Resolution, a: &Expr, b: &Expr) -> bool {
    match (fortis_tree::as_place(a), fortis_tree::as_place(b)) {
        (Some((_, x, xs)), Some((_, y, ys))) => {
            resolution.use_at(x).is_some_and(|id| resolution.use_at(y)
            == Some(id))
                && xs.len() == ys.len()
                && xs.iter().zip(&ys).all(|(p, q)| match (p, q) {
                    (Step::Field(f, _), Step::Field(g, _)) => f == g,
                    _ => false,
                })
        }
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
    a.name_span.to(a.value.span)
}

/// Reports whether `e` is or contains a fork expression.
fn forks(e: &Expr, r: &Resolution) -> bool {
    if is_fork(e, r) {
        return true;
    }
    match &e.kind {
        ExprKind::Unary { value, .. } => forks(value, r),
        ExprKind::Binary { left, right, .. } => {
            forks(left, r) || forks(right, r)
        }
        ExprKind::Within { at, list } => forks(at, r) || forks(list,
        r),
        ExprKind::Index { base, at } => forks(base, r) || forks(at, r),
        ExprKind::Member { base, .. } => forks(base, r),
        ExprKind::Ask(inner) => forks(inner, r),
        ExprKind::Call { args, .. }
        | ExprKind::ListLit(args)
        | ExprKind::Create { args, .. } => args.iter().any(|x|
        forks(x, r)),
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            forks(base, r) || args.iter().any(|x| forks(x, r))
        }
        ExprKind::Range { start, end } => {
            forks(start, r) || end.as_deref().is_some_and(|x| forks(x,
            r))
        }
        ExprKind::Str(parts) => parts.iter().any(|p| match p {
            StrPart::Expr(x) => forks(x, r),
            StrPart::Text(_) | StrPart::Why(_) => false,
        }),
        ExprKind::StructLit { fields, .. }
        | ExprKind::VariantLit { fields, .. } => {
            fields.iter().any(|f| forks(&f.2, r))
        }
        _ => false,
    }
}

/// Lowers a single function into a [`Graph`].
pub fn lower(
    f: &Function,
    resolution: &Resolution,
) -> Result<Graph, Untranslated> {
    lower_body("function", &f.name, &f.body, resolution)
}

/// Lowers any callable body (function, method, constructor, or test).
///
/// Method receivers are ordinary bindings and field updates are path writes;
/// `kind` affects only printed output.
pub fn lower_body(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    resolution: &Resolution,
) -> Result<Graph, Untranslated> {
    lower_body_with_refs(kind, name, body, resolution, &|_| false)
}

/// Lowers a body using assignment-target types recorded by the type checker.
pub fn lower_body_with_refs(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    resolution: &Resolution,
    mut_ref: &dyn Fn(Span) -> bool,
) -> Result<Graph, Untranslated> {
    let mut low = Lower::new(resolution, mut_ref, name, None);
    low.lower_block(body)?;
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
    resolution: &Resolution,
    mut_ref: &dyn Fn(Span) -> bool,
    binding: Option<BindingId>,
) -> Result<(Graph, Vec<(String, Function, Vec<Capture>)>),
Untranslated> {
    let mut low = Lower::new(resolution, mut_ref, name, binding);
    low.lower_block(body)?;
    let decls = std::mem::take(&mut low.decls);
    Ok((low.into_graph(kind, name.to_string()), decls))
}

/// Lowers a body while populating typed MIR fields and emitting explicit
/// [`Op::WrapMaybe`] / [`Op::EmptyMaybe`] operations.
pub fn lower_body_typed<'a>(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    resolution: &'a Resolution,
    mut_ref: &'a dyn Fn(Span) -> bool,
    binding: Option<BindingId>,
    typed: &'a TypedContext<'a>,
) -> Result<(Graph, Vec<(String, Function, Vec<Capture>)>),
Untranslated> {
    let mut low = Lower::new(resolution, mut_ref, name, binding);
    low.attach_typed(typed);
    low.lower_block(body)?;
    let decls = std::mem::take(&mut low.decls);
    Ok((low.into_graph(kind, name.to_string()), decls))
}

/// Lowers a single top-level scenario statement with typed MIR metadata and
/// no enclosing cell frame, so cells created by the step stay alive until the
/// scenario finishes while nested blocks still close their own cells.
pub fn lower_stmt_typed<'a>(
    kind: &'static str,
    name: &str,
    stmt: &Stmt,
    resolution: &'a Resolution,
    mut_ref: &'a dyn Fn(Span) -> bool,
    typed: &'a TypedContext<'a>,
) -> Result<(Graph, Vec<(String, Function, Vec<Capture>)>),
Untranslated> {
    let mut low = Lower::new(resolution, mut_ref, name, None);
    low.attach_typed(typed);
    low.lower_stmt(stmt)?;
    let decls = std::mem::take(&mut low.decls);
    Ok((low.into_graph(kind, name.to_string()), decls))
}
