use std::collections::{BTreeMap, HashMap};

use fortis_diagnostics::Span;
use fortis_tree::{BinOp, BindingId, NodeId, NodeTable, PlaceKey, Resolution};

use crate::{BlockId, FnType, Reg, SiteTable, Ty, substituted};

/// Runtime point where a rollback frame may become armed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ArmPoint {
    pub block: BlockId,
    pub frame: NodeId,
    pub span: Span,
}

/// Successful exit (return, break, continue) crossing local rollback frames.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitPoint {
    pub block: BlockId,
    pub frames: Vec<NodeId>,
    pub span: Span,
}

/// Semantic role of a non-synthetic `Instr::Store` in typed MIR.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreRole {
    /// Reassignment or reset (`x = v`, `x~;`).
    Assign,
    /// Declaration or pattern binding inheriting borrowed-mut origins when `inherits` is true.
    Bind { inherits: bool },
    /// Declaration binding inheriting when the binding's type is borrowed-mut.
    BindByType,
}

/// Extra callee metadata for `Op::CallValue`, keeping unerased effect parameters.
#[derive(Debug, Clone)]
pub struct CallValueMeta {
    pub binding: Option<BindingId>,
    pub sig: Option<FnType>,
}

/// Source-level use of a place, before MIR erases the ownership context.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Access {
    Read,
    FinishRead,
    FinishWrite,
    Give,
    ReturnCell,
    Take,
    Capture,
    Letter,
    Walk,
    Search,
    Chain,
    When,
    EnterStep,
    Project,
    Replay,
    /// Compiler-internal read of a rollback base: move analysis must see it,
    /// but it does not borrow the place alongside live aliases.
    Rollback,
    Borrow,
    MutBorrow,
    Update,
    Push,
    Pop,
    Write,
}

/// A source access at an instruction boundary, using the register just evaluated.
#[derive(Debug, Clone)]
pub struct PlaceUse {
    pub value: Reg,
    pub access: Access,
    pub span: Span,
    pub rollback: Option<Span>,
    /// Result type that determines whether a query consumes its receiver.
    pub test: Option<Ty>,
}

/// The evaluation window of one inlined `requires` clause: from its first
/// instruction to its `Op::Require` at `end`.
#[derive(Debug, Clone)]
pub struct RequiresClause {
    pub start: (BlockId, usize),
    pub end: (BlockId, usize),
    pub calls: Vec<NodeId>,
}

/// Extra analysis metadata recorded alongside a typed [`crate::Graph`].
/// Kept outside `Graph` so untyped graphs and Lean 4 proofs stay unchanged.
#[derive(Debug, Clone, Default)]
pub struct MirMeta {
    /// Source types before optional injection and other representation changes.
    pub source_types: BTreeMap<Reg, Ty>,
    /// Merged values whose source construct owns its answer.
    pub owned_answers: std::collections::BTreeSet<Reg>,
    /// Moves performed only on a successful presence edge.
    pub edge_uses: BTreeMap<(u32, u32), PlaceUse>,
    /// Source uses attached to instruction boundaries.
    pub place_uses: BTreeMap<(u32, usize), Vec<PlaceUse>>,
    /// Traversals and step receivers kept live inside a lowered body.
    pub scopes: BTreeMap<(u32, usize), Vec<Reg>>,
    /// Evaluated operands retained until the enclosing operation uses them.
    pub operands: BTreeMap<Reg, Access>,
    /// Bindings introduced for conditions that inspect their input.
    pub looking: std::collections::BTreeSet<BindingId>,
    pub stores: BTreeMap<(u32, usize), StoreRole>,
    pub call_values: BTreeMap<(u32, usize), CallValueMeta>,
    /// Inlined preconditions in declaration order.
    pub requires: Vec<RequiresClause>,
    /// Blocks that end in the short-circuit branch of `&&` or `||`.
    pub logical: BTreeMap<BlockId, BinOp>,
    /// Next operations driven by the nonnegative counter of a lowered for loop.
    pub for_steps: std::collections::BTreeSet<Reg>,
    pub for_counters: std::collections::BTreeSet<BindingId>,
    /// Source of every block that returns from the body.
    pub exits: BTreeMap<BlockId, Span>,
    /// Points where a transactional frame may become armed.
    pub arming: Vec<ArmPoint>,
    /// Success exits crossing transactional frames.
    pub success_exits: Vec<ExitPoint>,
    /// Dynamic entry block of each transactional match frame.
    pub frame_entries: HashMap<NodeId, BlockId>,
}

/// Type-parameter bindings recorded at generic call sites.
///
/// A generic body is checked once with `T` as a placeholder. Native codegen
/// needs concrete types, which are known only at call sites where checking
/// inferred them. Recording them avoids re-inferring and drifting apart.
pub type Instances = NodeTable<(String, Vec<(String, Ty)>)>;

/// Checker tables read while lowering a body.
#[derive(Clone, Copy)]
pub struct LowerMeta<'a> {
    pub resolution: &'a Resolution,
    pub types: &'a NodeTable<Ty>,
    pub injections: &'a NodeTable<Ty>,
    pub sites: &'a SiteTable,
    pub instances: &'a Instances,
    pub undo_old: &'a NodeTable<Ty>,
    pub resets: &'a NodeTable<()>,
    pub peels: &'a NodeTable<usize>,
    pub shown: &'a NodeTable<()>,
    pub lazy_stops: &'a NodeTable<()>,
    pub predicates: &'a NodeTable<bool>,
    pub variant_fields: &'a NodeTable<Vec<String>>,
    pub fault_atoms: &'a NodeTable<Ty>,
    pub passed_faults: &'a NodeTable<NodeId>,
    pub places: &'a NodeTable<PlaceKey>,
    pub place_bases: &'a NodeTable<fortis_tree::Expr>,
    pub never_success: &'a NodeTable<()>,
}

impl<'a> LowerMeta<'a> {
    /// Resolves a generic call's bindings in the caller's type environment.
    pub fn call_bound(&self, id: NodeId, outer: &HashMap<String, Ty>) -> Option<HashMap<String, Ty>> {
        let (_, args) = self.instances.get(id)?;
        Some(args.iter().map(|(name, ty)| (name.clone(), substituted(ty, outer))).collect())
    }

    /// Returns whether the end statement with expression `id` resets a place to empty.
    pub fn is_reset(&self, id: NodeId) -> bool {
        self.resets.contains(id)
    }

    /// Returns how many optional layers are peeled by `Pattern::Typed` with `id`.
    pub fn peel_at(&self, id: NodeId) -> Option<usize> {
        self.peels.get(id).copied()
    }

    /// Returns whether handler frame `id` (`Arm.id`, `Block.id`, or `.or_stop` message `Expr.id`)
    /// exposes the empty cause via `{~}`.
    pub fn shows_reason(&self, id: NodeId) -> bool {
        self.shown.contains(id)
    }

    /// Returns whether `.or_stop` message expression `id` is evaluated lazily.
    pub fn is_lazy_stop(&self, id: NodeId) -> bool {
        self.lazy_stops.contains(id)
    }

    /// Returns whether search predicate argument expression `id` takes `Ref<T>`.
    pub fn predicate_at(&self, id: NodeId) -> Option<bool> {
        self.predicates.get(id).copied()
    }

    /// Returns the field names bound by `Pattern::VariantWith` with `id`.
    pub fn variant_fields(&self, id: NodeId) -> Option<&'a [String]> {
        self.variant_fields.get(id).map(Vec::as_slice)
    }

    /// Returns the fault atom type matched by `Pattern::Fault` with `id`.
    pub fn fault_atom(&self, id: NodeId) -> Option<&'a Ty> {
        self.fault_atoms.get(id)
    }

    /// Returns the arm whose caught fault the `ExprKind::Fault` with `id`
    /// passes on, if any.
    pub fn passed_fault(&self, id: NodeId) -> Option<NodeId> {
        self.passed_faults.get(id).copied()
    }

    /// Canonical place of a reversible mutation call.
    pub fn place_at(&self, id: NodeId) -> Option<&'a PlaceKey> {
        self.places.get(id)
    }

    /// Canonical receiver expression of a reversible mutation call.
    pub fn place_base_at(
        &self,
        id: NodeId,
    ) -> Option<&'a fortis_tree::Expr> {
        self.place_bases.get(id)
    }

    /// Whether a transactional `match` block never completes successfully.
    pub fn never_succeeds(&self, id: NodeId) -> bool {
        self.never_success.contains(id)
    }
}
