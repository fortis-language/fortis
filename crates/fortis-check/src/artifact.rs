use super::*;

use fortis_graph::ensures::Contracts;

/// Complete result of checking: name resolution and expression types.
///
/// Built once and shared by execution, constant evaluation, cost analysis,
/// ownership checking, and codegen so every pass agrees on a single check.
#[derive(Debug, Clone, Default)]
pub struct CheckArtifact {
    pub resolution: Resolution,
    pub types: Types,
    /// Sites where a value is wrapped into `~T` by one layer: value `NodeId`
    /// mapped to the target optional type.
    pub injections: Types,
    /// Sites where emptiness or traps can occur. Each site's index is its row
    /// here, shared identically by the interpreter and native codegen.
    pub sites: SiteTable,
    /// Substituted type parameters at generic function calls, constructors,
    /// and methods on generic types: call `NodeId` mapped to callee name and
    /// `(param, type)` pairs in declaration order.
    pub instances: Instances,
    /// Signatures of nested functions (parameters and return type) keyed by `Function.id`.
    /// Their module-level symbol names are assigned during lifting.
    pub nested: NodeTable<(Vec<Ty>, Option<Ty>)>,
    /// Previous optional value types (`~V`) for reversible `put~` calls, keyed by call `NodeId`.
    pub undo_old: NodeTable<Ty>,
    /// End statements (`place~;`) that reset a mutable `~T` place to empty,
    /// keyed by the discarded `Expr.id`.
    pub resets: NodeTable<()>,
    /// Number of outer optional layers peeled by a `v as T` pattern,
    /// keyed by `Pattern::Typed.id`.
    pub peels: NodeTable<usize>,
    /// Handler frames (`Arm.id`, `Block.id`, or `.or_stop` message `Expr.id`)
    /// where `{~}` displays the active failure reason.
    pub shown: NodeTable<()>,
    /// `.or_stop` calls with computed messages, keyed by the message `Expr.id`.
    pub lazy_stops: NodeTable<()>,
    /// Search predicates passed by name, keyed by `SearchHead::Arg`'s `Expr.id`:
    /// `true` if the predicate takes `Ref<T>`, `false` if it takes a value.
    pub predicates: NodeTable<bool>,
    /// Field names bound by `Pattern::VariantWith`, keyed by `Pattern::VariantWith.id`.
    pub variant_fields: NodeTable<Vec<String>>,
    /// Fault atom type of each `Pattern::Fault`, keyed by its pattern id.
    pub fault_atoms: NodeTable<Ty>,
    /// `ExprKind::Fault` nodes that pass on a caught fault, mapped to the
    /// arm where it was caught.
    pub passed_faults: NodeTable<NodeId>,
    /// Canonical places of reversible mutations, keyed by call `NodeId`.
    pub places: NodeTable<PlaceKey>,
    /// Canonical receiver expressions of reversible mutations, keyed by call
    /// `NodeId`, resolved through `MutRef` aliases and pattern bindings.
    pub place_bases: NodeTable<Expr>,
    /// Transactional `match` blocks that never complete successfully, keyed by
    /// the first block's `NodeId`.
    pub never_success: NodeTable<()>,
    /// Postconditions written in the program, by function name.
    pub ensures: Contracts,
    /// Postconditions proved on every exit. Only these inform a caller.
    pub contracts: Contracts,
    /// Direct calls in `atomic` bodies whose `requires` condition is not
    /// proved statically, reported by `W3005`.
    pub unproved_entries: Vec<Span>,
}

impl CheckArtifact {
    /// Borrows the semantic tables needed for MIR lowering.
    pub fn lower_meta(&self) -> fortis_graph::LowerMeta<'_> {
        fortis_graph::LowerMeta {
            resolution: &self.resolution,
            types: &self.types,
            injections: &self.injections,
            sites: &self.sites,
            instances: &self.instances,
            undo_old: &self.undo_old,
            resets: &self.resets,
            peels: &self.peels,
            shown: &self.shown,
            lazy_stops: &self.lazy_stops,
            predicates: &self.predicates,
            variant_fields: &self.variant_fields,
            fault_atoms: &self.fault_atoms,
            passed_faults: &self.passed_faults,
            places: &self.places,
            place_bases: &self.place_bases,
            never_success: &self.never_success,
        }
    }

    /// Resolves a generic call's bindings in the caller's type environment.
    pub fn call_bound(&self, id: NodeId, outer: &HashMap<String, Ty>) -> Option<HashMap<String, Ty>> {
        self.lower_meta().call_bound(id, outer)
    }

    /// Composes the type environments of inlined preconditions, from caller to callee.
    pub fn condition_bound(&self, chain: &[NodeId], outer: &HashMap<String, Ty>) -> Option<HashMap<String, Ty>> {
        let mut local = None;
        for &id in chain {
            if let Some(bound) = self.call_bound(id, local.as_ref().unwrap_or(outer)) {
                local = Some(bound);
            }
        }
        local
    }

    /// Returns whether the end statement with expression `id` resets a place to empty.
    pub fn is_reset(&self, id: NodeId) -> bool {
        self.lower_meta().is_reset(id)
    }

    /// Returns how many optional layers are peeled by `Pattern::Typed` with `id`.
    pub fn peel_at(&self, id: NodeId) -> Option<usize> {
        self.lower_meta().peel_at(id)
    }

    /// Returns whether handler frame `id` (`Arm.id`, `Block.id`, or `.or_stop` message `Expr.id`)
    /// exposes the empty cause via `{~}`.
    pub fn shows_reason(&self, id: NodeId) -> bool {
        self.lower_meta().shows_reason(id)
    }

    /// Returns whether `.or_stop` message expression `id` is evaluated lazily.
    pub fn is_lazy_stop(&self, id: NodeId) -> bool {
        self.lower_meta().is_lazy_stop(id)
    }

    /// Returns whether search predicate argument expression `id` takes `Ref<T>`.
    pub fn predicate_at(&self, id: NodeId) -> Option<bool> {
        self.lower_meta().predicate_at(id)
    }

    /// Returns the field names bound by `Pattern::VariantWith` with `id`.
    pub fn variant_fields(&self, id: NodeId) -> Option<&[String]> {
        self.lower_meta().variant_fields(id)
    }
}

/// Side notes collected during the checker walk.
#[derive(Debug, Clone, Default)]
pub struct Notes {
    /// `.or_stop` calls with computed messages, evaluated only on the empty path.
    pub lazy_stops: NodeTable<()>,
    /// Handler frame IDs (`Arm.id`, `Block.id`, `.or_stop` message `Expr.id`)
    /// where `{~}` displays the active failure reason.
    pub shown: NodeTable<()>,
    /// Patterns `v as T` inside `~...` matches: `Pattern::Typed.id` and the number
    /// of outer layers peeled.
    pub peels: NodeTable<usize>,
    pub injections: Types,
    pub sites: SiteTable,
    pub instances: Instances,
    /// Effect parameter `(E)` substitutions on call edges, keyed by call span.
    pub subst: HashMap<(u32, u32, u32), EffectSubst>,
    /// Reset statements `place~;` that write emptiness into a mutable optional place,
    /// keyed by the discarded `Expr.id`.
    pub resets: NodeTable<()>,
    /// Struct-literal fields written without a value (`next~`), mapped to their
    /// descriptive owner label (e.g. `next` on `Node`).
    pub unset: BTreeMap<(u32, u32, u32), String>,
    /// Search predicates passed by name: `Expr.id` and whether it takes `Ref<T>`.
    pub predicates: NodeTable<bool>,
    /// Field names bound by `Pattern::VariantWith`, keyed by `Pattern::VariantWith.id`.
    pub variant_fields: NodeTable<Vec<String>>,
    /// Fault atom type matched by each `Pattern::Fault`, by pattern id.
    pub fault_atoms: NodeTable<Ty>,
    /// `ExprKind::Fault` nodes that pass on a caught fault, mapped to the arm
    /// where it was caught.
    pub passed_faults: NodeTable<NodeId>,
    /// Canonical places of reversible mutations, keyed by call `NodeId`.
    pub places: NodeTable<PlaceKey>,
    /// Canonical receiver expressions of reversible mutations, keyed by the
    /// call `NodeId`, resolved through aliases and pattern bindings.
    pub place_bases: NodeTable<Expr>,
    /// Transactional `match` blocks that never complete successfully, keyed by
    /// the first block's `NodeId`.
    pub never_success: NodeTable<()>,
    /// Signatures of nested functions keyed by `Function.id`.
    pub nested: NodeTable<(Vec<Ty>, Option<Ty>)>,
    /// Previous optional value types (`~V`) for reversible `put~` calls, keyed by call `NodeId`.
    pub undo_old: NodeTable<Ty>,
    /// Normalized postconditions by function name.
    pub ensures: Contracts,
    /// Test hook lowering the named fault type limit of `E9014`.
    pub fault_limit: Option<usize>,
    /// Call sites inside protected `atomic` match blocks, keyed by handler key.
    pub atomic_calls: BTreeMap<String, Vec<Span>>,
    /// Writes to `state` that a fault of an `atomic` handler undoes, and the
    /// compensation blocks of that handler, keyed by handler key.
    pub atomic_undone: BTreeMap<String, Undone>,
}

/// Parts of an `atomic` handler whose writes need no further undo.
#[derive(Debug, Clone, Default)]
pub struct Undone {
    /// Spans of the writes themselves.
    pub writes: Vec<Span>,
    /// Top-level `~{ ... }` blocks.
    pub blocks: Vec<Block>,
    /// First blocks of transactional `match` expressions.
    pub matched: Vec<Span>,
    /// Compensations inside those first blocks.
    pub undos: Vec<Span>,
    /// Writes to `state` already judged by the shape of the code.
    pub judged: Vec<Span>,
}
