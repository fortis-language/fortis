//! Binding identity table shared across type checking,
//! interpretation, and graph analysis.
use std::collections::{BTreeMap, BTreeSet};

use crate::*;
use fortis_diagnostics::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BindingId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScopeId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindingKind {
    Constant,
    Parameter,
    Local,
    Iteration,
    PatternBinding,
    Arena,
    Receiver,
    /// Inline block parameter (`v` in `.then { |v| ... }`).
    BlockParam,
    /// Nested function binding, visible inside its body for recursion.
    Function,
    /// Captured outer binding: read-only snapshot of an enclosing
    /// value.
    Capture,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingInfo {
    pub id: BindingId,
    pub name: String,
    pub span: Span,
    pub scope: ScopeId,
    pub kind: BindingKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopeInfo {
    pub id: ScopeId,
    pub parent: Option<ScopeId>,
    pub span: Span,
}

type Site = (u32, u32, u32);
fn site(span: Span) -> Site {
    (span.file, span.start, span.end)
}

#[derive(Debug, Clone, Default)]
pub struct Resolution {
    pub bindings: Vec<BindingInfo>,
    pub scopes: Vec<ScopeInfo>,
    uses: BTreeMap<Site, BindingId>,
    declarations: BTreeMap<(Site, String), BindingId>,
    block_scopes: BTreeMap<Site, ScopeId>,
    symbols: BTreeSet<Site>,
    functions: BTreeSet<String>,
    /// End statements (`place~;`) that reset a mutable `~T` place to
    /// empty (as decided by type checking); other ends release the
    /// value.
    resets: BTreeSet<Site>,
    /// Number of outer optional layers peeled by a `v as T` pattern,
    /// keyed by the pattern type's span and recorded by the checker.
    peels: BTreeMap<Site, usize>,
    /// Function entry preconditions (parameters and `requires(...)`
    /// in order), checked at call sites.
    entries: BTreeMap<String, Entry>,
    /// Call sites whose preconditions are statically proven true and
    /// require no runtime check.
    settled: BTreeSet<Site>,
    /// Match arms where `{~}` exposes the absence cause, requiring
    /// lowering to re-read the empty value.
    shown: BTreeSet<Site>,
    /// `.or_stop` calls with a lazy message evaluated only if the trap
    /// fires.
    lazy_stops: BTreeSet<Site>,
    /// Named search predicates keyed by the function name span in
    /// `find(pred)`: `true` if the predicate takes `Ref<T>`, `false`
    /// if it takes a value.
    predicates: BTreeMap<Site, bool>,
    /// Variant field names for `Pattern::VariantWith`, keyed by the
    /// variant name span.
    variant_fields: BTreeMap<Site, Vec<String>>,
    /// Local `Cell<C>` owners closed at block exit.
    pub(crate) cell_owners: BTreeSet<BindingId>,
    /// Local `~Cell<C>` owners closed at block exit when present.
    pub(crate) optional_cell_owners: BTreeSet<BindingId>,
}

/// Function entry preconditions checked by callers before invoking the
/// function.
#[derive(Debug, Clone)]
pub struct Entry {
    pub params: Vec<(String, Span)>,
    pub conditions: Vec<Expr>,
}

impl Resolution {
    /// Returns whether the function has entry preconditions.
    pub fn guarded(&self, function: &str) -> bool {
        self.entries.contains_key(function)
    }
    pub fn entry(&self, function: &str) -> Option<&Entry> {
        self.entries.get(function)
    }
    pub(crate) fn note_entry(&mut self, function: &str, entry: Entry) {
        self.entries.insert(function.to_string(), entry);
    }
    /// Returns whether the call at `call` must check entry
    /// preconditions at runtime.
    pub fn checks_entry(&self, function: &str, call: Span) -> bool {
        self.guarded(function) && !self.settled.contains(&site(call))
    }
    /// Returns whether the match arm exposes the empty cause via `{~}`.
    pub fn shows_reason(&self, arm: Span) -> bool {
        self.shown.contains(&site(arm))
    }
    pub fn mark_shown(&mut self, at: (u32, u32, u32)) {
        self.shown.insert(at);
    }
    /// Returns whether this `.or_stop` message is evaluated lazily on
    /// stop, keyed by the message span.
    pub fn is_lazy_stop(&self, at: Span) -> bool {
        self.lazy_stops.contains(&site(at))
    }
    pub fn mark_lazy_stop(&mut self, at: (u32, u32, u32)) {
        self.lazy_stops.insert(at);
    }
    /// Marks a call site whose precondition is statically proven.
    pub fn mark_settled(&mut self, at: (u32, u32, u32)) {
        self.settled.insert(at);
    }
    pub fn use_at(&self, span: Span) -> Option<BindingId> {
        self.uses.get(&site(span)).copied()
    }
    pub fn declared_at(
        &self,
        span: Span,
        name: &str,
    ) -> Option<BindingId> {
        self.declarations
            .get(&(site(span), name.to_owned()))
            .copied()
    }
    pub fn binding(&self, id: BindingId) -> Option<&BindingInfo> {
        id.0.checked_sub(1)
            .and_then(|i| self.bindings.get(i as usize))
    }
    pub fn scope_at(&self, span: Span) -> Option<ScopeId> {
        self.block_scopes.get(&site(span)).copied()
    }
    pub fn local_call(&self, name: &str, span: Span) -> Option<Expr> {
        let callee = Expr::call_head(name, span);
        let id = self.use_at(callee.span)?;
        (self.binding(id)?.kind != BindingKind::Constant).then_some(callee)
    }

    pub fn function_name(&self, name: &str, span: Span) -> bool {
        self.use_at(span).is_none() && self.functions.contains(name)
    }

    pub fn is_symbol_at(&self, span: Span) -> bool {
        self.symbols.contains(&site(span))
    }
    /// Returns whether the binding owns a `Cell<C>`.
    pub fn is_cell_owner(&self, id: BindingId) -> bool {
        self.cell_owners.contains(&id)
    }
    /// Returns whether the binding holds an optional `~Cell<C>` owner.
    pub fn is_optional_cell_owner(&self, id: BindingId) -> bool {
        self.optional_cell_owners.contains(&id)
    }
    /// Returns whether the end statement at `span` resets a place to
    /// empty.
    pub fn is_reset(&self, span: Span) -> bool {
        self.resets.contains(&site(span))
    }
    /// Marks an end statement that resets a place to empty.
    pub fn mark_reset(&mut self, at: (u32, u32, u32)) {
        self.resets.insert(at);
    }
    /// Returns how many optional layers are peeled by the pattern type
    /// at `span`.
    pub fn peel_at(&self, span: Span) -> Option<usize> {
        self.peels.get(&site(span)).copied()
    }
    /// Records how many optional layers are peeled by the pattern at
    /// `at`.
    pub fn mark_peel(&mut self, at: (u32, u32, u32), layers: usize) {
        self.peels.insert(at, layers);
    }
    pub fn mark_predicate(
        &mut self,
        at: (u32, u32, u32),
        takes_ref: bool,
    ) {
        self.predicates.insert(at, takes_ref);
    }
    pub fn predicate_at(&self, span: Span) -> Option<bool> {
        self.predicates.get(&site(span)).copied()
    }
    pub fn predicates(&self) -> &BTreeMap<(u32, u32, u32), bool> {
        &self.predicates
    }
    pub fn mark_variant_fields(
        &mut self,
        at: (u32, u32, u32),
        fields: Vec<String>,
    ) {
        self.variant_fields.insert(at, fields);
    }
    pub fn variant_fields(&self, span: Span) -> Option<&[String]> {
        self.variant_fields.get(&site(span)).map(Vec::as_slice)
    }
    /// Returns all reset-end spans for the interpreter.
    pub fn resets(&self) -> &BTreeSet<(u32, u32, u32)> {
        &self.resets
    }
    pub fn scope_contains(
        &self,
        outer: ScopeId,
        mut inner: ScopeId,
    ) -> bool {
        loop {
            if outer == inner {
                return true;
            }
            let Some(parent) = self
                .scopes
                .get(inner.0 as usize)
                .and_then(|s| s.parent)
            else {
                return false;
            };
            inner = parent;
        }
    }
}

impl Resolution {
    pub fn resolve(program: &Program) -> Self {
        walk::resolve(program)
    }
}

#[path = "resolution_walk.rs"]
mod walk;
#[path = "resolution_writes.rs"]
mod writes;
pub use writes::writes_binding;

impl Resolution {
    /// Counts how many times `id` is referenced across the program.
    /// Zero indicates an unused binding.
    pub fn uses_of(&self, id: BindingId) -> usize {
        self.uses.values().filter(|&&used| used == id).count()
    }
}

impl Resolution {
    /// Returns whether anything inside `span` reads binding `id`.
    pub fn reads_within(&self, span: Span, id: BindingId) -> bool {
        let (file, start, end) = site(span);
        self.uses
            .range((file, start, start)..=(file, end, end))
            .any(|(at, used)| *used == id && at.2 <= end)
    }
}

impl Resolution {
    /// Returns the furthest textually occurring reference to `id`,
    /// defining the end of a non-branching borrow lifetime.
    pub fn last_use(&self, id: BindingId) -> Option<Span> {
        self.uses_at(id).into_iter().max_by_key(|at| at.end)
    }

    /// Returns all references to `id` in source order.
    ///
    /// Needed where control flow branches, because a later textual
    /// reference in `else` is unreachable from the `then` branch.
    pub fn uses_at(&self, id: BindingId) -> Vec<Span> {
        let mut out: Vec<Span> = self
            .uses
            .iter()
            .filter(|(_, used)| **used == id)
            .map(|((file, start, end), _)| Span {
                file: *file,
                start: *start,
                end: *end,
            })
            .collect();
        out.sort_by_key(|s| s.start);
        out
    }
}
