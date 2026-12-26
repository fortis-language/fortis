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
    /// Function entry preconditions (parameters and `requires(...)`
    /// in order), checked at call sites.
    entries: BTreeMap<String, Entry>,
    /// Call sites whose preconditions are statically proven true and
    /// require no runtime check.
    settled: BTreeSet<Span>,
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
        self.guarded(function)
            && !self.settled.contains(&call)
            && self.local_call(function, call).is_none()
    }
    /// Marks a call site whose precondition is statically proven.
    pub fn mark_settled(&mut self, at: Span) {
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
