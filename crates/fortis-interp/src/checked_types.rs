//! Expression types supplied by type checking for interpreter execution.
//!
//! The AST does not carry types; reusing the type-checker output avoids
//! duplicating inference logic. The table arrives in the check artifact
//! and stays bound to the current thread for the duration of a run.
use std::cell::{Cell, RefCell};

use crate::fast_hash::FastMap;
use fortis_check::{CheckArtifact, SiteTable, Ty, Types};
use fortis_diagnostics::Span;
use fortis_trap::Reason;

/// Expression types, single-layer `~` injections, and emptiness sites.
struct Table {
    types: FastMap<(u32, u32, u32), Ty>,
    injections: FastMap<(u32, u32, u32), Ty>,
    sites: SiteTable,
    resets: std::collections::BTreeSet<(u32, u32, u32)>,
    predicates: std::collections::BTreeMap<(u32, u32, u32), bool>,
}

thread_local! {
    static CURRENT: RefCell<Option<Table>> =
        const { RefCell::new(None) };
    /// Whether this run contains any `~` injections, allowing the fast path
    /// to skip table lookups on every expression.
    static INJECTS: Cell<bool> = const { Cell::new(false) };
}

/// Guards the active table for a run and restores the previous one on
/// drop so nested runs (tests, constant evaluation) do not clobber each other.
pub(crate) struct Guard(Option<Table>, bool);

impl Drop for Guard {
    fn drop(&mut self) {
        CURRENT.with(|current| {
            *current.borrow_mut() = self.0.take();
        });
        INJECTS.with(|i| i.set(self.1));
    }
}

pub(crate) fn enter(checked: &CheckArtifact) -> Guard {
    let table = Table {
        types: fast(&checked.types),
        injections: fast(&checked.injections),
        sites: checked.sites.clone(),
        resets: checked.resolution.resets().clone(),
        predicates: checked.resolution.predicates().clone(),
    };
    let some = !checked.injections.is_empty();
    let had = INJECTS.with(|i| i.replace(some));
    let old = CURRENT.with(|c| c.borrow_mut().replace(table));
    Guard(old, had)
}

fn fast(types: &Types) -> FastMap<(u32, u32, u32), Ty> {
    types.iter().map(|(k, v)| (*k, v.clone())).collect()
}

/// Returns `true` if `place~;` at `span` writes emptiness into the place.
pub(crate) fn is_reset(span: Span) -> bool {
    CURRENT.with(|current| {
        current.borrow().as_ref().is_some_and(|table| {
            table.resets.contains(&(span.file, span.start, span.end))
        })
    })
}

/// Looks up the site index for an expression span and emptiness reason.
pub(crate) fn site(span: Span, reason: Reason) -> Option<u32> {
    CURRENT.with(|current| {
        current.borrow().as_ref()?.sites.index_of(span, reason)
    })
}

/// Formats a cause string using the source-aware site table.
pub(crate) fn shown(cause: fortis_trap::Cause) -> String {
    CURRENT.with(|current| match current.borrow().as_ref() {
        Some(table) => table.sites.show(cause),
        None => SiteTable::default().show(cause),
    })
}

/// Returns `true` if this expression is wrapped into `~T` by one layer.
pub(crate) fn injected(span: Span) -> bool {
    if !INJECTS.with(Cell::get) {
        return false;
    }
    CURRENT.with(|current| {
        current.borrow().as_ref().is_some_and(|table| {
            table
                .injections
                .contains_key(&(span.file, span.start, span.end))
        })
    })
}

/// Returns the checked type recorded for `span`, if any.
pub(crate) fn of(span: Span) -> Option<Ty> {
    CURRENT.with(|current| {
        let current = current.borrow();
        current
            .as_ref()?
            .types
            .get(&(span.file, span.start, span.end))
            .cloned()
    })
}

pub(crate) fn predicate(span: Span) -> Option<bool> {
    CURRENT.with(|current| {
        current
            .borrow()
            .as_ref()?
            .predicates
            .get(&(span.file, span.start, span.end))
            .copied()
    })
}
