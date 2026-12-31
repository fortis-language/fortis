//! Binding identity table shared across type checking,
//! interpretation, and graph analysis.
use std::collections::{BTreeMap, BTreeSet};

use crate::*;
use fortis_diagnostics::Span;

/// One step of a place path, keyed by binding identity rather than raw names.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlaceStep {
    Field(String),
    /// Compile-time index constant, such as `0` or `"key"`.
    ConstIndex(String),
    /// Index by a non-mut binding whose value cannot change.
    ImmutableIndex(BindingId),
    /// Dynamic index expression keyed by its AST node id.
    DynIndex(u32),
}

/// A place addressed by its root binding and path steps.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlaceKey {
    pub root: BindingId,
    pub steps: Vec<PlaceStep>,
}

impl PlaceKey {
    pub fn root(root: BindingId) -> Self {
        PlaceKey { root, steps: Vec::new() }
    }

    pub fn with_step(mut self, step: PlaceStep) -> Self {
        self.steps.push(step);
        self
    }

    /// Whether two places may share storage or its elements.
    ///
    /// One path being a prefix of the other counts, distinct fields and
    /// distinct literal indices are disjoint, and any other index step at the
    /// same position overlaps conservatively.
    pub fn overlaps(&self, other: &Self) -> bool {
        if self.root != other.root {
            return false;
        }
        let n = self.steps.len().min(other.steps.len());
        for i in 0..n {
            match (&self.steps[i], &other.steps[i]) {
                (
                    PlaceStep::Field(a),
                    PlaceStep::Field(b),
                ) if a != b => return false,
                (
                    PlaceStep::ConstIndex(a),
                    PlaceStep::ConstIndex(b),
                ) if a != b => return false,
                _ => {}
            }
        }
        true
    }
}

/// Returns the canonical text of an integer literal by numeric value.
fn normalize_int_text(text: &str) -> String {
    let (neg, body) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    let digits: String = body.chars().filter(|c| *c != '_').collect();
    let trimmed = digits.trim_start_matches('0');
    let norm = if trimmed.is_empty() { "0" } else { trimmed };
    if norm == "0" {
        "0".to_string()
    } else if neg {
        format!("-{norm}")
    } else {
        norm.to_string()
    }
}

/// Returns the canonical text of a decimal literal: `1.0` and `1.00` are equal.
fn normalize_dec_text(text: &str) -> String {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let whole = normalize_int_text(whole);
    let fraction = fraction.replace('_', "");
    match fraction.trim_end_matches('0') {
        "" => whole,
        rest => format!("{whole}.{rest}"),
    }
}

/// Returns the canonical text of a compile-time constant index expression.
pub fn const_index_text(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Int(t) => Some(normalize_int_text(t)),
        ExprKind::Dec(t) => Some(normalize_dec_text(t)),
        ExprKind::Char(c) => Some(c.to_string()),
        ExprKind::Bool(b) => Some(b.to_string()),
        ExprKind::Str(parts)
            if parts
                .iter()
                .all(|p| matches!(p, StrPart::Text(_))) =>
        {
            let mut out = String::from("\"");
            for p in parts {
                if let StrPart::Text(t) = p {
                    out.push_str(t);
                }
            }
            out.push('"');
            Some(out)
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            value,
        } if matches!(value.kind, ExprKind::Int(_)) => {
            let ExprKind::Int(t) = &value.kind else {
                return None;
            };
            Some(normalize_int_text(&format!("-{t}")))
        }
        _ => None,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BindingId(pub u32);

impl BindingId {
    /// Lower bound of the numbers given to names inside `ensures`.
    const PROOF: u32 = 1 << 31;

    /// Whether the name exists only in postconditions.
    pub fn is_proof(self) -> bool {
        self.0 >= Self::PROOF
    }
}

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
    pub is_mut: bool,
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
    /// Names inside `ensures`, which no executable code can mention.
    proof_bindings: Vec<BindingInfo>,
    pub scopes: Vec<ScopeInfo>,
    uses: BTreeMap<Site, BindingId>,
    declarations: BTreeMap<(Site, String), BindingId>,
    block_scopes: BTreeMap<Site, ScopeId>,
    symbols: BTreeSet<Site>,
    functions: BTreeSet<String>,
    /// Function entry preconditions (parameters and `requires ...`
    /// in order), checked at call sites.
    entries: BTreeMap<String, Entry>,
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
    /// Returns whether the call at `call` reaches a function with entry
    /// preconditions rather than a local value of the same name.
    pub fn checks_entry(&self, function: &str, call: Span) -> bool {
        self.guarded(function)
            && self.local_call(function, call).is_none()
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
        let (list, at) = if id.is_proof() {
            (&self.proof_bindings, id.0 - BindingId::PROOF)
        } else {
            (&self.bindings, id.0)
        };
        at.checked_sub(1).and_then(|i| list.get(i as usize))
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
