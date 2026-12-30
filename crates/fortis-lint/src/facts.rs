//! Read-only view of the check artifact for lint rules needing type
//! information.
//!
//! Rules consume the existing type-check result instead of rerunning
//! the checker, exposing only each expression's outer type.
use std::collections::HashMap;

use fortis_check::{CheckArtifact, Ty};
use fortis_diagnostics::Span;
use fortis_tree::{NodeId, Program};

pub struct Facts<'a> {
    artifact: &'a CheckArtifact,
    span_types: HashMap<(u32, u32, u32), Ty>,
}

impl<'a> Facts<'a> {
    pub fn new(artifact: &'a CheckArtifact, program: &Program) -> Facts<'a> {
        let span_types = fortis_check::types_by_span(program, &artifact.types);
        Facts { artifact, span_types }
    }

    /// Returns the outer type of a node by `NodeId` in O(1).
    pub fn ty_id(&self, id: NodeId) -> Option<&Ty> {
        self.artifact.types.get(id)
    }

    /// Returns the outer type of an expression, or `None` if not
    /// recorded by checking.
    pub fn ty(&self, span: Span) -> Option<&Ty> {
        self.span_types
            .get(&(span.file, span.start, span.end))
    }

    /// Returns whether the expression has an optional (`~T`) type.
    pub fn is_absence(&self, span: Span) -> bool {
        matches!(self.ty(span), Some(Ty::Optional(..)))
    }

    /// Returns whether the end statement with expression `id` resets a place to empty.
    pub fn is_reset(&self, id: NodeId) -> bool {
        self.artifact.is_reset(id)
    }

    /// Returns whether search predicate argument expression `id` takes `Ref<T>`.
    pub fn predicate_at(&self, id: NodeId) -> Option<bool> {
        self.artifact.predicate_at(id)
    }

    /// Spans of unproved direct `requires` checks in `atomic` bodies.
    pub fn unproved_entries(&self) -> &[Span] {
        &self.artifact.unproved_entries
    }
}
