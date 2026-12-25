//! Read-only view of the check artifact for lint rules needing type
//! information.
//!
//! Rules consume the existing type-check result instead of rerunning
//! the checker, exposing only each expression's outer type.
use fortis_check::{CheckArtifact, Ty};
use fortis_diagnostics::Span;

pub struct Facts<'a> {
    artifact: &'a CheckArtifact,
}

impl<'a> Facts<'a> {
    pub fn new(artifact: &'a CheckArtifact) -> Facts<'a> {
        Facts { artifact }
    }

    /// Returns the outer type of an expression, or `None` if not
    /// recorded by checking.
    pub fn ty(&self, span: Span) -> Option<&Ty> {
        self.artifact
            .types
            .get(&(span.file, span.start, span.end))
    }

    /// Returns whether the expression has an optional (`~T`) type.
    pub fn is_absence(&self, span: Span) -> bool {
        matches!(self.ty(span), Some(Ty::Optional(_)))
    }
}
