//! Context provided to each lint rule: AST, binding resolution,
//! inferred types, and program source files.
use fortis_diagnostics::SourceFile;
use fortis_tree::{Program, Resolution};

use crate::Facts;

pub struct LintContext<'a> {
    pub program: &'a Program,
    pub resolution: &'a Resolution,
    /// Expression types from the completed check artifact.
    pub facts: &'a Facts<'a>,
    /// Source files used to locate modules referenced by `use`.
    pub files: &'a [SourceFile],
}
