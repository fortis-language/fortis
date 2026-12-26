//! Program bodies: everything that has a control-flow graph.
//!
//! Lifetimes are verified on graphs for every body: functions, constructors,
//! methods, tests, and scenarios. This list is shared by lowering checks and
//! CLI subcommands.
use fortis_check::Ty;
use fortis_diagnostics::{Diagnostic, Sink, codes};
use fortis_tree::{Block, BindingId, Param, Program, TestKind};

/// One body: its owner, name, parameters, and statements.
pub struct Routine<'a> {
    pub kind: &'static str,
    pub name: String,
    pub params: &'a [Param],
    /// Parameter types of a lifted nested function, which has no entry in the
    /// top-level signature table.
    pub param_tys: Option<&'a [Ty]>,
    /// Declaration binding of a lifted nested function.
    pub binding: Option<BindingId>,
    pub body: &'a Block,
}

/// All program bodies in source order grouped by kind.
pub fn routines(program: &Program) -> Vec<Routine<'_>> {
    let mut out = Vec::new();
    for f in &program.functions {
        out.push(Routine {
            kind: "function",
            name: f.name.clone(),
            params: &f.params,
            param_tys: None,
            binding: None,
            body: &f.body,
        });
    }
    for t in &program.types {
        if let Some(make) = &t.make {
            out.push(Routine {
                kind: "constructor",
                name: t.name.clone(),
                params: &make.params,
                param_tys: None,
                binding: None,
                body: &make.body,
            });
        }
        for m in &t.methods {
            out.push(Routine {
                kind: "method",
                name: format!("{}.{}", t.name, m.name),
                params: &m.params,
                param_tys: None,
                binding: None,
                body: &m.body,
            });
        }
    }
    for t in &program.tests {
        let kind = match t.kind {
            TestKind::Test => "test",
            TestKind::Scenario => "scenario",
        };
        out.push(Routine {
            kind,
            name: t.name.clone(),
            params: &[],
            param_tys: None,
            binding: None,
            body: &t.body,
        });
    }
    out
}

/// Ensure every body lowers to a graph, rejecting bodies whose lifetimes
/// cannot be proven.
pub fn proven(
    program: &Program,
    checked: &fortis_check::CheckArtifact,
    sink: &mut Sink,
) {
    for r in routines(program) {
        let lowered = fortis_graph::lower_body(
            r.kind, &r.name, r.body, checked.lower_meta(),
        );
        if let Err(fortis_graph::Untranslated(at)) = lowered {
            sink.push(
                Diagnostic::error(
                    codes::E5021,
                    format!(
                        "`{}` has no graph: its lifetimes are not \
                         proven",
                        r.name
                    ),
                    at,
                )
                .with_note(
                    "the translation does not know this form, and an \
                     unproven lifetime is refused",
                ),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use fortis_diagnostics::{SourceFile, codes};

    use super::*;

    #[test]
    fn a_body_without_a_graph_is_refused() {
        let file = SourceFile::new(0, "проба", "main() { break; }");
        let mut sink = Sink::new();
        let tokens =
            fortis_lexer::Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        let checked = fortis_check::check_artifact(&program, &mut Sink::new());
        proven(&program, &checked, &mut sink);
        let said: Vec<_> =
            sink.diagnostics().iter().map(|d| d.code).collect();
        assert_eq!(said, vec![codes::E5021]);
    }
}
