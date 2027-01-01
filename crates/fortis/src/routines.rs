//! Program bodies: everything that has a control-flow graph.
//!
//! Lifetimes are verified on graphs for every body: functions, constructors,
//! methods, tests, and scenarios. This list is shared by lowering checks and
//! CLI subcommands.
use std::collections::HashMap;

use fortis_check::{CheckArtifact, Ty};
use fortis_diagnostics::{Diagnostic, Sink, codes};
use fortis_tree::{
    Block, BindingId, ExprKind, Function, NodeId, Param, Program, Stmt,
    TestKind,
};

/// One body: its owner, name, parameters, and statements.
pub struct Routine<'a> {
    pub kind: &'static str,
    pub name: String,
    pub params: &'a [Param],
    /// Parameter types of a lifted nested function, which has no entry in the
    /// top-level signature table.
    pub param_tys: Option<&'a [Ty]>,
    /// Result type of a lifted nested function.
    pub result: Option<&'a Ty>,
    /// Declaration binding of a lifted nested function.
    pub binding: Option<BindingId>,
    pub body: &'a Block,
}

/// All program bodies grouped by kind, followed by lifted nested and
/// anonymous functions in lowering order.
pub fn routines<'a>(
    program: &'a Program,
    checked: &'a CheckArtifact,
) -> Vec<Routine<'a>> {
    let mut out = Vec::new();
    for f in &program.functions {
        out.push(Routine {
            kind: "function",
            name: f.name.clone(),
            params: &f.params,
            param_tys: None,
            result: None,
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
                result: None,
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
                result: None,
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
            result: None,
            binding: None,
            body: &t.body,
        });
    }

    let nested = nested_functions(program);
    let top: Vec<(&'static str, String, &Block, Option<BindingId>)> = out
        .iter()
        .map(|r| (r.kind, r.name.clone(), r.body, r.binding))
        .collect();
    let mut lifted = Vec::new();
    for (kind, name, body, binding) in top {
        collect_lifted(
            &mut lifted,
            checked,
            &nested,
            kind,
            &name,
            body,
            binding,
        );
    }
    out.extend(lifted);
    out
}

fn nested_functions(program: &Program) -> HashMap<NodeId, &Function> {
    let mut found = HashMap::new();
    fortis_tree::walk::blocks(program, &mut |block| {
        for s in &block.statements {
            if let Stmt::Fn(f) = s {
                found.insert(f.id, f.as_ref());
            }
        }
    });
    fortis_tree::walk::expressions(program, &mut |e| {
        if let ExprKind::Fn(f) = &e.kind {
            found.insert(f.function.id, &f.function);
        }
    });
    found
}

fn collect_lifted<'a>(
    out: &mut Vec<Routine<'a>>,
    checked: &'a CheckArtifact,
    nested: &HashMap<NodeId, &'a Function>,
    kind: &'static str,
    name: &str,
    body: &'a Block,
    binding: Option<BindingId>,
) {
    let Ok((_, lifted)) = fortis_graph::lower_body_lifted(
        kind,
        name,
        body,
        checked.lower_meta(),
        &|_| false,
        binding,
    ) else {
        return;
    };
    for item in lifted {
        let Some(f) = nested.get(&item.function.id).copied() else {
            continue;
        };
        let (param_tys, result) = match checked.nested.get(f.id) {
            Some((params, result)) => {
                (params.as_slice(), result.as_ref())
            }
            None => (&[][..], None),
        };
        let binding = checked
            .resolution
            .declared_at(f.name_span, &f.name);
        out.push(Routine {
            kind: "function",
            name: item.name.clone(),
            params: &f.params,
            param_tys: Some(param_tys),
            result,
            binding,
            body: &f.body,
        });
        collect_lifted(
            out,
            checked,
            nested,
            "function",
            &item.name,
            &f.body,
            binding,
        );
    }
}

/// Ensure every body lowers to a graph, rejecting bodies whose lifetimes
/// cannot be proven.
pub fn proven(
    program: &Program,
    checked: &fortis_check::CheckArtifact,
    sink: &mut Sink,
) {
    for r in routines(program, checked) {
        let lowered = fortis_graph::lower_body_lifted(
            r.kind,
            &r.name,
            r.body,
            checked.lower_meta(),
            &|_| false,
            r.binding,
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
