//! Reports `io::debug` uses left in a program.
use std::collections::BTreeMap;

use fortis_diagnostics::{Diagnostic, FileId, Span, codes};
use fortis_tree::ExprKind;

use crate::{LintContext, LintWriter};

/// One warning per file at the first `std::io::debug` use.
pub fn left(ctx: &LintContext<'_>, writer: &mut LintWriter<'_>) {
    let mut calls: BTreeMap<FileId, (Span, usize)> = BTreeMap::new();
    crate::walk::expressions(ctx.program, &mut |e| {
        let debug = match &e.kind {
            ExprKind::Call { callee, .. } => callee == "std::io::debug",
            ExprKind::Name(name) => name == "std::io::debug",
            _ => false,
        };
        if !debug {
            return;
        }
        let entry = calls
            .entry(e.span.file)
            .or_insert((e.span, 0));
        if e.span.start < entry.0.start {
            entry.0 = e.span;
        }
        entry.1 += 1;
    });
    for (_, (first, count)) in calls {
        let said = if count > 1 {
            format!(
                "`io::debug` is still called here ({count} calls)"
            )
        } else {
            "`io::debug` is still called here".to_string()
        };
        writer.emit(
            Diagnostic::warning(codes::W1005, said, first).with_help(
                "remove the call, or write a message with \
                 `io::print_error` or `std::log`",
            ),
        );
    }
}

#[cfg(test)]
mod tests {
    use fortis_diagnostics::{Diagnostic, Severity, SourceFile, codes};
    use fortis_lexer::Lexer;

    fn warnings(src: &str, name: &str) -> Vec<Diagnostic> {
        let file = SourceFile::new(0, name, src);
        let mut sink = fortis_diagnostics::Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        let checked =
            fortis_check::check_artifact(&program, &mut sink);
        let mut out = fortis_diagnostics::Sink::new();
        crate::run(
            &program,
            &checked.resolution,
            &checked,
            &[file],
            &crate::Settings::default(),
            &mut out,
        );
        out.diagnostics()
            .iter()
            .filter(|d| d.code == codes::W1005)
            .cloned()
            .collect()
    }

    #[test]
    fn one_warning_names_the_first_call_and_counts_the_rest() {
        let src = "main() {\n    \
                   std::io::debug(\"a\");\n    \
                   std::io::debug(\"b\");\n}\n";
        let said = warnings(src, "main.ft");
        assert_eq!(said.len(), 1);
        assert_eq!(said[0].severity, Severity::Warning);
        assert_eq!(
            said[0].message,
            "`io::debug` is still called here (2 calls)"
        );
        assert_eq!(
            said[0].span().map(|s| s.start),
            Some(src.find("std::io::debug").unwrap() as u32)
        );
        assert_eq!(
            said[0].help,
            ["remove the call, or write a message with \
              `io::print_error` or `std::log`"]
        );
    }
}
