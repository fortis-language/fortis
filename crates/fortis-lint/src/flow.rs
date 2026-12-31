//! Detects unreachable statements.
use fortis_diagnostics::{Diagnostic, codes};
use fortis_tree::{ExprKind, Stmt};

use crate::walk;
use crate::{LintContext, LintWriter};

/// Whether execution cannot continue to the next statement of a block.
pub(crate) fn always_exits(stmt: &Stmt) -> bool {
    match stmt {
        Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_) => true,
        Stmt::Assert(e) => matches!(&e.kind, ExprKind::Bool(false)),
        _ => false,
    }
}

pub fn unreachable(
    ctx: &LintContext<'_>,
    writer: &mut LintWriter<'_>,
) {
    walk::blocks(ctx.program, &mut |block| {
        let mut after_exit = false;
        for stmt in &block.statements {
            if after_exit {
                writer.emit(
                    Diagnostic::warning(
                        codes::W2001,
                        "unreachable statement",
                        stmt.span(),
                    )
                    .with_help(
                        "remove this statement or move it before the \
                         exit",
                    ),
                );
            }
            after_exit |= always_exits(stmt);
        }
    });
}
