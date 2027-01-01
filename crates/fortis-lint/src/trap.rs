//! Detects traps guaranteed by literal syntax alone.
//!
//! Division or remainder by a literal zero traps unconditionally if
//! executed; like `rustc`'s `unconditional_panic`, this rule defaults
//! to an error.
//!
//! Applies only to reachable code and literal zeros (variables that
//! happen to hold zero at runtime are not flagged). Branches under
//! constant-false conditions and the RHS of `false && ...` are
//! skipped.
use fortis_diagnostics::{Diagnostic, Span, codes};
use fortis_tree::{BinOp, Expr, ExprKind, Stmt, UnOp};

use crate::flow;
use crate::walk;
use crate::{LintContext, LintWriter};

pub fn unconditional(
    ctx: &LintContext<'_>,
    writer: &mut LintWriter<'_>,
) {
    let dead = dead_parts(ctx);
    walk::expressions(ctx.program, &mut |e| {
        let ExprKind::Binary { op, right, .. } = &e.kind else {
            return;
        };
        if !matches!(op, BinOp::Div | BinOp::Rem) || !is_zero(right) {
            return;
        }
        if dead.iter().any(|d| within(e.span, *d)) {
            return;
        }
        let what = if *op == BinOp::Div {
            "division"
        } else {
            "remainder"
        };
        writer.emit(
            Diagnostic::warning(
                codes::W3004,
                format!(
                    "this {what} by zero always stops the program"
                ),
                e.span,
            )
            .with_label("the divisor is the literal zero")
            .with_note(
                "at run time it is the trap R1002 DivisionByZero",
            )
            .with_help(
                "divide by a value that can be other than zero",
            ),
        );
    });
}

/// Collects spans that can never execute under constant conditions
/// (matching `W3001`): `if false`, `else` of `if true`, `while false`
/// bodies, and the RHS of `false && ...` or `true || ...`.
fn dead_parts(ctx: &LintContext<'_>) -> Vec<Span> {
    let mut dead = Vec::new();
    walk::blocks(ctx.program, &mut |block| {
        let mut after_exit = false;
        for stmt in &block.statements {
            if after_exit {
                dead_statement(stmt, &mut dead);
            }
            after_exit |= flow::always_exits(stmt);
            match stmt {
                Stmt::If(i) => match &i.cond.kind {
                    ExprKind::Bool(false) => {
                        dead.push(i.then_block.span);
                    }
                    ExprKind::Bool(true) => {
                        if let Some(other) = &i.else_block {
                            dead.push(other.span);
                        }
                    }
                    _ => {}
                },
                Stmt::While(w) => {
                    if let ExprKind::Bool(false) = &w.cond.kind {
                        dead.push(w.body.span);
                    }
                }
                _ => {}
            }
        }
    });
    walk::expressions(ctx.program, &mut |e| {
        let ExprKind::Binary { op, left, right } = &e.kind else {
            return;
        };
        let skipped = matches!(
            (op, &left.kind),
            (BinOp::And, ExprKind::Bool(false))
                | (BinOp::Or, ExprKind::Bool(true))
        );
        if skipped {
            dead.push(right.span);
        }
    });
    dead
}

/// Marks every span covered by a statement that can never execute.
fn dead_statement(stmt: &Stmt, dead: &mut Vec<Span>) {
    match stmt {
        Stmt::If(i) => {
            dead.push(i.cond.span);
            dead.push(i.then_block.span);
            if let Some(other) = &i.else_block {
                dead.push(other.span);
            }
        }
        Stmt::While(w) => {
            dead.push(w.cond.span);
            dead.push(w.body.span);
        }
        Stmt::For(f) => {
            dead.push(f.name_span.to(f.source.span));
            dead.push(f.body.span);
        }
        Stmt::Undo(b) => dead.push(b.span),
        Stmt::Fn(f) => dead.push(f.name_span.to(f.body.span)),
        other => dead.push(other.span()),
    }
}

/// Returns whether `part` lies completely within `whole`.
fn within(part: Span, whole: Span) -> bool {
    part.file == whole.file
        && part.start >= whole.start
        && part.end <= whole.end
}

/// Returns whether `e` is a literal zero (integer, float, or decimal,
/// signed or unsigned).
fn is_zero(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(text)
        | ExprKind::Float(text)
        | ExprKind::Dec(text) => {
            let digits: Vec<char> =
                text.chars().filter(char::is_ascii_digit).collect();
            !digits.is_empty()
                && digits.iter().all(|c| *c == '0')
                && !text.contains(['e', 'E', 'x', 'b', 'o'])
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            value,
        } => is_zero(value),
        _ => false,
    }
}
