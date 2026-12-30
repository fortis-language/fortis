//! Warns about unproved direct `requires` checks inside `atomic` bodies.
use fortis_diagnostics::{Diagnostic, codes};

use crate::{LintContext, LintWriter};

pub fn unproved_requires(
    ctx: &LintContext<'_>,
    writer: &mut LintWriter<'_>,
) {
    for &span in ctx.facts.unproved_entries() {
        writer.emit(
            Diagnostic::warning(
                codes::W3005,
                "this `requires` check is not proved inside an \
                 atomic body",
                span,
            )
            .with_label("the condition is only checked at run time")
            .with_note(
                "an unmet condition stops the program with R1020, \
                 and a transaction cannot roll it back",
            )
            .with_help(
                "prove the condition before the call, check it in \
                 the body, or move the call out of the transaction",
            ),
        );
    }
}
