use super::*;

/// Maximum expression evaluation steps budgeted for a single constant.
pub const CONST_BUDGET: u32 = 200_000;

#[derive(Debug, Clone, PartialEq)]
pub enum ConstStop {
    Budget(String),
    Refused(String),
    Fell(String, Fault),
}

/// Evaluates constants in declaration order using the typed MIR-VM.
///
/// Each constant gets its own step budget while sharing the exact same
/// arithmetic and depth rules as normal execution.
pub fn prepare_consts(
    program: &Program,
    checked: &CheckArtifact,
    budget: u32,
) -> Result<ConstValues, ConstStop> {
    crate::vm::prepare_consts(program, checked, budget)
}

/// Returns `true` if `e` is built solely from literals, constants, and operators.
pub(crate) fn fixed(e: &Expr, checked: &CheckArtifact) -> bool {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_) => true,
        ExprKind::Str(parts) => {
            parts.iter().all(|p| matches!(p, StrPart::Text(_)))
        }
        ExprKind::Name(_) => checked
            .resolution
            .use_at(e.span)
            .and_then(|id| checked.resolution.binding(id))
            .is_some_and(|b| b.kind == fortis_tree::BindingKind::Constant),
        ExprKind::Unary { value, .. } => fixed(value, checked),
        ExprKind::Binary { left, right, .. } => {
            fixed(left, checked) && fixed(right, checked)
        }
        _ => false,
    }
}

/// Compatibility helper returning prepared constant values.
pub fn const_values(
    program: &Program,
    budget: u32,
) -> Result<Vec<(String, u32)>, ConstStop> {
    let checked = checked(program);
    prepare_consts(program, &checked, budget)
        .map(|values| values.statistics())
}

pub(crate) fn preparation_fault(
    why: ConstStop,
    out: &mut dyn Output,
) -> Escape {
    match why {
        ConstStop::Budget(name) => {
            out.line(&format!(
                "constant {name}: not done in {CONST_BUDGET} steps"
            ));
            Fault::ConstBudgetExhausted.into()
        }
        ConstStop::Fell(name, why) => {
            out.line(&format!("constant {name}: {}", why.name()));
            why.into()
        }
        ConstStop::Refused(name) => {
            out.line(&format!("constant {name}: failed"));
            Fault::ConstBudgetExhausted.into()
        }
    }
}
