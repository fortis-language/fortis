//! Execution reuses the size model and types from type checking so there
//! is only a single source of truth.
use fortis_check::{Layout, Size, Ty};

use crate::{Fault, Outcome, Value};

pub(crate) fn cost_with_layout(
    layout: &Layout,
    ty: &Ty,
    value: &Value,
) -> Outcome<i128> {
    Ok(measure(layout, ty, value)?.max(1))
}

fn add(left: i128, right: i128) -> Outcome<i128> {
    left.checked_add(right)
        .ok_or_else(|| Fault::ArenaExhausted.into())
}

fn measure(layout: &Layout, ty: &Ty, value: &Value) -> Outcome<i128> {
    match layout.size_of(ty) {
        Size::Fixed(bytes) => return Ok(i128::from(bytes)),
        Size::Unknown => return Err(Fault::ArenaSizeUnknown.into()),
        Size::Dynamic => {}
    }
    match (ty, value) {
        (Ty::Str, Value::Str(text)) => Ok(text.len() as i128),
        (Ty::Optional(inner, faults), Value::Opt(value)) => {
            if faults.is_unnamed_only() {
                match value {
                    crate::Opt::Some(value) => {
                        add(1, measure(layout, inner, value)?)
                    }
                    crate::Opt::Empty(_)
                    | crate::Opt::Fault { .. } => Ok(1),
                }
            } else {
                match value {
                    crate::Opt::Some(value) => {
                        add(9, measure(layout, inner, value)?)
                    }
                    crate::Opt::Fault {
                        fault, value, ..
                    } => {
                        let atom = faults
                            .types()
                            .find(|t| t.key() == fault.as_ref());
                        match atom {
                            Some(atom) => {
                                add(9, measure(layout, atom, value)?)
                            }
                            None => Ok(9),
                        }
                    }
                    crate::Opt::Empty(_) => Ok(9),
                }
            }
        }
        (Ty::Data(_, _), Value::Struct { fields, .. }) => {
            let types = layout
                .field_types(ty)
                .ok_or(Fault::ArenaSizeUnknown)?;
            field_cost(layout, &types, fields)
        }
        (
            Ty::Enum(name),
            Value::Variant {
                variant, fields, ..
            },
        ) => {
            let types = layout
                .variant_types(name, variant)
                .ok_or(Fault::ArenaSizeUnknown)?;
            field_cost(layout, &types, fields)
        }
        (
            Ty::Span(_) | Ty::MutSpan(_),
            Value::Span {
                store, from, len, ..
            },
        ) => {
            let store = store.borrow();
            let end =
                from.checked_add(*len).ok_or(Fault::ArenaExhausted)?;
            let costs = store
                .costs
                .get(*from..end)
                .ok_or(Fault::EscapedArena)?;
            costs.iter().try_fold(0, |sum, cost| add(sum, *cost))
        }
        _ => Err(Fault::ArenaSizeUnknown.into()),
    }
}

fn field_cost(
    layout: &Layout,
    types: &[(String, Ty)],
    fields: &[(String, Value)],
) -> Outcome<i128> {
    let mut total = 0;
    for (name, ty) in types {
        let (_, value) = fields
            .iter()
            .find(|(field, _)| field == name)
            .ok_or(Fault::ArenaSizeUnknown)?;
        total = add(total, measure(layout, ty, value)?)?;
    }
    Ok(total)
}

pub(crate) fn zero(ty: &Ty) -> Outcome<Value> {
    Ok(match ty {
        Ty::Int(width) => Value::Int(0, *width),
        Ty::Float(bits) => Value::Float(0.0, *bits),
        Ty::Decimal => Value::Dec(crate::Decimal::from_int(0)),
        Ty::Resource => Value::Resource(0),
        _ => return Err(Fault::ArenaSizeUnknown.into()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use fortis_check::{FaultAtom, Faults, Layout};
    use fortis_diagnostics::{Sink, SourceFile};
    use fortis_lexer::Lexer;
    use fortis_trap::{Cause, Reason, UNPLACED};

    #[test]
    fn named_optional_cost_includes_the_cause_slot() {
        let file = SourceFile::new(0, "arena", "struct Short { s as string; }");
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        let layout = Layout::new(&program);
        let short = Ty::Data("Short".into(), Vec::new());
        let ty = Ty::Optional(
            Box::new(Ty::Str),
            Faults::from_atoms([FaultAtom::Type(short)]),
        );
        let cause = Cause::new(Reason::LetGo, UNPLACED).unwrap();
        let fault = Value::Opt(crate::Opt::Fault {
            fault: std::rc::Rc::from("Short"),
            value: Box::new(Value::Struct {
                type_name: "Short".into(),
                fields: vec![(
                    "s".into(),
                    Value::Str(std::rc::Rc::new("abc".into())),
                )],
            }),
            cause: cause.clone(),
        });
        assert_eq!(cost_with_layout(&layout, &ty, &fault).unwrap(), 12);
        let some = Value::Opt(crate::Opt::Some(Box::new(Value::Str(
            std::rc::Rc::new("xy".into()),
        ))));
        assert_eq!(cost_with_layout(&layout, &ty, &some).unwrap(), 11);
        let empty = Value::Opt(crate::Opt::Empty(cause));
        assert_eq!(cost_with_layout(&layout, &ty, &empty).unwrap(), 9);
    }
}
