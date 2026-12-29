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
        (Ty::Optional(inner, _), Value::Opt(value)) => match value {
            crate::Opt::Some(value) => {
                add(1, measure(layout, inner, value)?)
            }
            crate::Opt::Empty(_) => Ok(1),
        },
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
