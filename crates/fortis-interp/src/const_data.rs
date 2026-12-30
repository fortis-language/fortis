//! Evaluated constants shared between preparation and execution.
use super::{
    Decimal, Depth, IntWidth, Program, Value, show, show_with_depth,
};
use fortis_check::{ConstScalar, ConstScalars};
use fortis_tree::{Field, TypeExpr};
use std::rc::Rc;

#[derive(Debug, Clone, PartialEq)]
pub struct ConstValues {
    pub(crate) entries: Vec<(String, Frozen, u32)>,
}

impl ConstValues {
    pub fn entries(&self) -> &[(String, Frozen, u32)] {
        &self.entries
    }

    pub fn statistics(&self) -> Vec<(String, u32)> {
        self.entries
            .iter()
            .map(|(name, _, steps)| (name.clone(), *steps))
            .collect()
    }

    pub fn shown(&self, name: &str) -> Option<String> {
        self.entries
            .iter()
            .find(|(n, _, _)| n == name)
            .map(|(_, value, _)| show(&value.thaw()))
    }

    /// Formats a constant value as written in a declaration of type `ty`.
    /// Every emptiness carries its cause (including inside fields or nested
    /// layers), rendered with `why` by the caller that owns source text.
    pub fn written(
        &self,
        name: &str,
        ty: Option<&TypeExpr>,
        program: &Program,
        why: &dyn Fn(fortis_trap::Cause) -> String,
    ) -> Option<String> {
        let (_, value, _) =
            self.entries.iter().find(|(n, _, _)| n == name)?;
        Some(value.written(ty, true, Depth::Top, program, why))
    }

    /// Returns the cause if the named constant is empty. Formatting the
    /// site is left to the caller that owns source files.
    pub fn cause(&self, name: &str) -> Option<fortis_trap::Cause> {
        self.entries.iter().find(|(n, _, _)| n == name).and_then(
            |(_, value, _)| match value {
                Frozen::Opt { cause, .. } => *cause,
                _ => None,
            },
        )
    }

    /// A before-run value supported by MIR fact analysis.
    pub fn fact(&self, name: &str) -> Option<fortis_graph::facts::Constant> {
        use fortis_graph::facts::Constant;
        let (_, value, _) = self.entries.iter().find(|(n, _, _)| n == name)?;
        match value {
            Frozen::Int(v, w) => Some(Constant::Int(*v, *w)),
            Frozen::Bool(v) => Some(Constant::Bool(*v)),
            Frozen::Opt { payload: Some(_), .. } => Some(Constant::Present),
            Frozen::Opt { payload: None, .. } => Some(Constant::Empty),
            _ => None,
        }
    }

    pub fn scalars(&self) -> ConstScalars {
        self.entries
            .iter()
            .filter_map(|(name, value, _)| {
                let value = match value {
                    Frozen::Int(n, _) => ConstScalar::Int(*n),
                    Frozen::Resource(n) => ConstScalar::Resource(*n),
                    Frozen::Str(s) => {
                        ConstScalar::TextBytes(s.len() as u64)
                    }
                    _ => return None,
                };
                Some((name.clone(), value))
            })
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Frozen {
    Bool(bool),
    Int(i128, IntWidth),
    Float(f64, u32),
    Dec(Decimal),
    Char(char),
    Str(String),
    Resource(i128),
    /// Optional value: either a payload or an emptiness cause. Exactly one
    /// of the two fields is populated.
    Opt {
        payload: Option<Box<Frozen>>,
        cause: Option<fortis_trap::Cause>,
    },
    Struct {
        type_name: String,
        fields: Vec<(String, Frozen)>,
    },
    Variant {
        enum_name: String,
        variant: String,
        fields: Vec<(String, Frozen)>,
    },
}

impl Frozen {
    pub(crate) fn freeze(
        value: &Value,
        program: &Program,
    ) -> Option<Self> {
        let fields = |fields: &[(String, Value)]| {
            fields
                .iter()
                .map(|(name, value)| {
                    Some((name.clone(), Self::freeze(value, program)?))
                })
                .collect::<Option<Vec<_>>>()
        };
        Some(match value {
            Value::Bool(v) => Self::Bool(*v),
            Value::Int(v, w) => Self::Int(*v, *w),
            Value::Float(v, w) => Self::Float(*v, *w),
            Value::Dec(v) => Self::Dec(*v),
            Value::Char(v) => Self::Char(*v),
            Value::Str(v) => Self::Str(v.as_ref().clone()),
            Value::Resource(v) => Self::Resource(*v),
            Value::Opt(crate::Opt::Some(v)) => Self::Opt {
                payload: Some(Box::new(Self::freeze(v, program)?)),
                cause: None,
            },
            Value::Opt(crate::Opt::Empty(cause)) => Self::Opt {
                payload: None,
                cause: Some(*cause),
            },
            Value::Struct {
                type_name,
                fields: values,
            } => {
                let declaration = program
                    .types
                    .iter()
                    .find(|d| d.name == *type_name)?;
                if declaration.fields.iter().any(|f| f.is_mut) {
                    return None;
                }
                Self::Struct {
                    type_name: type_name.clone(),
                    fields: fields(values)?,
                }
            }
            Value::Variant {
                enum_name,
                variant,
                fields: values,
            } => {
                let declaration = program
                    .enums
                    .iter()
                    .find(|d| d.name == *enum_name)?;
                let variant_decl = declaration
                    .variants
                    .iter()
                    .find(|v| v.name == *variant)?;
                if variant_decl.fields.iter().any(|f| f.is_mut) {
                    return None;
                }
                Self::Variant {
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    fields: fields(values)?,
                }
            }
            _ => return None,
        })
    }

    pub(crate) fn thaw(&self) -> Value {
        let fields = |fields: &[(String, Self)]| {
            fields
                .iter()
                .map(|(name, value)| (name.clone(), value.thaw()))
                .collect()
        };
        match self {
            Self::Bool(v) => Value::Bool(*v),
            Self::Int(v, w) => Value::Int(*v, *w),
            Self::Float(v, w) => Value::Float(*v, *w),
            Self::Dec(v) => Value::Dec(*v),
            Self::Char(v) => Value::Char(*v),
            Self::Str(v) => Value::Str(Rc::new(v.clone())),
            Self::Resource(v) => Value::Resource(*v),
            Self::Opt { payload, cause } => Value::Opt(match payload {
                Some(v) => crate::Opt::Some(Box::new(v.thaw())),
                None => crate::Opt::Empty(
                    cause.expect("an absent constant carries its cause"),
                ),
            }),
            Self::Struct {
                type_name,
                fields: values,
            } => Value::Struct {
                type_name: type_name.clone(),
                fields: fields(values),
            },
            Self::Variant {
                enum_name,
                variant,
                fields: values,
            } => Value::Variant {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                fields: fields(values),
            },
        }
    }

    /// Formats a value under declared type `ty`. `whole` indicates whether
    /// the value sits at a declared position (constant or field), where
    /// `empty` denotes emptiness of the whole type; inner layers have no
    /// declaration and emit typed forms like `empty as ~int`.
    fn written(
        &self,
        ty: Option<&TypeExpr>,
        whole: bool,
        depth: Depth,
        program: &Program,
        why: &dyn Fn(fortis_trap::Cause) -> String,
    ) -> String {
        let fields = |values: &[(String, Self)], declared: &[Field]| {
            let shown: Vec<String> = values
                .iter()
                .map(|(name, value)| {
                    let ty = declared
                        .iter()
                        .find(|f| f.name == *name)
                        .map(|f| &f.ty);
                    let value = value.written(
                        ty,
                        true,
                        Depth::Inside,
                        program,
                        why,
                    );
                    format!("{name} = {value}")
                })
                .collect();
            shown.join(", ")
        };
        match self {
            Self::Opt {
                payload: Some(v), ..
            } => {
                v.written(ty.and_then(TypeExpr::optional_inner), false, depth, program, why)
            }
            Self::Opt { cause, .. } => {
                let cause =
                    cause.expect("an absent constant carries its cause");
                let why = why(cause);
                match ty {
                    Some(ty) if !whole => format!("empty as {ty} \
                                                   ({why})"),
                    _ => format!("empty ({why})"),
                }
            }
            Self::Struct {
                type_name,
                fields: values,
            } => {
                let declared = program
                    .types
                    .iter()
                    .find(|d| d.name == *type_name)
                    .map_or(&[][..], |d| &d.fields[..]);
                let shown = fields(values, declared);
                format!("{type_name} {{ {shown} }}")
            }
            Self::Variant {
                enum_name,
                variant,
                fields: values,
            } if !values.is_empty() => {
                let declared = program
                    .enums
                    .iter()
                    .find(|d| d.name == *enum_name)
                    .and_then(|d| {
                        d.variants.iter().find(|v| v.name == *variant)
                    })
                    .map_or(&[][..], |v| &v.fields[..]);
                let shown = fields(values, declared);
                format!("{enum_name}::{variant} {{ {shown} }}")
            }
            _ => show_with_depth(&self.thaw(), depth),
        }
    }
}
