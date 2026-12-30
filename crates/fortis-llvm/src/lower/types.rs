//! Machine representation of language types: scalars in registers, everything
//! else in packed memory.

use std::collections::BTreeMap;

use fortis_graph::Ty;
use fortis_tree::{Program, TypeKind};

use super::fun::unit;
use crate::Error;
use crate::layout::{self, Builder, Shape, VariantCase};
use crate::writer::{LlvmTy, Value};

/// A value at hand: nothing, one register, or the address of packed bytes.
#[derive(Clone, Debug)]
pub(super) enum Val {
    One(Value),
    Mem(Value),
}

impl Val {
    pub fn none() -> Self {
        Self::One(unit())
    }
}

#[derive(Clone, Debug)]
pub(super) struct Field {
    pub name: String,
    pub ty: Ty,
    pub offset: u64,
    /// Recursive `~T` stored behind a pointer.
    pub boxed: bool,
}

#[derive(Clone, Debug)]
pub(super) struct Case {
    pub name: String,
    pub fields: Vec<Field>,
}

pub(super) struct Types<'a> {
    pub program: &'a Program,
    builder: Builder<'a>,
    owning: BTreeMap<String, bool>,
}

impl<'a> Types<'a> {
    pub fn new(program: &'a Program) -> Self {
        Self { program, builder: Builder::new(program), owning: BTreeMap::new() }
    }

    /// Whether the record is the state of a cell.
    pub fn is_state(&self, name: &str) -> bool {
        self.program.types.iter().any(|t| t.name == name && t.kind == TypeKind::Cell)
    }

    pub fn size(&mut self, ty: &Ty) -> Result<u32, Error> {
        let kind = self.builder.kind(ty)?;
        layout::kind_size(kind, &self.builder.shapes)
    }

    /// Bytes from one element to the next; `Unit` elements still take a step.
    pub fn stride(&mut self, ty: &Ty) -> Result<u32, Error> {
        Ok(self.size(ty)?.max(1))
    }

    /// Register type of a scalar, or `None` for values that live in memory.
    pub fn scalar(&mut self, ty: &Ty) -> Result<Option<LlvmTy>, Error> {
        self.size(ty)?;
        Ok(Some(match ty {
            Ty::Int(w) => LlvmTy::Int(w.bits),
            Ty::Char => LlvmTy::Int(32),
            Ty::Resource | Ty::Cause | Ty::Cell(_) | Ty::Addr(_) => LlvmTy::Int(64),
            Ty::Float(32) => LlvmTy::F32,
            Ty::Float(_) => LlvmTy::F64,
            Ty::Bool => LlvmTy::Int(1),
            Ty::Unit => LlvmTy::Void,
            Ty::Str | Ty::Arena | Ty::Ref(_) | Ty::MutRef(_) | Ty::Ptr(_) | Ty::MutPtr(_) => LlvmTy::Ptr,
            _ if self.handle(ty) => LlvmTy::Ptr,
            _ => return Ok(None),
        }))
    }

    /// Values reached through one owning pointer. A cell is an address, and MIR
    /// closes it with `drain`.
    pub fn handle(&self, ty: &Ty) -> bool {
        !matches!(ty, Ty::Resource | Ty::Cell(_)) && self.builder.layout.handle(ty)
    }

    fn placed(&self, owner: &Ty, declared: Vec<(String, Ty)>, case: &VariantCase) -> Result<Vec<Field>, Error> {
        let shape = Shape::record(&case.name, case.fields.clone());
        let offsets = layout::offsets(&shape, &self.builder.shapes)?;
        Ok(declared.into_iter().zip(offsets).map(|((name, ty), offset)| {
            let boxed = self.builder.layout.is_boxed_field(owner, &ty);
            Field { name, ty, offset, boxed }
        }).collect())
    }

    /// Fields of a record in declaration order.
    pub fn fields(&mut self, ty: &Ty) -> Result<Vec<Field>, Error> {
        self.size(ty)?;
        let fields = self.builder.layout.field_types(ty)
            .ok_or_else(|| Error::new(format!("no fields in {}", ty.name())))?;
        let kinds = fields.iter().map(|(_, f)| {
            if self.builder.layout.is_boxed_field(ty, f) { Ok(layout::Kind::Handle) } else { self.builder.kind(f) }
        }).collect::<Result<Vec<_>, _>>()?;
        let case = VariantCase { name: ty.name(), fields: kinds, ..Default::default() };
        self.placed(ty, fields, &case)
    }

    pub fn field(&mut self, ty: &Ty, name: &str) -> Result<Field, Error> {
        self.fields(ty)?.into_iter().find(|f| f.name == name)
            .ok_or_else(|| Error::new(format!("no field {name} in {}", ty.name())))
    }

    /// Variants in tag order; offsets are measured from the start of the value.
    pub fn cases(&mut self, ty: &Ty) -> Result<Vec<Case>, Error> {
        let Ty::Enum(name) = ty else {
            return Err(Error::new(format!("{} is not an enum", ty.name())));
        };
        self.size(ty)?;
        let shape = self.builder.shapes.iter().find(|s| s.name == *name && !s.variants.is_empty()).cloned();
        let Some(shape) = shape else {
            return Ok(Vec::new());
        };
        let tag = u64::from(layout::tag_bytes(&shape));
        shape.variants.iter().map(|case| {
            let declared = self.builder.layout.variant_types(name, &case.name)
                .ok_or_else(|| Error::new(format!("no variant {name}::{}", case.name)))?;
            let mut fields = self.placed(ty, declared, case)?;
            fields.iter_mut().for_each(|f| f.offset += tag);
            Ok(Case { name: case.name.clone(), fields })
        }).collect()
    }

    /// Integer type of the variant tag, absent when there is a single variant.
    pub fn tag(&mut self, ty: &Ty) -> Result<Option<LlvmTy>, Error> {
        let layout::Kind::Variant(id) = self.builder.kind(ty)? else {
            return Err(Error::new(format!("{} is not an enum", ty.name())));
        };
        let bytes = layout::tag_bytes(&self.builder.shapes[id as usize]);
        Ok((bytes > 0).then_some(LlvmTy::Int(8 * bytes as u32)))
    }

    /// Whether dropping a value of this type releases memory.
    pub fn owns(&mut self, ty: &Ty) -> Result<bool, Error> {
        Ok(match ty {
            Ty::Str | Ty::List(_) | Ty::Map(..) | Ty::Fn(_) => true,
            Ty::Optional(inner, faults) => {
                let mut found = self.owns(inner)?;
                for ty in faults.types() {
                    found |= self.owns(ty)?;
                }
                found
            }
            Ty::Data(..) | Ty::Enum(_) => {
                if self.handle(ty) {
                    return Ok(true);
                }
                let key = ty.name();
                if let Some(&known) = self.owning.get(&key) {
                    return Ok(known);
                }
                let fields = if matches!(ty, Ty::Enum(_)) {
                    self.cases(ty)?.into_iter().flat_map(|c| c.fields).collect()
                } else {
                    self.fields(ty)?
                };
                let mut found = false;
                for field in fields {
                    found |= field.boxed || self.owns(&field.ty)?;
                }
                self.owning.insert(key, found);
                found
            }
            _ => false,
        })
    }
}

/// The type behind any number of references.
pub(super) fn plain(ty: &Ty) -> &Ty {
    match ty {
        Ty::Ref(inner) | Ty::MutRef(inner) => plain(inner),
        _ => ty,
    }
}

/// Named fault atom of `ty` whose specialization key is `key`.
pub(super) fn fault_atom(ty: &Ty, key: &str) -> Option<Ty> {
    let Ty::Optional(_, faults) = plain(ty) else {
        return None;
    };
    faults.types().find(|atom| atom.key() == key).cloned()
}
