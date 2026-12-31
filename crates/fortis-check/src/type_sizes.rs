//! Declared sizes in bytes, shared by checking and execution.
//!
//! This is a language-level layout model without platform alignment or object
//! headers. A decimal occupies 16 bytes for the mantissa plus 4 bytes for the
//! scale; a resource occupies 8 bytes. Lists, maps, references, and cells
//! occupy an 8-byte indirect handle (excluding pointed-to storage). Enums
//! take the largest variant payload plus a tag sized by variant count.
//! Optionals add a 1-byte presence tag. This model leaves zero-sized slots as
//! zero (the arena applies its own minimum of 1 byte separately).

use std::cell::RefCell;
use std::collections::HashMap;

use fortis_diagnostics::Sink;
use fortis_tree::{Program, TypeExpr, TypeKind};

use crate::{Checker, Ty, TypeInfo, Walk, bind_of, grown};

/// Known byte count, value-dependent size, or unknown.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Size {
    Fixed(u64),
    Dynamic,
    Unknown,
}

impl Size {
    fn add(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Dynamic, _) | (_, Self::Dynamic) => Self::Dynamic,
            (Self::Fixed(a), Self::Fixed(b)) => a
                .checked_add(b)
                .map(Self::Fixed)
                .unwrap_or(Self::Unknown),
        }
    }

    fn max(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Dynamic, _) | (_, Self::Dynamic) => Self::Dynamic,
            (Self::Fixed(a), Self::Fixed(b)) => Self::Fixed(a.max(b)),
        }
    }
}

/// Snapshot of program declarations with a memo cache per resolved type.
pub struct Layout {
    enums: HashMap<String, Vec<String>>,
    types: HashMap<String, TypeInfo>,
    fields: HashMap<String, Fields>,
    variants: HashMap<String, HashMap<String, Fields>>,
    cache: RefCell<HashMap<String, Size>>,
}

type Fields = Vec<(String, Option<Ty>)>;

impl Layout {
    pub fn new(program: &Program) -> Self {
        let mut sink = Sink::new();
        let enums = crate::collect_enums(program, &mut sink);
        let types = crate::collect_types(program, &enums, &mut sink);
        let fields = program
            .types
            .iter()
            .map(|decl| {
                let generics: Vec<String> = decl
                    .generics
                    .iter()
                    .map(|(name, _)| name.clone())
                    .collect();
                let fields = decl
                    .fields
                    .iter()
                    .map(|field| {
                        let ty = crate::resolve_in(
                            &field.ty, &enums, &types, &generics, &[],
                        );
                        (field.name.clone(), ty)
                    })
                    .collect();
                (decl.name.clone(), fields)
            })
            .collect();
        let variants = program
            .enums
            .iter()
            .map(|decl| {
                let variants = decl
                    .variants
                    .iter()
                    .map(|variant| {
                        let fields = variant
                            .fields
                            .iter()
                            .map(|field| {
                                let ty = crate::resolve_ty(
                                    &field.ty, &enums, &types,
                                );
                                (field.name.clone(), ty)
                            })
                            .collect();
                        (variant.name.clone(), fields)
                    })
                    .collect();
                (decl.name.clone(), variants)
            })
            .collect();
        Self {
            enums,
            types,
            fields,
            variants,
            cache: RefCell::new(HashMap::new()),
        }
    }

    /// Resolves a canonical type string.
    pub fn resolve(&self, name: &str) -> Option<Ty> {
        self.resolve_expr(&fortis_tree::parse_canonical(name)?)
    }

    pub fn resolve_expr(&self, ty: &TypeExpr) -> Option<Ty> {
        crate::resolve_ty(ty, &self.enums, &self.types)
    }

    pub fn size_of(&self, ty: &Ty) -> Size {
        self.measure(ty, &mut Vec::new(), false)
    }

    /// Packed slot size in bytes: strings and other handles occupy 8 bytes, and
    /// `~T` occupies `1 + max(inner, 8)`, matching the machine layout.
    pub(crate) fn slot_size(&self, ty: &Ty) -> Option<u64> {
        match self.measure(ty, &mut Vec::new(), true) {
            Size::Fixed(n) => Some(n),
            _ => None,
        }
    }

    /// Minimum bytes occupied by any value of `ty`.
    ///
    /// Fixed sizes return themselves. Variable-sized optionals such as `~string`
    /// occupy at least the 1-byte presence tag, matching what both executors
    /// charge when allocating an empty `~string` in an arena.
    pub fn least(&self, ty: &Ty) -> Option<u64> {
        match self.size_of(ty) {
            Size::Fixed(n) => Some(n),
            Size::Dynamic if matches!(ty, Ty::Optional(..)) => Some(1),
            _ => None,
        }
    }

    /// Declared fields with generic type arguments substituted.
    pub fn field_types(&self, ty: &Ty) -> Option<Vec<(String, Ty)>> {
        let (name, args) = match ty {
            Ty::Data(name, args) => (name.as_str(), args.as_slice()),
            Ty::Cell(name) => (name.as_str(), &[][..]),
            _ => return None,
        };
        let info = self.types.get(name)?;
        if info.generics.len() != args.len() {
            return None;
        }
        let bound = crate::bind_of(&info.generics, args);
        Self::resolved_fields(self.fields.get(name)?, &bound)
    }

    /// Declared fields of a type by name, with generic parameters left as
    /// type variables.
    pub fn declared_fields(&self, name: &str) -> Option<Vec<(String, Ty)>> {
        self.types.get(name)?;
        Self::resolved_fields(self.fields.get(name)?, &HashMap::new())
    }

    /// Declared payload types for the selected enum variant.
    pub fn variant_types(
        &self,
        enum_name: &str,
        variant_name: &str,
    ) -> Option<Vec<(String, Ty)>> {
        let fields =
            self.variants.get(enum_name)?.get(variant_name)?;
        Self::resolved_fields(fields, &HashMap::new())
    }

    /// Resolves a field or a qualified variant field for typed MIR.
    pub fn program_field_type(program: &Program, base: &Ty, name: &str) -> Option<Ty> {
        let layout = Self::new(program);
        let (fields, lookup_name) =
            if let Some((variant, field_name)) = name.split_once('.') {
                let enum_name = match base {
                    Ty::Enum(n) | Ty::Data(n, _) => n,
                    _ => return None,
                };
                (layout.variant_types(enum_name, variant)?, field_name)
            } else {
                (layout.field_types(base)?, name)
            };
        fields.into_iter().find(|(n, _)| n == lookup_name).map(|(_, ty)| ty)
    }

    fn resolved_fields(
        fields: &Fields,
        bound: &HashMap<String, Ty>,
    ) -> Option<Vec<(String, Ty)>> {
        fields
            .iter()
            .map(|(name, ty)| {
                Some((
                    name.clone(),
                    Checker::substitute(ty.as_ref()?, bound),
                ))
            })
            .collect()
    }

    fn measure(
        &self,
        ty: &Ty,
        active: &mut Vec<Ty>,
        slot: bool,
    ) -> Size {
        // `Ty::key` reads the same for a type variable and a type of its name.
        let key = format!("{ty:?}");
        if !slot
            && let Some(size) = self.cache.borrow().get(&key).copied()
        {
            return size;
        }
        if active.iter().any(|previous| grown(previous, ty)) {
            return Size::Unknown;
        }
        active.push(ty.clone());
        let size = self.uncached(ty, active, slot);
        active.pop();
        if !slot {
            self.cache.borrow_mut().insert(key, size);
        }
        size
    }

    fn uncached(
        &self,
        ty: &Ty,
        active: &mut Vec<Ty>,
        slot: bool,
    ) -> Size {
        match ty {
            Ty::Bool => Size::Fixed(1),
            Ty::Int(width) => {
                if matches!(width.bits, 8 | 16 | 32 | 64)
                    || width.bits == 128 && width.signed
                {
                    Size::Fixed(u64::from(width.bits / 8))
                } else {
                    Size::Unknown
                }
            }
            Ty::Float(bits) if matches!(bits, 32 | 64) => {
                Size::Fixed(u64::from(bits / 8))
            }
            Ty::Float(_) => Size::Unknown,
            Ty::Decimal => Size::Fixed(20),
            Ty::Char => Size::Fixed(4),
            Ty::Resource | Ty::Cause => Size::Fixed(8),
            Ty::List(_)
            | Ty::Map(_, _, _)
            | Ty::Cell(_)
            | Ty::Addr(_)
            | Ty::Ref(_)
            | Ty::MutRef(_)
            | Ty::Ptr(_)
            | Ty::MutPtr(_) => Size::Fixed(8),
            Ty::Fn(_) => Size::Fixed(2 * 8),
            Ty::Str if slot => Size::Fixed(8),
            Ty::Span(_) | Ty::MutSpan(_) if slot => Size::Fixed(24),
            Ty::Range(_) if slot => Size::Fixed(17),
            Ty::Str | Ty::Span(_) | Ty::MutSpan(_) => Size::Dynamic,
            Ty::Optional(_, faults) if !faults.is_unnamed_only() => {
                let inner = match ty {
                    Ty::Optional(inner, _) => inner,
                    _ => unreachable!("matched optional above"),
                };
                let mut slot_size = self
                    .measure(inner, active, slot)
                    .max(Size::Fixed(8));
                for atom in faults.types() {
                    let cost = self
                        .measure(atom, active, slot)
                        .add(Size::Fixed(8));
                    slot_size = slot_size.max(cost);
                }
                slot_size.add(Size::Fixed(1))
            }
            Ty::Optional(inner, _) => {
                match self.measure(inner, active, slot) {
                    Size::Fixed(n) => {
                        Size::Fixed(n.max(8)).add(Size::Fixed(1))
                    }
                    other => other.add(Size::Fixed(1)),
                }
            }
            Ty::Enum(name) => self.enum_size(name, active, slot),
            Ty::Data(name, args) => {
                self.data_size(name, args, active, slot)
            }
            Ty::Unit => Size::Fixed(0),
            Ty::Range(_) | Ty::Arena | Ty::Var(_) => {
                Size::Unknown
            }
        }
    }

    fn data_size(
        &self,
        name: &str,
        args: &[Ty],
        active: &mut Vec<Ty>,
        slot: bool,
    ) -> Size {
        let Some(info) = self.types.get(name) else {
            return Size::Unknown;
        };
        if info.generics.len() != args.len() {
            return Size::Unknown;
        }
        if matches!(info.kind, TypeKind::Entity | TypeKind::Cell) {
            return Size::Fixed(8);
        }
        let Some(fields) = self.fields.get(name) else {
            return Size::Unknown;
        };
        let bound = crate::bind_of(&info.generics, args);
        self.field_sum(fields, &bound, active, slot)
    }

    /// Enum size: largest variant payload plus the variant tag (`tag_bytes`).
    ///
    /// Optionals follow the same pattern: a 1-byte presence flag precedes the
    /// payload; the failure cause is not stored in this slot.
    fn enum_size(
        &self,
        name: &str,
        active: &mut Vec<Ty>,
        slot: bool,
    ) -> Size {
        let Some(variants) = self.variants.get(name) else {
            return Size::Unknown;
        };
        let data =
            variants.values().fold(Size::Fixed(0), |size, fields| {
                let cost = self.field_sum(
                    fields,
                    &HashMap::new(),
                    active,
                    slot,
                );
                size.max(cost)
            });
        data.add(Size::Fixed(tag_bytes(variants.len())))
    }

    fn field_sum(
        &self,
        fields: &Fields,
        bound: &HashMap<String, Ty>,
        active: &mut Vec<Ty>,
        slot: bool,
    ) -> Size {
        fields.iter().fold(Size::Fixed(0), |size, (_, field)| {
            let cost = field.as_ref().map_or(Size::Unknown, |ty| {
                let ty = Checker::substitute(ty, bound);
                self.measure(&ty, active, slot)
            });
            size.add(cost)
        })
    }

    /// Returns whether a value is completely inline, with no separate heap storage
    /// (strings, lists, maps, or entities) inside.
    ///
    /// `.copy()` copies only inline values; deep copies would hide unbounded work
    /// and shallow copies would alias owned storage. Nested heap values must be
    /// copied explicitly piece by piece.
    pub(crate) fn inline(&self, ty: &Ty, seen: &mut Walk) -> bool {
        match ty {
            Ty::Fn(sig) => sig.has("no_capture"),
            Ty::Str | Ty::List(_) | Ty::Map(_, _, _) | Ty::Var(_) => false,
            Ty::Arena | Ty::Span(_) | Ty::MutSpan(_) | Ty::Cell(_) => {
                false
            }
            Ty::Optional(inner, faults) => {
                self.inline(inner, seen)
                    && faults.types().all(|t| self.inline(t, seen))
            }
            Ty::Data(name, args) => {
                let Some(info) = self.types.get(name) else {
                    return false;
                };
                if info.kind == TypeKind::Entity {
                    return false;
                }
                if info.kind != TypeKind::Struct {
                    return true;
                }
                if seen.met(ty) || seen.repeats(ty) {
                    return seen.finished(ty);
                }
                seen.enter(ty);
                let bound = bind_of(&info.generics, args);
                let all = info.fields.iter().all(|(_, f, _)| {
                    self.inline(&Checker::substitute(f, &bound), seen)
                });
                seen.leave();
                all
            }
            Ty::Enum(name) => {
                if seen.met(ty) {
                    return seen.finished(ty);
                }
                seen.enter(ty);
                let all = self
                    .variants
                    .get(name)
                    .into_iter()
                    .flat_map(|variants| variants.values())
                    .flatten()
                    .all(|(_, f)| {
                        f.as_ref().is_some_and(|t| self.inline(t, seen))
                    });
                seen.leave();
                all
            }
            _ => true,
        }
    }

    /// Parameter and return types of a constructor.
    pub fn constructor_types(
        &self,
        name: &str,
    ) -> Option<(Vec<Ty>, Ty)> {
        let info = self.types.get(name)?;
        let params = info.make.as_ref()?.clone();
        let own =
            info.generics.iter().map(|g| Ty::Var(g.clone())).collect();
        let target = Ty::Data(name.to_string(), own);
        let result = if info.make_leaves {
            Ty::optional(target)
        } else {
            target
        };
        Some((params, result))
    }

    /// Parameter and return types of a method (receiver comes first).
    pub fn method_types(
        &self,
        type_name: &str,
        method_name: &str,
    ) -> Option<(Vec<Ty>, Option<Ty>)> {
        let info = self.types.get(type_name)?;
        let sig = info.methods.get(method_name)?;
        let own =
            info.generics.iter().map(|g| Ty::Var(g.clone())).collect();
        let mut params = vec![Ty::Data(type_name.to_string(), own)];
        params.extend(sig.params.clone());
        Some((params, sig.result.clone()))
    }
}

/// Tag width in bytes for an enum with `variants` variants.
///
/// A single-variant enum needs no tag (0 bytes). Up to 256 variants fit in 1
/// byte, up to 65,536 in 2 bytes, and more in 4 bytes.
pub fn tag_bytes(variants: usize) -> u64 {
    match variants {
        0 | 1 => 0,
        2..=256 => 1,
        257..=65_536 => 2,
        _ => 4,
    }
}

/// Field layout entry: field name, byte offset from the start, and size.
///
/// Field names are returned for inspection only and are not stored in the
/// runtime object; offsets follow the same size model as `size_of`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Place {
    pub field: String,
    pub at: u64,
    pub size: Size,
}

impl Layout {
    /// Field offsets in declaration order.
    ///
    /// Declaration order is preserved so layout stays predictable. Calculation
    /// stops at the first field without a fixed byte size, which is included as
    /// the last entry with its reported `Size`.
    pub fn offsets(&self, ty: &Ty) -> Option<Vec<Place>> {
        Some(self.place_fields(self.field_types(ty)?))
    }

    /// Field offsets of a declared type by name, with generic parameters left
    /// as type variables.
    pub fn declared_offsets(&self, name: &str) -> Option<Vec<Place>> {
        Some(self.place_fields(self.declared_fields(name)?))
    }

    fn place_fields(&self, fields: Vec<(String, Ty)>) -> Vec<Place> {
        let mut out = Vec::new();
        let mut at = 0u64;
        for (field, field_ty) in fields {
            let size = self.size_of(&field_ty);
            out.push(Place { field, at, size });
            let Size::Fixed(bytes) = size else {
                break;
            };
            let Some(next) = at.checked_add(bytes) else {
                break;
            };
            at = next;
        }
        out
    }
}

impl Layout {
    /// Reports whether `ty` is handle-backed (indirected through a handle rather
    /// than stored inline).
    ///
    /// Decided by type kind rather than byte size (a single-field struct can also
    /// be 8 bytes without being a handle). Objects and cell handles are indirect
    /// here, matching the 8-byte handle size model.
    pub fn handle(&self, ty: &Ty) -> bool {
        match ty {
            Ty::List(_) | Ty::Map(_, _, _) | Ty::Cell(_) => true,
            Ty::Resource => true,
            Ty::Data(name, _) => {
                self.types.get(name).is_some_and(|info| {
                    matches!(
                        info.kind,
                        TypeKind::Entity | TypeKind::Cell
                    )
                })
            }
            _ => false,
        }
    }
}

impl Layout {
    /// Reports whether `target` is reachable by value from `ty`.
    ///
    /// Walks record fields and variant payloads without crossing handles, since
    /// handles break value-level cycles.
    fn reaches_with(&self, ty: &Ty, target: &str, seen: &mut Walk) -> bool {
        let fields = match ty {
            Ty::Optional(inner, faults) => {
                return self.reaches_with(inner, target, seen)
                    || faults
                        .types()
                        .any(|t| self.reaches_with(t, target, seen));
            }
            Ty::Enum(name) | Ty::Data(name, _) if name == target => {
                return true;
            }
            _ if self.handle(ty) || seen.finished(ty) || seen.repeats(ty) => {
                return false;
            }
            Ty::Enum(name) => self
                .enums
                .get(name)
                .into_iter()
                .flatten()
                .filter_map(|variant| self.variant_types(name, variant))
                .flatten()
                .collect(),
            Ty::Data(..) => self.field_types(ty).unwrap_or_default(),
            _ => return false,
        };
        seen.enter(ty);
        let found = fields
            .iter()
            .any(|(_, field)| self.reaches_with(field, target, seen));
        seen.leave();
        found
    }

    /// Reports whether a field is heap-boxed: a `~T` holding the owning type or
    /// a type that reaches it by value. Objects and handles store no fields inline.
    ///
    /// The tagged pointer has room for a cause alone, so a field with named
    /// faults is never boxed.
    pub fn is_boxed_field(&self, owner: &Ty, field: &Ty) -> bool {
        let Ty::Optional(inner, faults) = field else {
            return false;
        };
        if !faults.is_unnamed_only() || self.handle(owner) {
            return false;
        }
        let target = match owner {
            Ty::Data(name, _) => name,
            Ty::Enum(name) => name,
            _ => return false,
        };
        self.reaches_with(inner, target, &mut Walk::default())
    }
}
