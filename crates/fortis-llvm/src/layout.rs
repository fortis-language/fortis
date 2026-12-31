//! Packed physical value geometry. No LLVM library is needed to inspect it.

use std::collections::BTreeMap;

use fortis_check::Layout;
use fortis_graph::Ty;
use fortis_tree::Program;

use crate::{Error, writer::LlvmTy};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Held {
    Flat,
    Text,
    Closure,
    List(Kind, Box<Held>),
    Map(Kind, Kind, Box<Held>, Box<Held>),
    Record(u32, Vec<Held>),
    Variant(u32, Vec<Vec<Held>>),
    Object(u32, Vec<Held>),
    Maybe(Box<Held>),
    Again(u32),
    Boxed(u32),
    Fallible(u32),
}

/// Scalar at the bottom of zero or more optional layers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Leaf {
    Int { bits: u32, signed: bool },
    Float { bits: u32 },
    Decimal,
    Bool,
    Handle,
    Text,
    Closure,
    Range,
    View,
    Record(u32),
    Variant(u32),
    Fallible(u32),
    Unit,
}

/// Optional payload, with any further optional layers counted in `depth`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Inner {
    pub leaf: Leaf,
    pub depth: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Int { bits: u32, signed: bool },
    Float { bits: u32 },
    Decimal,
    Bool,
    Handle,
    Text,
    Closure,
    Range,
    View,
    Record(u32),
    Variant(u32),
    Fallible(u32),
    Maybe(Inner),
    Unit,
    Other,
}

macro_rules! leaf_kinds {
    ($($unit:ident),+; $($indexed:ident),+) => {
        impl Inner {
            pub fn from_kind(kind: Kind) -> Option<Self> {
                let leaf = match kind {
                    Kind::Int { bits, signed } => Leaf::Int { bits, signed },
                    Kind::Float { bits } => Leaf::Float { bits },
                    $(Kind::$unit => Leaf::$unit,)+
                    $(Kind::$indexed(id) => Leaf::$indexed(id),)+
                    Kind::Maybe(inner) => return Some(Self {
                        depth: inner.depth.checked_add(1)?, ..inner
                    }),
                    Kind::Other => return None,
                };
                Some(Self { leaf, depth: 0 })
            }
        }

        impl From<Leaf> for Kind {
            fn from(leaf: Leaf) -> Self {
                match leaf {
                    Leaf::Int { bits, signed } => Self::Int { bits, signed },
                    Leaf::Float { bits } => Self::Float { bits },
                    $(Leaf::$unit => Self::$unit,)+
                    $(Leaf::$indexed(id) => Self::$indexed(id),)+
                }
            }
        }
    };
}
leaf_kinds!(Decimal, Bool, Handle, Text, Closure, Range, View, Unit; Record, Variant, Fallible);

#[derive(Debug, Clone, PartialEq)]
pub enum ConstLit {
    Int(i128),
    Unsigned(u128),
    Float(f64),
    Decimal(i128, u32),
    Bool(bool),
    Char(char),
    Text(String),
    Record(u32, Vec<Self>),
    Variant(u32, u32, Vec<Self>),
    /// Absent optional with its packed cause.
    Empty(u64),
    Some(Box<Self>),
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VariantCase {
    pub name: String,
    pub fields: Vec<Kind>,
    pub field_names: Vec<String>,
    pub payload_size: u32,
    pub boxed: Vec<bool>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shape {
    pub name: String,
    pub fields: Vec<Kind>,
    pub field_names: Vec<String>,
    pub variants: Vec<VariantCase>,
    pub payload_bytes: u32,
    pub boxed: Vec<bool>,
}

impl Shape {
    pub fn record(name: impl Into<String>, fields: Vec<Kind>) -> Self {
        Self {
            name: name.into(), fields, field_names: Vec::new(), variants: Vec::new(),
            payload_bytes: 0, boxed: Vec::new(),
        }
    }
}

fn too_large() -> Error {
    Error::new("packed layout exceeds 32-bit byte geometry")
}

fn plus(a: u32, b: u32) -> Result<u32, Error> {
    a.checked_add(b).ok_or_else(too_large)
}

pub fn tag_bytes(shape: &Shape) -> u32 {
    fortis_check::tag_bytes(shape.variants.len()) as u32
}

struct Sizes<'a> {
    shapes: &'a [Shape],
    records: BTreeMap<u32, Option<u32>>,
}

impl<'a> Sizes<'a> {
    fn new(shapes: &'a [Shape]) -> Self {
        Self { shapes, records: BTreeMap::new() }
    }

    fn named(&self, id: u32) -> Result<&'a Shape, Error> {
        self.shapes.get(id as usize).ok_or_else(|| Error::new(format!("missing layout {id}")))
    }

    fn get(&mut self, kind: Kind) -> Result<u32, Error> {
        Ok(match kind {
            Kind::Int { bits: 1 | 8, .. } | Kind::Bool => 1,
            Kind::Int { bits: 16, .. } => 2,
            Kind::Int { bits: 32, .. } | Kind::Float { bits: 32 } => 4,
            Kind::Int { bits: 64, .. } | Kind::Float { bits: 64 } | Kind::Text | Kind::Handle => 8,
            Kind::Int { bits: 128, .. } | Kind::Closure => 16,
            Kind::Int { bits: 256, .. } => 32,
            Kind::Decimal => 20,
            Kind::Range => 17,
            Kind::View => 24,
            Kind::Unit => 0,
            Kind::Maybe(inner) => plus(plus(self.get(inner.leaf.into())?.max(8), 1)?, inner.depth)?,
            Kind::Record(id) => {
                if let Some(size) = self.records.get(&id) {
                    return size.ok_or_else(|| Error::new(format!("unboxed recursion in layout {id}")));
                }
                let shape = self.named(id)?;
                self.records.insert(id, None);
                let size = self.sum(&shape.fields)?;
                self.records.insert(id, Some(size));
                size
            }
            Kind::Variant(id) => {
                let shape = self.named(id)?;
                plus(tag_bytes(shape), shape.payload_bytes)?
            }
            Kind::Fallible(id) => {
                let shape = self.named(id)?;
                plus(1, shape.payload_bytes)?
            }
            _ => return Err(Error::new(format!("unsupported packed slot {kind:?}"))),
        })
    }

    fn sum(&mut self, fields: &[Kind]) -> Result<u32, Error> {
        fields.iter().try_fold(0, |size, &kind| plus(size, self.get(kind)?))
    }
}

/// Computes the byte size of a packed value, rejecting unsupported geometry.
pub fn kind_size(kind: Kind, shapes: &[Shape]) -> Result<u32, Error> {
    Sizes::new(shapes).get(kind)
}

/// Computes packed offsets, including a check that the final field fits.
pub fn offsets(shape: &Shape, shapes: &[Shape]) -> Result<Vec<u64>, Error> {
    let mut sizes = Sizes::new(shapes);
    let mut at = 0;
    shape.fields.iter().enumerate().map(|(i, &kind)| {
        let start = u64::from(at);
        at = sizes.get(kind).and_then(|size| plus(at, size))
            .map_err(|e| Error::new(format!("{} field {}: {e}", shape.name, i + 1)))?;
        Ok(start)
    }).collect()
}

/// Returns the textual LLVM type with the same packed byte geometry.
pub fn shape_of(kind: Kind, shapes: &[Shape]) -> Result<LlvmTy, Error> {
    let mut sizes = Sizes::new(shapes);
    sizes.get(kind)?;
    shape_type(kind, &mut sizes)
}

fn shape_type(kind: Kind, sizes: &mut Sizes<'_>) -> Result<LlvmTy, Error> {
    use LlvmTy::{Int, Packed, Ptr};
    Ok(match kind {
        Kind::Int { bits, .. } => Int(bits),
        Kind::Float { bits: 32 } => LlvmTy::F32,
        Kind::Float { .. } => LlvmTy::F64,
        Kind::Decimal => Packed(vec![Int(128), Int(8), LlvmTy::bytes(3)]),
        Kind::Bool => Int(1),
        Kind::Handle | Kind::Text => Ptr,
        Kind::Closure => Packed(vec![Ptr, Ptr]),
        Kind::Range => Packed(vec![Int(64), Int(64), Int(1)]),
        Kind::View => Packed(vec![Ptr, Int(64), Int(64)]),
        Kind::Maybe(_) => Packed(vec![Int(1), LlvmTy::bytes(sizes.get(kind)? - 1)]),
        Kind::Fallible(_) => Packed(vec![Int(1), LlvmTy::bytes(sizes.get(kind)? - 1)]),
        Kind::Record(id) => {
            let shape = sizes.named(id)?;
            Packed(shape.fields.iter().map(|&k| shape_type(k, sizes)).collect::<Result<_, _>>()?)
        }
        Kind::Variant(id) => {
            let shape = sizes.named(id)?;
            let mut fields = Vec::new();
            let tag = tag_bytes(shape);
            if tag > 0 {
                fields.push(Int(8 * tag));
            }
            if shape.payload_bytes > 0 {
                fields.push(LlvmTy::bytes(shape.payload_bytes));
            }
            Packed(fields)
        }
        Kind::Unit => Packed(vec![]),
        Kind::Other => unreachable!("validated by Sizes"),
    })
}

/// Resolves requested language types using the checker's field order, generic
/// substitutions, handle classification, and recursive boxing decisions.
pub fn layouts(program: &Program, types: &[Ty]) -> Result<(Vec<Kind>, Vec<Shape>), Error> {
    let mut builder = Builder::new(program);
    let kinds = types.iter().map(|ty| builder.kind(ty)).collect::<Result<_, _>>()?;
    Ok((kinds, builder.shapes))
}

/// Incremental layout table: each named type is resolved once.
pub(crate) struct Builder<'a> {
    program: &'a Program,
    pub(crate) layout: Layout,
    ids: Vec<Ty>,
    pub(crate) shapes: Vec<Shape>,
    active: Vec<u32>,
    fallible_shapes: BTreeMap<String, u32>,
}

impl<'a> Builder<'a> {
    pub(crate) fn new(program: &'a Program) -> Self {
        Self {
            program,
            layout: Layout::new(program),
            ids: Vec::new(),
            shapes: Vec::new(),
            active: Vec::new(),
            fallible_shapes: BTreeMap::new(),
        }
    }

    fn fallible(&mut self, ty: &Ty, inside: &Ty, faults: &fortis_graph::Faults) -> Result<Kind, Error> {
        let key = ty.key();
        if let Some(&id) = self.fallible_shapes.get(&key) {
            return Ok(Kind::Fallible(id));
        }
        let inside_kind = self.kind(inside)?;
        let mut slot = kind_size(inside_kind, &self.shapes)?.max(8);
        for atom in faults.types() {
            let atom_kind = self.kind(atom)?;
            let cost = plus(8, kind_size(atom_kind, &self.shapes)?)?;
            slot = slot.max(cost);
        }
        let id = u32::try_from(self.shapes.len()).map_err(|_| too_large())?;
        self.ids.push(ty.clone());
        self.shapes.push(Shape {
            name: ty.name(),
            fields: Vec::new(),
            field_names: Vec::new(),
            variants: Vec::new(),
            payload_bytes: slot,
            boxed: Vec::new(),
        });
        self.fallible_shapes.insert(key, id);
        Ok(Kind::Fallible(id))
    }

    pub(crate) fn kind(&mut self, ty: &Ty) -> Result<Kind, Error> {
        let unsupported = || Error::new(format!("unsupported machine layout for {ty:?}"));
        let kind = match ty {
            Ty::Int(w) => Kind::Int { bits: w.bits, signed: w.signed },
            Ty::Char => Kind::Int { bits: 32, signed: false },
            Ty::Resource | Ty::Cell(_) | Ty::Addr(_) | Ty::Cause => Kind::Int { bits: 64, signed: false },
            Ty::Float(bits) => Kind::Float { bits: *bits },
            Ty::Bool => Kind::Bool,
            Ty::Decimal => Kind::Decimal,
            Ty::Str => Kind::Text,
            Ty::Range(_) => Kind::Range,
            Ty::Span(_) | Ty::MutSpan(_) => Kind::View,
            Ty::Fn(_) => Kind::Closure,
            Ty::Unit => Kind::Unit,
            Ty::Optional(inside, faults) if faults.is_unnamed_only() => Kind::Maybe(Inner::from_kind(self.kind(inside)?).ok_or_else(unsupported)?),
            Ty::Optional(inside, faults) => self.fallible(ty, inside, faults)?,
            Ty::Ref(_) | Ty::MutRef(_) | Ty::Ptr(_) | Ty::MutPtr(_) => Kind::Handle,
            Ty::Arena => Kind::Handle,
            _ if self.layout.handle(ty) => Kind::Handle,
            Ty::Data(name, _) | Ty::Enum(name) => return self.aggregate(ty, name),
            _ => return Err(unsupported()),
        };
        kind_size(kind, &self.shapes)?;
        Ok(kind)
    }

    fn aggregate(&mut self, ty: &Ty, name: &str) -> Result<Kind, Error> {
        let variant = matches!(ty, Ty::Enum(_));
        let kind = if variant { Kind::Variant } else { Kind::Record };
        if let Some(id) = self.ids.iter().position(|known| known == ty) {
            if self.active.contains(&(id as u32)) {
                return Err(Error::new(format!("unboxed recursion in {name}")));
            }
            return Ok(kind(id as u32));
        }
        if self.active.iter().any(|i| matches!(
            (&self.ids[*i as usize], ty),
            (earlier @ Ty::Data(owner, _), Ty::Data(current, _)) if owner == current
                && ty.layout_key().len() >= earlier.layout_key().len()
        )) {
            return Err(Error::new(format!("non-finite packed layout for {name}")));
        }
        let id = u32::try_from(self.shapes.len()).map_err(|_| too_large())?;
        self.ids.push(ty.clone());
        self.shapes.push(Shape::record(name, vec![]));
        self.active.push(id);
        let mut shape = Shape::record(name, vec![]);
        if variant {
            let program = self.program;
            let decl = program.enums.iter().find(|e| e.name == name)
                .ok_or_else(|| Error::new(format!("no enum named {name}")))?;
            for case in &decl.variants {
                let fields = self.layout.variant_types(name, &case.name)
                    .ok_or_else(|| Error::new(format!("unresolved layout for {name}::{}", case.name)))?;
                let case = self.fields(ty, &case.name, fields)?;
                shape.payload_bytes = shape.payload_bytes.max(case.payload_size);
                shape.variants.push(case);
            }
        } else {
            let fields = self.layout.field_types(ty)
                .ok_or_else(|| Error::new(format!("unresolved layout for {name}")))?;
            let record = self.fields(ty, name, fields)?;
            shape.fields = record.fields;
            shape.field_names = record.field_names;
            shape.boxed = record.boxed;
        }
        self.shapes[id as usize] = shape;
        self.active.pop();
        kind_size(kind(id), &self.shapes)?;
        Ok(kind(id))
    }

    fn fields(&mut self, owner: &Ty, name: &str, fields: Vec<(String, Ty)>) -> Result<VariantCase, Error> {
        let mut case = VariantCase { name: name.into(), ..Default::default() };
        for (name, ty) in fields {
            let boxed = self.layout.is_boxed_field(owner, &ty);
            let kind = if boxed { Kind::Handle } else { self.kind(&ty)? };
            case.fields.push(kind);
            case.field_names.push(name);
            case.boxed.push(boxed);
        }
        case.payload_size = Sizes::new(&self.shapes).sum(&case.fields)?;
        Ok(case)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fortis_diagnostics::{Sink, SourceFile};
    use fortis_lexer::Lexer;

    fn parsed(src: &str) -> fortis_tree::Program {
        let file = SourceFile::new(0, "layout.ft", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
        fortis_check::check(&program, &mut sink);
        assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
        program
    }

    fn probe_types(program: &fortis_tree::Program) -> Vec<Ty> {
        fortis_check::signatures(program)
            .into_iter()
            .find(|(name, _, _)| name == "probe")
            .expect("probe signature")
            .1
    }

    #[test]
    fn fallible_shapes_keep_ids_aligned_for_later_records() {
        let src = "struct Bag { n as int; }
            struct Has { r as int ~ Bag; }
            struct Pt { x as int; y as int; z as int; }
            probe(a as int ~ Bag, p as Pt, q as Pt) as int { return 0; }
            main() { }";
        let program = parsed(src);
        let params = probe_types(&program);
        let (kinds, shapes) = layouts(&program, &params).unwrap();
        let pt = kinds[1];
        assert!(matches!(pt, Kind::Record(_)));
        assert_eq!(kinds[2], pt);
        assert_eq!(kind_size(kinds[2], &shapes).unwrap(), 24);
    }

    #[test]
    fn fallible_shapes_follow_the_slot_formula_at_each_boundary() {
        let src = "struct Empty {}
            struct One { flag as bool; }
            struct Eight { n as int; }
            struct Nine { flag as bool; n as int; }
            struct Sixteen { a as int; b as int; }
            struct Seventeen { flag as bool; a as int; b as int; }
            enum Card { expired, declined(code as int) }
            struct Limit { a as int; b as int; }
            enum Stock { no_item(code as int, note as int), empty }
            probe(a as int ~ Empty, b as int ~ One,
                  c as int ~ Eight, d as int ~ Nine,
                  e as int ~ Sixteen, f as int ~ Seventeen,
                  g as () ~ Empty, h as ~int, i as i128 ~ Empty,
                  j as int ~ Card, k as int ~ Limit,
                  l as int ~ Stock) as int { return 0; }
            main() { }";
        let program = parsed(src);
        let params = probe_types(&program);
        let (kinds, shapes) = layouts(&program, &params).unwrap();
        assert!(kinds[..7].iter().all(|k| matches!(k, Kind::Fallible(_))));
        assert!(matches!(kinds[7], Kind::Maybe(_)));
        assert!(kinds[8..].iter().all(|k| matches!(k, Kind::Fallible(_))));
        let sizes: Vec<u32> = kinds
            .iter()
            .map(|&kind| kind_size(kind, &shapes).unwrap())
            .collect();
        assert_eq!(sizes, vec![9, 10, 17, 18, 25, 26, 9, 9, 17, 18, 25, 26]);
        let slots: Vec<u32> = kinds
            .iter()
            .filter_map(|kind| match *kind {
                Kind::Fallible(id) => Some(shapes[id as usize].payload_bytes),
                _ => None,
            })
            .collect();
        assert_eq!(slots, vec![8, 9, 16, 17, 24, 25, 8, 16, 17, 24, 25]);
    }

    #[test]
    fn a_named_optional_sits_inside_maybe_and_record_shapes() {
        let src = "struct Short { missing as int; }
            struct Pair { x as int ~ Short; y as int; }
            probe(a as ~(int ~ Short), b as Pair) as int { return 0; }
            main() { }";
        let program = parsed(src);
        let params = probe_types(&program);
        let (kinds, shapes) = layouts(&program, &params).unwrap();
        assert!(matches!(
            kinds[0],
            Kind::Maybe(inner) if matches!(inner.leaf, Leaf::Fallible(_))
        ));
        assert_eq!(kind_size(kinds[0], &shapes).unwrap(), 18);
        let pair = shapes.iter().find(|s| s.name == "Pair").expect("Pair shape");
        assert!(matches!(pair.fields[0], Kind::Fallible(_)));
        assert_eq!(kind_size(kinds[1], &shapes).unwrap(), 25);
    }
}
