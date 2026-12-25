//! LLVM-based native code generation for Fortis.
//!
//! Accepts function signatures, IR graphs, and layouts, lowers them to
//! LLVM IR, and hands instruction selection, register allocation, and
//! object-file emission off to LLVM.

mod body;
mod run;

pub use body::{Body, CellMessage, EnvField, define, module};
pub use run::{jit, jit_before, object};

use std::num::NonZeroU32;

/// Ownership shape describing what must be freed alongside a value.
///
/// Records, variants, and entities store a layout table index used to
/// compute exact field offsets during deallocation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Held {
    Flat,
    Closure,
    Text,
    List(Kind, Box<Held>),
    Record(u32, Vec<Held>),
    Variant(u32, Vec<Vec<Held>>),
    Maybe(Box<Held>),
    Object(u32, Vec<Held>),
    /// Map key and value kinds (giving pair stride) and ownership shapes.
    Map(Kind, Kind, Box<Held>, Box<Held>),
    /// Self-referential cycle back-edge (such as `~Node` inside `Node`).
    /// References the enclosing layout index so dropping reuses its helper.
    Again(u32),
    /// Heap-boxed recursive field (`~E` in variant `E` or `~R` in record `R`).
    /// Frees the inner value if present and then releases the box block.
    Boxed(u32),
}

impl Held {
    /// Returns the ownership shape of a record or entity field.
    ///
    /// For entity fields, `Held::Again` expands back to the enclosing entity
    /// ownership shape.
    pub fn field(&self, idx: usize) -> Option<Held> {
        match self {
            Held::Object(id, fields) => {
                fields.get(idx).map(|f| f.again_as(*id, self))
            }
            Held::Record(_, fields) => fields.get(idx).cloned(),
            _ => None,
        }
    }

    fn again_as(&self, id: u32, whole: &Held) -> Held {
        let sub = |h: &Held| h.again_as(id, whole);
        match self {
            Held::Again(i) if *i == id => whole.clone(),
            Held::List(kind, h) => Held::List(*kind, Box::new(sub(h))),
            Held::Maybe(h) => Held::Maybe(Box::new(sub(h))),
            Held::Map(k, v, kh, vh) => {
                Held::Map(*k, *v, Box::new(sub(kh)), Box::new(sub(vh)))
            }
            Held::Record(r, fs) => {
                Held::Record(*r, fs.iter().map(sub).collect())
            }
            Held::Variant(r, cs) => Held::Variant(
                *r,
                cs.iter()
                    .map(|c| c.iter().map(sub).collect())
                    .collect(),
            ),
            Held::Object(i, fs) if *i != id => {
                Held::Object(*i, fs.iter().map(sub).collect())
            }
            other => other.clone(),
        }
    }

    /// Returns the machine `Kind` held by this ownership shape, or `None`
    /// for `Held::Flat` (nothing to release).
    pub fn kind(&self) -> Option<Kind> {
        match self {
            Held::Flat => None,
            Held::Closure => Some(Kind::Closure),
            Held::Text => Some(Kind::Text),
            Held::List(..)
            | Held::Map(..)
            | Held::Object(..)
            | Held::Again(_)
            | Held::Boxed(_) => Some(Kind::Handle),
            Held::Record(id, _) => Some(Kind::Record(*id)),
            Held::Variant(id, _) => Some(Kind::Variant(*id)),
            Held::Maybe(inner) => {
                Inner::from_kind(inner.kind()?).map(Kind::Maybe)
            }
        }
    }
}

use inkwell::AddressSpace;
use inkwell::OptimizationLevel;
use inkwell::context::Context;
use inkwell::module::Linkage;
use inkwell::targets::{
    CodeModel, InitializationConfig, RelocMode, Target, TargetData,
    TargetMachine,
};
use inkwell::types::{
    BasicMetadataTypeEnum, BasicType, BasicTypeEnum, IntType,
};

/// Machine kind of the payload inside `~T`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Inner {
    Int { bits: u32, signed: bool },
    Float { bits: u32 },
    Decimal,
    Bool,
    Handle,
    Closure,
    Text,
    Range,
    View,
    Record(u32),
    Variant(u32),
    /// `~Unit`: carries only presence and cause, with no value payload.
    Unit,
    /// Nested optional layers `~(~T)` and deeper; the count records extra
    /// `~` wrappers around the leaf `T` (so `~(~(~int))` is `Nested(Int, 2)`).
    Nested(Leaf, u32),
}

/// Non-optional leaf kind inside a nested `~` stack. Separating `Leaf`
/// from `Inner` keeps `Kind` `Copy` without indirection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Leaf {
    Int { bits: u32, signed: bool },
    Float { bits: u32 },
    Decimal,
    Bool,
    Handle,
    Closure,
    Text,
    Range,
    View,
    Record(u32),
    Variant(u32),
    Unit,
}

impl Leaf {
    fn to_inner(self) -> Inner {
        match self {
            Leaf::Int { bits, signed } => Inner::Int { bits, signed },
            Leaf::Float { bits } => Inner::Float { bits },
            Leaf::Decimal => Inner::Decimal,
            Leaf::Bool => Inner::Bool,
            Leaf::Handle => Inner::Handle,
            Leaf::Closure => Inner::Closure,
            Leaf::Text => Inner::Text,
            Leaf::Range => Inner::Range,
            Leaf::View => Inner::View,
            Leaf::Record(id) => Inner::Record(id),
            Leaf::Variant(id) => Inner::Variant(id),
            Leaf::Unit => Inner::Unit,
        }
    }

    fn from_inner(inner: Inner) -> Option<Self> {
        Some(match inner {
            Inner::Int { bits, signed } => Leaf::Int { bits, signed },
            Inner::Float { bits } => Leaf::Float { bits },
            Inner::Decimal => Leaf::Decimal,
            Inner::Bool => Leaf::Bool,
            Inner::Handle => Leaf::Handle,
            Inner::Closure => Leaf::Closure,
            Inner::Text => Leaf::Text,
            Inner::Range => Leaf::Range,
            Inner::View => Leaf::View,
            Inner::Record(id) => Leaf::Record(id),
            Inner::Variant(id) => Leaf::Variant(id),
            Inner::Unit => Leaf::Unit,
            Inner::Nested(..) => return None,
        })
    }
}

impl Inner {
    pub fn to_kind(self) -> Kind {
        match self {
            Inner::Int { bits, signed } => Kind::Int { bits, signed },
            Inner::Float { bits } => Kind::Float { bits },
            Inner::Decimal => Kind::Decimal,
            Inner::Bool => Kind::Bool,
            Inner::Handle => Kind::Handle,
            Inner::Closure => Kind::Closure,
            Inner::Text => Kind::Text,
            Inner::Range => Kind::Range,
            Inner::View => Kind::View,
            Inner::Record(id) => Kind::Record(id),
            Inner::Variant(id) => Kind::Variant(id),
            Inner::Unit => Kind::Unit,
            Inner::Nested(leaf, 1) => Kind::Maybe(leaf.to_inner()),
            Inner::Nested(leaf, depth) => {
                Kind::Maybe(Inner::Nested(leaf, depth - 1))
            }
        }
    }

    pub fn from_kind(kind: Kind) -> Option<Self> {
        match kind {
            Kind::Maybe(Inner::Nested(leaf, depth)) => {
                Some(Inner::Nested(leaf, depth + 1))
            }
            Kind::Maybe(inner) => {
                Leaf::from_inner(inner).map(|l| Inner::Nested(l, 1))
            }
            Kind::Int { bits, signed } => {
                Some(Inner::Int { bits, signed })
            }
            Kind::Float { bits } => Some(Inner::Float { bits }),
            Kind::Decimal => Some(Inner::Decimal),
            Kind::Bool => Some(Inner::Bool),
            Kind::Handle => Some(Inner::Handle),
            Kind::Closure => Some(Inner::Closure),
            Kind::Text => Some(Inner::Text),
            Kind::Range => Some(Inner::Range),
            Kind::View => Some(Inner::View),
            Kind::Record(id) => Some(Inner::Record(id)),
            Kind::Variant(id) => Some(Inner::Variant(id)),
            Kind::Unit => Some(Inner::Unit),
            _ => None,
        }
    }
}

/// Low-level machine value classification used by code generation.
///
/// Carries integer bit width and signedness alongside width because LLVM
/// types omit signedness (needed for `sdiv` vs. `udiv`, etc.).
///
/// `Kind::Other` marks values that cannot be lowered into a slot; such
/// signatures are rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Int {
        bits: u32,
        signed: bool,
    },
    /// IEEE floating-point value (`f32` or `f64`).
    Float {
        bits: u32,
    },
    /// Decimal value: `i128` mantissa, 1-byte scale, and 3 padding bytes
    /// (20 bytes packed).
    Decimal,
    Bool,
    /// Opaque heap handle (list, map, entity reference, cell).
    ///
    /// 8 bytes on 64-bit targets (represented as LLVM `ptr`).
    Handle,
    Closure,
    /// String handle pointing to length and UTF-8 bytes. Literals live in
    /// static memory with their low bit set so `fortis_free` ignores them.
    Text,
    /// Optional `~T`: presence flag followed by payload/cause slot.
    Maybe(Inner),
    /// Integer range: start, end, and inclusive-end flag.
    Range,
    /// By-value record identified by its layout table index.
    Record(u32),
    /// By-value enum variant identified by its layout table index.
    Variant(u32),
    /// Non-owning view into an arena: pointer, length, and arena ID used for
    /// liveness checks.
    View,
    /// No value returned.
    Unit,
    Other,
}

impl Kind {
    /// Returns the inner `Kind` inside `Kind::Maybe`, if any.
    pub fn held(self) -> Option<Kind> {
        match self {
            Kind::Maybe(inner) => Some(inner.to_kind()),
            _ => None,
        }
    }
}

/// Returns the byte size of a value of `kind`.
pub fn kind_size(kind: Kind, shapes: &[Shape]) -> u32 {
    match kind {
        Kind::Int { bits, .. } | Kind::Float { bits } => {
            bits.div_ceil(8)
        }
        Kind::Bool => 1,
        Kind::Decimal => 20,
        Kind::Handle | Kind::Text => 8,
        Kind::Closure => 2 * kind_size(Kind::Handle, shapes),
        Kind::Range => 17,
        Kind::Record(id) => shapes.get(id as usize).map_or(0, |s| {
            s.fields.iter().map(|f| kind_size(*f, shapes)).sum()
        }),
        Kind::Variant(id) => shapes
            .get(id as usize)
            .map_or(1, |s| tag_bytes(s) + s.payload_bytes),
        Kind::Maybe(inner) => {
            1 + kind_size(inner.to_kind(), shapes).max(8)
        }
        Kind::View => 24,
        Kind::Unit | Kind::Other => 0,
    }
}

/// Number of tag bytes required for an enum layout, matching
/// `fortis_check::tag_bytes`: `0` for 1 variant, `1` up to 256, `2` up to
/// 65,536, and `4` beyond.
pub fn tag_bytes(shape: &Shape) -> u32 {
    match shape.variants.len() {
        0 | 1 => 0,
        2..=256 => 1,
        257..=65_536 => 2,
        _ => 4,
    }
}

/// LLVM integer type for an enum tag. Single-variant enums have no tag
/// in memory, using `i8` as the constant-zero tag type.
pub(crate) fn tag_type<'c>(
    context: &'c Context,
    shape: &Shape,
) -> IntType<'c> {
    match tag_bytes(shape) {
        2 => context.i16_type(),
        4 => context.i32_type(),
        _ => context.i8_type(),
    }
}

/// Field index of enum payload data (after the tag field, if present).
pub(crate) fn payload_field(shape: &Shape) -> u32 {
    u32::from(tag_bytes(shape) > 0)
}

/// Function signature supplied externally to code generation: name,
/// parameter kinds, and return kind.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Signature {
    pub name: String,
    pub params: Vec<Kind>,
    pub result: Kind,
}

/// Category of code-generation refusal:
/// - `E9005` for unsupported forms,
/// - `E9010` for emission/IO errors,
/// - `I1004` for internal codegen invariant violations,
/// - `NoBody` when a reachable function has no generated body.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    Form,
    Output,
    Internal,
    NoBody,
}

/// Error reported when code generation cannot emit a valid function or
/// signature. Never fabricates approximate signatures.
///
/// `at` records the offending expression span `(file, start, end)` when
/// known.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ungenerated {
    pub name: String,
    pub why: String,
    pub kind: Refusal,
    pub at: Option<(u32, u32, u32)>,
}

/// Emits textual LLVM IR declaring all provided signatures (verifiable
/// with `llvm-as` and compilable with `llc`).
pub fn declarations(
    unit: &str,
    signatures: &[Signature],
    shapes: &[Shape],
) -> Result<String, Ungenerated> {
    let context = Context::create();
    let module = context.create_module(unit);
    declare_all(&context, &module, signatures, shapes)?;
    Ok(module.print_to_string().to_string())
}

/// Declares all signatures inside an existing LLVM module before
/// defining function bodies.
pub(crate) fn declare_all<'c>(
    context: &'c Context,
    module: &inkwell::module::Module<'c>,
    signatures: &[Signature],
    shapes: &[Shape],
) -> Result<(), Ungenerated> {
    for signature in signatures {
        let mut params: Vec<BasicMetadataTypeEnum> = Vec::new();
        for (at, kind) in signature.params.iter().enumerate() {
            let shown =
                shape_of(context, *kind, shapes).ok_or_else(|| {
                    Ungenerated {
                        name: signature.name.clone(),
                        why: format!(
                            "the type of argument {} is not generated",
                            at + 1
                        ),
                        kind: Refusal::Form,
                        at: None,
                    }
                })?;
            params.push(shown.into());
        }
        let kind = match shape_of(context, signature.result, shapes) {
            Some(shown) => shown.fn_type(&params, false),
            None if signature.result == Kind::Unit => {
                context.void_type().fn_type(&params, false)
            }
            None => {
                return Err(Ungenerated {
                    name: signature.name.clone(),
                    why: "the result type is not generated".into(),
                    kind: Refusal::Form,
                    at: None,
                });
            }
        };
        module.add_function(
            &signature.name,
            kind,
            Some(Linkage::External),
        );
    }
    Ok(())
}

/// Maps a machine `Kind` to its LLVM type. `Kind::Unit` is excluded
/// intentionally because it has no value representation.
pub(crate) fn shape_of<'c>(
    context: &'c Context,
    kind: Kind,
    shapes: &[Shape],
) -> Option<BasicTypeEnum<'c>> {
    match kind {
        Kind::Int { bits, .. } => NonZeroU32::new(bits)
            .and_then(|bits| context.custom_width_int_type(bits).ok())
            .map(Into::into),
        Kind::Float { bits: 32 } => Some(context.f32_type().into()),
        Kind::Float { .. } => Some(context.f64_type().into()),
        Kind::Decimal => Some(
            context
                .struct_type(
                    &[
                        context.i128_type().into(),
                        context.i8_type().into(),
                        context.i8_type().array_type(3).into(),
                    ],
                    true,
                )
                .into(),
        ),
        Kind::Bool => Some(context.bool_type().into()),
        Kind::Handle | Kind::Text => {
            Some(context.ptr_type(AddressSpace::default()).into())
        }
        Kind::Closure => {
            let ptr = context.ptr_type(AddressSpace::default());
            Some(context.struct_type(&[ptr.into(), ptr.into()], true).into())
        }
        Kind::View => {
            let wide = context.i64_type();
            let ptr = context.ptr_type(AddressSpace::default());
            Some(
                context
                    .struct_type(
                        &[ptr.into(), wide.into(), wide.into()],
                        true,
                    )
                    .into(),
            )
        }
        Kind::Maybe(inner) => {
            let inner_size = kind_size(inner.to_kind(), shapes);
            let slot = context.i8_type().array_type(inner_size.max(8));
            let flag = context.bool_type();
            Some(
                context
                    .struct_type(&[flag.into(), slot.into()], true)
                    .into(),
            )
        }
        Kind::Range => {
            let wide = context.i64_type();
            let flag = context.bool_type();
            Some(
                context
                    .struct_type(
                        &[wide.into(), wide.into(), flag.into()],
                        true,
                    )
                    .into(),
            )
        }
        Kind::Record(id) => {
            let shape = shapes.get(id as usize)?;
            let mut fields = Vec::new();
            for f_k in &shape.fields {
                fields.push(shape_of(context, *f_k, shapes)?);
            }
            Some(context.struct_type(&fields, true).into())
        }
        Kind::Variant(id) => {
            let shape = shapes.get(id as usize)?;
            let mut parts: Vec<BasicTypeEnum> = Vec::new();
            if tag_bytes(shape) > 0 {
                parts.push(tag_type(context, shape).into());
            }
            if shape.payload_bytes > 0 {
                let slot =
                    context.i8_type().array_type(shape.payload_bytes);
                parts.push(slot.into());
            }
            Some(context.struct_type(&parts, true).into())
        }
        Kind::Unit | Kind::Other => None,
    }
}
/// Slot width in bytes for `~T` (max of payload width and cause width).
#[allow(dead_code)]
pub(crate) fn slot_bytes(bits: u32) -> u32 {
    bits.div_ceil(8).max(8)
}

/// Machine layout for a single enum variant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantCase {
    pub name: String,
    pub fields: Vec<Kind>,
    pub field_names: Vec<String>,
    pub payload_size: u32,
    /// Display `Form` for each field.
    pub forms: Vec<Form>,
    /// Whether each field is heap-boxed (for recursive fields such as `~E`
    /// inside `E`, storing a pointer instead of inline storage).
    pub boxed: Vec<bool>,
}

/// Formatting shape carrying full display metadata (distinguishing
/// lists, maps, entities, chars, and `u32` even when they share a `Kind`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Form {
    Int { bits: u32, signed: bool },
    Float { bits: u32 },
    Decimal,
    Bool,
    Char,
    Text,
    Range,
    Record(u32),
    Variant(u32),
    Object(u32),
    List(Box<Form>),
    Map(Box<Form>, Box<Form>),
    /// 8-byte emptiness cause (code and site index).
    Cause,
    /// Byte capacity displayed as `bytes(N)`.
    Resource,
    Addr(String),
    /// Optional `~T` form. Not printed directly, but used for structural
    /// equality comparisons.
    Maybe(Box<Form>),
    /// Arena view (`Span`/`MutSpan`) form. Not printed; equality compares
    /// pointer, length, and arena ID.
    View,
    Closure,
    /// Non-printable values such as cells and references.
    Hidden,
}

impl Form {
    /// Returns the machine `Kind` corresponding to this `Form`.
    pub fn kind(&self) -> Option<Kind> {
        Some(match self {
            Form::Int { bits, signed } => Kind::Int {
                bits: *bits,
                signed: *signed,
            },
            Form::Float { bits } => Kind::Float { bits: *bits },
            Form::Decimal => Kind::Decimal,
            Form::Bool => Kind::Bool,
            Form::Char => Kind::Int {
                bits: 32,
                signed: false,
            },
            Form::Text => Kind::Text,
            Form::Closure => Kind::Closure,
            Form::Range => Kind::Range,
            Form::View => Kind::View,
            Form::Record(id) => Kind::Record(*id),
            Form::Variant(id) => Kind::Variant(*id),
            Form::Object(_) | Form::List(_) | Form::Map(..) => {
                Kind::Handle
            }
            Form::Cause | Form::Resource | Form::Addr(_) => Kind::Int {
                bits: 64,
                signed: false,
            },
            Form::Maybe(inner) => {
                Kind::Maybe(Inner::from_kind(inner.kind()?)?)
            }
            Form::Hidden => return None,
        })
    }
}

/// Machine layout of a record or entity with fields kept in declaration
/// order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shape {
    pub name: String,
    pub fields: Vec<Kind>,
    pub field_names: Vec<String>,
    pub variants: Vec<VariantCase>,
    pub payload_bytes: u32,
    /// Display `Form` of each field in declaration order.
    pub forms: Vec<Form>,
    /// Whether each field is heap-boxed (for recursive record fields such as
    /// `next as ~Node` inside `Node`).
    pub boxed: Vec<bool>,
    /// Ownership shape for values with this layout, used when freeing boxed
    /// recursive fields.
    pub held: Held,
}

impl Shape {
    pub fn field_index(&self, name: &str) -> Option<usize> {
        self.field_names.iter().position(|n| n == name)
    }

    pub fn variant_index(&self, name: &str) -> Option<usize> {
        self.variants.iter().position(|v| v.name == name)
    }

    pub fn variant_field(
        &self,
        name: &str,
    ) -> Option<(&VariantCase, usize)> {
        if let Some((variant, field)) = name.split_once('.') {
            let v = self.variants.iter().find(|v| v.name == variant)?;
            let idx = v.field_names.iter().position(|n| n == field)?;
            return Some((v, idx));
        }
        self.variants.iter().find_map(|v| {
            v.field_names
                .iter()
                .position(|n| n == name)
                .map(|idx| (v, idx))
        })
    }
}

/// Computes field byte offsets using LLVM `TargetData` on a packed
/// struct layout so offsets match the language memory model (for example
/// `int`, `bool`, `int` at offsets `0, 8, 9`).
///
/// `shapes` supplies referenced record/variant layouts.
pub fn offsets(
    shape: &Shape,
    shapes: &[Shape],
) -> Result<Vec<u64>, Ungenerated> {
    let context = Context::create();
    let mut fields = Vec::new();
    for (at, kind) in shape.fields.iter().enumerate() {
        let shown = shape_of(&context, *kind, shapes).ok_or_else(|| {
            Ungenerated {
                name: shape.name.clone(),
                why: format!("field {} does not fit", at + 1),
                kind: Refusal::Form,
                at: None,
            }
        })?;
        fields.push(shown);
    }
    let record = context.struct_type(&fields, true);
    let data = machine_data().ok_or_else(|| Ungenerated {
        name: shape.name.clone(),
        why: "the machine is not named".to_string(),
        kind: Refusal::Form,
        at: None,
    })?;
    let mut out = Vec::new();
    for at in 0..fields.len() {
        let Some(offset) = data.offset_of_element(&record, at as u32)
        else {
            return Err(Ungenerated {
                name: shape.name.clone(),
                why: format!("field {} offset is unknown", at + 1),
                kind: Refusal::Form,
                at: None,
            });
        };
        out.push(offset);
    }
    Ok(out)
}

/// Returns `TargetData` for the host target architecture.
fn machine_data() -> Option<TargetData> {
    Target::initialize_x86(&InitializationConfig::default());
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple).ok()?;
    let machine = target.create_target_machine(
        &triple,
        "generic",
        "",
        OptimizationLevel::Default,
        RelocMode::Default,
        CodeModel::Default,
    )?;
    Some(machine.get_target_data())
}

/// Precomputed constant literal emitted directly into IR.
#[derive(Debug, Clone, PartialEq)]
pub enum ConstLit {
    Int(i128),
    Float(f64),
    /// Decimal mantissa and scale.
    Decimal(i128, u32),
    Bool(bool),
    Char(char),
    Text(String),
    Record(u32, Vec<ConstLit>),
    Variant(u32, u32, Vec<ConstLit>),
    Empty,
    Some(Box<ConstLit>),
    /// Empty list field default (`[]`).
    NewList,
    /// Empty map field default (`Map()`).
    NewMap,
    /// Computed field default naming a zero-argument function invoked on
    /// each construction.
    Call(String),
}

mod sites;

pub use sites::{FileText, Planned, Site, Sites};

/// Runtime ABI contract: the 17 hook symbol names called by generated code.
pub const RUNTIME: [&str; 17] = [
    "fortis_alloc",
    "fortis_free",
    "fortis_trap",
    "fortis_trap_because",
    "fortis_write_int",
    "fortis_write_text",
    "fortis_float_text",
    "fortis_read_line",
    "fortis_utf8_char_at",
    "fortis_utf8_from_bytes",
    "fortis_parse_f64",
    "fortis_read_byte",
    "fortis_read_char",
    "fortis_write_err",
    "fortis_cell_open",
    "fortis_cell_get",
    "fortis_cell_close",
];

pub use body::CALL_DEPTH;
