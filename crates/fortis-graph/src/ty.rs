//! Language types and integer widths.

use std::collections::HashMap;

use fortis_tree::{FaultExpr, TypeExpr, TypeExprKind};

use crate::{FaultAtom, Faults};

/// Integer width: bit count and signedness.
///
/// Width is part of the type rather than a hint: `i8` and `i32` are distinct
/// types and cannot be added together directly.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntWidth {
    pub bits: u32,
    pub signed: bool,
}

impl IntWidth {
    pub fn signed(bits: u32) -> IntWidth {
        IntWidth { bits, signed: true }
    }

    pub fn unsigned(bits: u32) -> IntWidth {
        IntWidth {
            bits,
            signed: false,
        }
    }

    /// Minimum representable value for this width.
    pub fn min(self) -> i128 {
        if !self.signed {
            return 0;
        }
        if self.bits == 128 {
            i128::MIN
        } else {
            -(1i128 << (self.bits - 1))
        }
    }

    /// Maximum representable value for this width.
    ///
    /// There is no `u128` type in Fortis, so the result fits exactly in `i128`
    /// for every supported integer width.
    pub fn max(self) -> i128 {
        if self.bits == 128 {
            return i128::MAX;
        }
        if self.signed {
            (1i128 << (self.bits - 1)) - 1
        } else {
            (1i128 << self.bits) - 1
        }
    }

    pub fn holds(self, value: i128) -> bool {
        self.min() <= value && value <= self.max()
    }

    pub fn name(self) -> String {
        format!("{}{}", if self.signed { "i" } else { "u" }, self.bits)
    }
}

/// Storage and ordering of a map.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MapKind {
    Hash,
    Tree,
}

impl MapKind {
    pub fn name(self) -> &'static str {
        match self {
            MapKind::Hash => "Map",
            MapKind::Tree => "TreeMap",
        }
    }
}

/// Value type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Bool,
    Int(IntWidth),
    /// Floating-point number: 32 or 64 bits.
    Float(u32),
    /// Exact decimal number (used for currency and exact base-10 arithmetic).
    Decimal,
    Char,
    Str,
    /// Text shown rather than stored; valid only as a parameter type.
    Text,
    /// Integer range defined by two bounds.
    Range(IntWidth),
    /// Value or one of the listed faults; `~T` carries [`Faults::unnamed`]. A
    /// distinct type rather than a flag: `~int` and `int` are incompatible and
    /// cannot be used interchangeably. Build `~T` with [`Ty::optional`].
    Optional(Box<Ty>, Faults),
    /// Enum value; the type is the enum itself rather than the variant
    /// (`DbError::Timeout` and `DbError::Refused` share the same type).
    Enum(String),
    /// Failure cause (code and location). Cannot be named in source code; only
    /// surfaced via `{~}` inside a string where an optional is handled. Used
    /// internally to type `{~}` interpolations.
    Cause,
    /// List type; the element type is part of the type (`List<int>` and
    /// `List<string>` are distinct).
    List(Box<Ty>),
    /// Generic type parameter (`T`) inside a generic function.
    ///
    /// Only its name (and any declared capability bounds) is known inside the
    /// generic definition.
    Var(String),
    /// Map type; both key and value types are part of the type.
    Map(Box<Ty>, Box<Ty>, MapKind),
    /// Capacity in bytes; a distinct type so byte counts cannot be confused with arbitrary integers.
    Resource,
    /// Opaque arena handle; cannot be constructed directly, escaped, or accessed via fields.
    Arena,
    /// Handle to an isolated cell (`cell`). Exposes no fields; state is
    /// inaccessible from outside and interaction happens solely through messages.
    Cell(String),
    /// Copyable non-owning address of an isolated cell (`Addr<C>`).
    ///
    /// Supports `post`, `ask`, and `emit` without extending the cell's lifetime
    /// or closing it.
    Addr(String),
    /// Read-only view into arena memory.
    Span(Box<Ty>),
    /// Read-write view into arena memory.
    ///
    /// Separate from `Span` for the same reason `~int` differs from `int`: write
    /// access is visible directly in the type signature.
    MutSpan(Box<Ty>),
    /// Read-only reference to a place (binding, field, or element) owned
    /// elsewhere. Created only by declaration and cannot escape its block.
    Ref(Box<Ty>),
    /// Mutable reference to a place; while live, no other access to that place
    /// is permitted.
    MutRef(Box<Ty>),
    /// Read-only raw pointer (`*T`).
    Ptr(Box<Ty>),
    /// Mutable raw pointer (`*mut T`).
    MutPtr(Box<Ty>),
    /// Record type: `struct` or `entity`.
    ///
    /// Storage kind is deliberately excluded from type compatibility (`Point` is
    /// `Point` whether a value or reference); it governs assignment semantics
    /// instead. Type arguments are part of the type (`Box<int>` and `Box<string>`
    /// are distinct).
    Data(String, Vec<Ty>),
    Fn(FnType),
    /// Unit type returned by calls that yield no value.
    Unit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnType {
    pub params: Vec<Ty>,
    pub result: Option<Box<Ty>>,
    spec: crate::contracts::ContractSpec,
}

impl FnType {
    pub fn new(
        params: Vec<Ty>,
        result: Option<Box<Ty>>,
        spec: crate::contracts::ContractSpec,
    ) -> Self {
        Self { params, result, spec }
    }

    pub fn has(&self, word: &str) -> bool {
        self.spec.has(word)
    }

    /// Whether a value may hold captured state. Such a value has one owner and is
    /// moved on use; a function without captured state is a plain code address and
    /// is copied. The checker, the graph, and the code generator all decide by this.
    pub fn may_capture(&self) -> bool {
        !self.spec.no_capture
    }

    pub fn permits(&self, effect: &str) -> bool {
        self.spec.permits(effect)
    }

    pub fn accepts(&self, actual: &Self) -> bool {
        self.params == actual.params
            && self.result == actual.result
            && self.spec.accepts(&actual.spec)
    }

    /// Written trace upper bound (`None` if no effect list was written).
    pub fn trace(
        &self,
    ) -> Option<&crate::contracts::EffectSet> {
        self.spec.trace.as_ref()
    }

    /// Unsubstituted `(E)` effect parameters at a call edge.
    pub fn trace_vars(
        &self,
    ) -> impl Iterator<Item = crate::EffectParamId> + '_ {
        self.spec
            .trace
            .iter()
            .flat_map(|trace| trace.vars.iter().copied())
    }

    /// Unsubstituted `(E)` effect parameters at a call edge.
    pub fn has_trace_vars(&self) -> bool {
        self.spec
            .trace
            .as_ref()
            .is_some_and(|trace| !trace.vars.is_empty())
    }

    /// Returns a copy with all `(E)` effect trace variables erased for MIR/codegen.
    pub fn erased_effects(&self) -> Self {
        let mut spec = self.spec.clone();
        if let Some(trace) = spec.trace.as_mut() {
            trace.vars.clear();
        }
        Self {
            params: self.params.iter().map(Ty::erased_effects).collect(),
            result: self
                .result
                .as_deref()
                .map(|t| Box::new(t.erased_effects())),
            spec,
        }
    }

    /// Upper bound of effects values of this type may perform.
    pub fn boundary(&self) -> crate::contracts::EffectSet {
        self.spec.boundary()
    }

    pub fn forbids(&self, effect: &str) -> bool {
        self.spec.forbids(effect)
    }

    pub fn common_type(&self, other: &Self) -> Option<Self> {
        if self.params != other.params || self.result != other.result {
            return None;
        }
        Some(Self {
            params: self.params.clone(),
            result: self.result.clone(),
            spec: self.spec.common(&other.spec),
        })
    }

    pub(crate) fn substitute(
        &self,
        map: impl Fn(&Ty) -> Ty,
        effects: &crate::contracts::EffectSubst,
    ) -> Self {
        Self {
            params: self.params.iter().map(&map).collect(),
            result: self.result.as_deref().map(|ty| Box::new(map(ty))),
            spec: self.spec.substituted(effects),
        }
    }

    fn name(&self) -> String {
        let params: Vec<_> = self.params.iter().map(Ty::name).collect();
        let result = match self.result.as_deref() {
            Some(ty @ Ty::Fn(_)) => format!("({})", ty.name()),
            Some(ty) => ty.name(),
            None => "()".to_string(),
        };
        let mut name = format!("({}) as {result}", params.join(", "));
        let words = self.spec.words();
        if !words.is_empty() {
            name.push_str(&format!(" ({})", words.join(", ")));
        }
        name
    }

    /// Full type key for specialization deduplication, preserving trace bounds and `(E)` parameters.
    fn key(&self) -> String {
        let params: Vec<_> = self.params.iter().map(Ty::key).collect();
        let result = match self.result.as_deref() {
            Some(ty) => format!("({})", ty.key()),
            None => "()".to_string(),
        };
        format!(
            "({}) as {result} {{{}}}",
            params.join(", "),
            self.spec.key()
        )
    }
}

impl Ty {
    /// Builds `~T`: a value or the unnamed fault.
    pub fn optional(inner: impl Into<Box<Ty>>) -> Ty {
        Ty::Optional(inner.into(), Faults::unnamed())
    }

    /// Total structural order matching [`PartialEq`] field for field, used as a
    /// canonical tie-breaker in [`Faults`].
    pub(crate) fn cmp_structural(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        fn tag(ty: &Ty) -> u8 {
            match ty {
                Ty::Bool => 0,
                Ty::Int(_) => 1,
                Ty::Float(_) => 2,
                Ty::Decimal => 3,
                Ty::Char => 4,
                Ty::Str => 5,
                Ty::Range(_) => 6,
                Ty::Optional(..) => 7,
                Ty::Enum(_) => 8,
                Ty::Cause => 9,
                Ty::List(_) => 10,
                Ty::Var(_) => 11,
                Ty::Map(..) => 12,
                Ty::Resource => 13,
                Ty::Arena => 14,
                Ty::Cell(_) => 15,
                Ty::Addr(_) => 16,
                Ty::Span(_) => 17,
                Ty::MutSpan(_) => 18,
                Ty::Ref(_) => 19,
                Ty::MutRef(_) => 20,
                Ty::Ptr(_) => 21,
                Ty::MutPtr(_) => 22,
                Ty::Data(..) => 23,
                Ty::Fn(_) => 24,
                Ty::Unit => 25,
                Ty::Text => 26,
            }
        }
        fn cmp_slice(a: &[Ty], b: &[Ty]) -> Ordering {
            for (x, y) in a.iter().zip(b.iter()) {
                let ord = x.cmp_structural(y);
                if ord != Ordering::Equal {
                    return ord;
                }
            }
            a.len().cmp(&b.len())
        }
        let width_key = |w: IntWidth| (w.bits, w.signed);
        let map_tag = |k: MapKind| match k {
            MapKind::Hash => 0u8,
            MapKind::Tree => 1u8,
        };
        tag(self).cmp(&tag(other)).then_with(|| match (self, other) {
            (Ty::Int(a), Ty::Int(b)) | (Ty::Range(a), Ty::Range(b)) => {
                width_key(*a).cmp(&width_key(*b))
            }
            (Ty::Float(a), Ty::Float(b)) => a.cmp(b),
            (Ty::Optional(a, fa), Ty::Optional(b, fb)) => {
                a.cmp_structural(b).then_with(|| fa.cmp_structural(fb))
            }
            (Ty::Enum(a), Ty::Enum(b))
            | (Ty::Var(a), Ty::Var(b))
            | (Ty::Cell(a), Ty::Cell(b))
            | (Ty::Addr(a), Ty::Addr(b)) => a.cmp(b),
            (Ty::List(a), Ty::List(b))
            | (Ty::Span(a), Ty::Span(b))
            | (Ty::MutSpan(a), Ty::MutSpan(b))
            | (Ty::Ref(a), Ty::Ref(b))
            | (Ty::MutRef(a), Ty::MutRef(b))
            | (Ty::Ptr(a), Ty::Ptr(b))
            | (Ty::MutPtr(a), Ty::MutPtr(b)) => a.cmp_structural(b),
            (Ty::Map(ka, va, ma), Ty::Map(kb, vb, mb)) => ka
                .cmp_structural(kb)
                .then_with(|| va.cmp_structural(vb))
                .then_with(|| map_tag(*ma).cmp(&map_tag(*mb))),
            (Ty::Data(na, aa), Ty::Data(nb, ab)) => {
                na.cmp(nb).then_with(|| cmp_slice(aa, ab))
            }
            (Ty::Fn(a), Ty::Fn(b)) => cmp_slice(&a.params, &b.params)
                .then_with(|| match (&a.result, &b.result) {
                    (None, None) => Ordering::Equal,
                    (None, Some(_)) => Ordering::Less,
                    (Some(_), None) => Ordering::Greater,
                    (Some(ra), Some(rb)) => ra.cmp_structural(rb),
                })
                .then_with(|| a.spec.cmp_structural(&b.spec)),
            _ => Ordering::Equal,
        })
    }

    /// Parses a built-in type that needs no program declarations.
    pub fn from_builtin(ty: &TypeExpr) -> Option<Ty> {
        match &ty.kind {
            TypeExprKind::Named { name, args, .. } if args.is_empty() => {
                Self::from_name(name)
            }
            TypeExprKind::Optional(inner, faults)
                if matches!(faults[..], [FaultExpr::Unnamed]) =>
            {
                Some(Self::optional(Self::from_builtin(inner)?))
            }
            TypeExprKind::Ptr { mutable, inner } => {
                let inner = Box::new(Self::from_builtin(inner)?);
                Some(if *mutable {
                    Self::MutPtr(inner)
                } else {
                    Self::Ptr(inner)
                })
            }
            TypeExprKind::Group(inner) => Self::from_builtin(inner),
            _ => None,
        }
    }

    /// Parses a written type name, resolving aliases (e.g. `int` is exactly
    /// `i64`; the names are interchangeable).
    pub fn from_name(name: &str) -> Option<Ty> {
        Some(match name {
            "bool" => Ty::Bool,
            "char" => Ty::Char,
            "string" => Ty::Str,
            "decimal" => Ty::Decimal,
            "f32" => Ty::Float(32),
            "f64" | "float" => Ty::Float(64),
            "int" => Ty::Int(IntWidth::signed(64)),
            "uint" => Ty::Int(IntWidth::unsigned(64)),
            "byte" => Ty::Int(IntWidth::unsigned(8)),
            "()" => Ty::Unit,
            _ => {
                let (signed, digits) = match name.strip_prefix('i') {
                    Some(rest) => (true, rest),
                    None => match name.strip_prefix('u') {
                        Some(rest) => (false, rest),
                        None => return None,
                    },
                };
                let bits: u32 = digits.parse().ok()?;
                if !matches!(bits, 8 | 16 | 32 | 64 | 128) {
                    return None;
                }
                if bits == 128 && !signed {
                    return None;
                }
                Ty::Int(IntWidth { bits, signed })
            }
        })
    }

    /// Strips a reference layer (`Ref<Point>` -> `Point`), returning `self` for
    /// all other types so field, place, and method lookups share one helper.
    pub fn behind(&self) -> &Ty {
        match self {
            Ty::Ref(t) | Ty::MutRef(t) => t,
            other => other,
        }
    }

    /// Whether the value itself is a mutable view, directly or behind any
    /// number of `~` layers.
    pub fn is_borrowed_mut_or_opt(&self) -> bool {
        match self {
            Ty::MutRef(_) | Ty::MutSpan(_) | Ty::MutPtr(_) => true,
            Ty::Optional(inner, _) => inner.is_borrowed_mut_or_opt(),
            _ => false,
        }
    }

    /// Machine representation type: strips trace bounds and contract words that
    /// do not affect layout.
    ///
    /// Used as the specialization key so functions with different effect traces
    /// share one body. `no_capture` is preserved because it determines whether a
    /// closure carries an environment.
    pub fn machine(&self) -> Ty {
        match self {
            Ty::Fn(sig) => {
                let words = std::iter::once("no_capture")
                    .filter(|_| sig.has("no_capture"));
                Ty::Fn(FnType::new(
                    sig.params.iter().map(Ty::machine).collect(),
                    sig.result
                        .as_deref()
                        .map(|ty| Box::new(ty.machine())),
                    crate::contracts::ContractSpec::from_words(words),
                ))
            }
            Ty::Optional(t, faults) => {
                Ty::Optional(Box::new(t.machine()), faults.map(Ty::machine))
            }
            Ty::List(t) => Ty::List(Box::new(t.machine())),
            Ty::Span(t) => Ty::Span(Box::new(t.machine())),
            Ty::MutSpan(t) => Ty::MutSpan(Box::new(t.machine())),
            Ty::Ref(t) => Ty::Ref(Box::new(t.machine())),
            Ty::MutRef(t) => Ty::MutRef(Box::new(t.machine())),
            Ty::Ptr(t) => Ty::Ptr(Box::new(t.machine())),
            Ty::MutPtr(t) => Ty::MutPtr(Box::new(t.machine())),
            Ty::Map(k, v, kind) => {
                Ty::Map(Box::new(k.machine()), Box::new(v.machine()), *kind)
            }
            Ty::Data(name, args) => Ty::Data(
                name.clone(),
                args.iter().map(Ty::machine).collect(),
            ),
            other => other.clone(),
        }
    }

    /// Reports whether `self` mentions any type parameter (`None`) or the named one (`Some`).
    pub fn mentions_var(&self, name: Option<&str>) -> bool {
        match self {
            Ty::Var(v) => name.is_none_or(|want| v == want),
            Ty::Optional(t, faults) => {
                t.mentions_var(name)
                    || faults.iter().any(|atom| match atom {
                        FaultAtom::Type(ty) => ty.mentions_var(name),
                        FaultAtom::Var(v) => name.is_none_or(|want| v == want),
                        FaultAtom::Unnamed => false,
                    })
            }
            Ty::List(t)
            | Ty::Span(t)
            | Ty::MutSpan(t)
            | Ty::Ref(t)
            | Ty::MutRef(t)
            | Ty::Ptr(t)
            | Ty::MutPtr(t) => t.mentions_var(name),
            Ty::Map(k, v, _) => k.mentions_var(name) || v.mentions_var(name),
            Ty::Data(_, args) => {
                args.iter().any(|a| a.mentions_var(name))
            }
            Ty::Fn(sig) => {
                sig.params.iter().any(|p| p.mentions_var(name))
                    || sig
                        .result
                        .as_deref()
                        .is_some_and(|r| r.mentions_var(name))
            }
            _ => false,
        }
    }

    /// Returns a copy with all `(E)` effect trace variables erased recursively.
    pub fn erased_effects(&self) -> Self {
        match self {
            Ty::Fn(sig) => Ty::Fn(sig.erased_effects()),
            Ty::Optional(t, faults) => Ty::Optional(
                Box::new(t.erased_effects()),
                faults.map(Ty::erased_effects),
            ),
            Ty::List(t) => Ty::List(Box::new(t.erased_effects())),
            Ty::Span(t) => Ty::Span(Box::new(t.erased_effects())),
            Ty::MutSpan(t) => Ty::MutSpan(Box::new(t.erased_effects())),
            Ty::Ref(t) => Ty::Ref(Box::new(t.erased_effects())),
            Ty::MutRef(t) => Ty::MutRef(Box::new(t.erased_effects())),
            Ty::Ptr(t) => Ty::Ptr(Box::new(t.erased_effects())),
            Ty::MutPtr(t) => Ty::MutPtr(Box::new(t.erased_effects())),
            Ty::Map(k, v, kind) => {
                Ty::Map(Box::new(k.erased_effects()), Box::new(v.erased_effects()), *kind)
            }
            Ty::Data(name, args) => {
                Ty::Data(name.clone(), args.iter().map(Ty::erased_effects).collect())
            }
            other => other.clone(),
        }
    }

    pub fn name(&self) -> String {
        match self {
            Ty::Bool => "bool".to_string(),
            Ty::Int(w) => w.name(),
            Ty::Float(b) => format!("f{b}"),
            Ty::Decimal => "decimal".to_string(),
            Ty::Char => "char".to_string(),
            Ty::Str => "string".to_string(),
            Ty::Text => "Text".to_string(),
            Ty::Range(w) => format!("Range<{}>", w.name()),
            Ty::Optional(t, faults) => {
                let inner = match **t {
                    Ty::Optional(..) | Ty::Ptr(_) | Ty::MutPtr(_) | Ty::Fn(_) => {
                        format!("({})", t.name())
                    }
                    _ => t.name(),
                };
                if faults.is_unnamed_only() {
                    format!("~{inner}")
                } else {
                    format!("{inner} ~ {faults}")
                }
            }
            Ty::Enum(name) => name.clone(),
            Ty::Cause => "Cause".to_string(),
            Ty::Data(name, args) if args.is_empty() => name.clone(),
            Ty::Data(name, args) => {
                let shown: Vec<String> =
                    args.iter().map(|t| t.name()).collect();
                format!("{name}<{}>", shown.join(", "))
            }
            Ty::List(t) => format!("List<{}>", t.name()),
            Ty::Var(name) => name.clone(),
            Ty::Resource => "Resource".to_string(),
            Ty::Arena => "Arena".to_string(),
            Ty::Cell(name) => format!("Cell<{name}>"),
            Ty::Addr(name) => format!("Addr<{name}>"),
            Ty::Span(t) => format!("Span<{}>", t.name()),
            Ty::MutSpan(t) => format!("MutSpan<{}>", t.name()),
            Ty::Ref(t) => format!("Ref<{}>", t.name()),
            Ty::MutRef(t) => format!("MutRef<{}>", t.name()),
            Ty::Ptr(t) => format!("*{}", t.pointee_name()),
            Ty::MutPtr(t) => format!("*mut {}", t.pointee_name()),
            Ty::Map(k, v, kind) => {
                format!("{}<{}, {}>", kind.name(), k.name(), v.name())
            }
            Ty::Fn(signature) => signature.name(),
            Ty::Unit => "()".to_string(),
        }
    }

    /// `*(T ~ E)` and `*(() as T)` keep their brackets so neither `~ E` nor a
    /// trailing contract reattaches to an enclosing type.
    fn pointee_name(&self) -> String {
        match self {
            Ty::Fn(_) => format!("({})", self.name()),
            Ty::Optional(_, faults) if !faults.is_unnamed_only() => {
                format!("({})", self.name())
            }
            _ => self.name(),
        }
    }

    /// Full type key for specialization deduplication; nested function types retain trace bounds and `(E)` parameters.
    pub fn key(&self) -> String {
        match self {
            Ty::Optional(t, faults) if faults.is_unnamed_only() => {
                format!("~({})", t.key())
            }
            Ty::Optional(t, faults) => {
                format!("({}) ~ {}", t.key(), faults.key())
            }
            Ty::Data(name, args) if args.is_empty() => name.clone(),
            Ty::Data(name, args) => {
                let shown: Vec<String> =
                    args.iter().map(Ty::key).collect();
                format!("{name}<{}>", shown.join(", "))
            }
            Ty::List(t) => format!("List<{}>", t.key()),
            Ty::Span(t) => format!("Span<{}>", t.key()),
            Ty::MutSpan(t) => format!("MutSpan<{}>", t.key()),
            Ty::Ref(t) => format!("Ref<{}>", t.key()),
            Ty::MutRef(t) => format!("MutRef<{}>", t.key()),
            Ty::Ptr(t) => format!("*({})", t.key()),
            Ty::MutPtr(t) => format!("*mut ({})", t.key()),
            Ty::Map(k, v, kind) => {
                format!("{}<{}, {}>", kind.name(), k.key(), v.key())
            }
            Ty::Fn(signature) => signature.key(),
            other => other.name(),
        }
    }

    pub fn is_number(&self) -> bool {
        matches!(self, Ty::Int(_) | Ty::Float(_) | Ty::Decimal)
    }

    /// Reports whether `self` has an ordering relation.
    ///
    /// Equality applies to all comparable types, whereas ordering excludes
    /// booleans so no implicit `false < true` convention is required.
    pub fn is_ordered(&self) -> bool {
        matches!(
            self,
            Ty::Int(_)
                | Ty::Float(_)
                | Ty::Decimal
                | Ty::Char
                | Ty::Str
        )
    }

    /// Reports whether unary `-` is valid (unsigned integers have no negative values).
    pub fn is_signed_number(&self) -> bool {
        match self {
            Ty::Int(w) => w.signed,
            Ty::Float(_) | Ty::Decimal => true,
            _ => false,
        }
    }
}

/// Substitutes inferred type bindings into a resolved type.
pub fn substituted(ty: &Ty, bound: &HashMap<String, Ty>) -> Ty {
    substituted_with_effects(ty, bound, &crate::contracts::EffectSubst::new())
}

/// Substitutes both type bindings and call-edge effect symbols into `ty`.
pub fn substituted_with_effects(
    ty: &Ty,
    bound: &HashMap<String, Ty>,
    effects: &crate::contracts::EffectSubst,
) -> Ty {
    match ty {
        Ty::Var(name) => {
            bound.get(name).cloned().unwrap_or_else(|| ty.clone())
        }
        Ty::List(t) => Ty::List(Box::new(substituted_with_effects(
            t, bound, effects,
        ))),
        Ty::Optional(t, faults) => Ty::Optional(
            Box::new(substituted_with_effects(t, bound, effects)),
            faults.map(|ty| substituted_with_effects(ty, bound, effects)),
        ),
        Ty::Span(t) => Ty::Span(Box::new(substituted_with_effects(
            t, bound, effects,
        ))),
        Ty::MutSpan(t) => Ty::MutSpan(Box::new(substituted_with_effects(
            t, bound, effects,
        ))),
        Ty::Ref(t) => Ty::Ref(Box::new(substituted_with_effects(
            t, bound, effects,
        ))),
        Ty::MutRef(t) => Ty::MutRef(Box::new(substituted_with_effects(
            t, bound, effects,
        ))),
        Ty::Ptr(t) => Ty::Ptr(Box::new(substituted_with_effects(
            t, bound, effects,
        ))),
        Ty::MutPtr(t) => Ty::MutPtr(Box::new(substituted_with_effects(
            t, bound, effects,
        ))),
        Ty::Map(k, v, kind) => Ty::Map(
            Box::new(substituted_with_effects(k, bound, effects)),
            Box::new(substituted_with_effects(v, bound, effects)),
            *kind,
        ),
        Ty::Data(name, args) => Ty::Data(
            name.clone(),
            args.iter()
                .map(|arg| substituted_with_effects(arg, bound, effects))
                .collect(),
        ),
        Ty::Fn(sig) => Ty::Fn(sig.substitute(
            |ty| substituted_with_effects(ty, bound, effects),
            effects,
        )),
        other => other.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aliases_are_the_same_types() {
        assert_eq!(Ty::from_name("int"), Ty::from_name("i64"));
        assert_eq!(Ty::from_name("uint"), Ty::from_name("u64"));
        assert_eq!(Ty::from_name("byte"), Ty::from_name("u8"));
        assert_eq!(Ty::from_name("float"), Ty::from_name("f64"));
    }

    #[test]
    fn unknown_widths_are_rejected() {
        assert_eq!(Ty::from_name("i7"), None);
        assert_eq!(Ty::from_name("u256"), None);
        assert_eq!(Ty::from_name("zzz"), None);
    }

    #[test]
    fn bounds_are_what_they_should_be() {
        let i8 = IntWidth::signed(8);
        assert_eq!((i8.min(), i8.max()), (-128, 127));
        let u8 = IntWidth::unsigned(8);
        assert_eq!((u8.min(), u8.max()), (0, 255));
        assert!(i8.holds(127) && !i8.holds(128));
        assert!(u8.holds(255) && !u8.holds(-1));
    }
}
