//! Constants, optional layers, records, variants, and writes through a path.

use fortis_diagnostics::Span;
use fortis_graph::{MapKind, Part, Reg, Ty, UNPLACED};
use fortis_trap::Reason;

use super::body::{Body, Place, packed};
use super::fun::{I1, I64, i64v, yes};
use super::glue::{Glue, header, item};
use super::scalar::float_bits;
use super::types::{Field, Val, plain};
use crate::Error;
use crate::layout::ConstLit;
use crate::writer::{Binary, IntPred, LlvmTy, Value};

/// Whether reading the constant builds blocks the reader has to release.
pub(super) fn allocates(literal: &ConstLit) -> bool {
    match literal {
        ConstLit::Record(..) | ConstLit::Variant(..) => true,
        ConstLit::Some(inner) => allocates(inner),
        _ => false,
    }
}

/// Last part of `Enum.Variant` or `module::Enum::Variant`.
fn variant_name(name: &str) -> &str {
    name.rsplit(['.', ':']).next().unwrap_or(name)
}

impl<'a> Body<'a, '_> {
    // ---- constants ----

    pub fn literal(&mut self, text: &str, ty: Option<&Ty>, span: Span) -> Result<(Ty, Val), Error> {
        let invalid = || Error::new(format!("invalid literal {text:?}"));
        match text {
            "true" | "false" => return Ok((Ty::Bool, Val::One(Value::int(1, u8::from(text == "true"))))),
            "unit" => return Ok(self.none()),
            "empty" => {
                let ty = ty.map(plain).ok_or_else(invalid)?.clone();
                let sites = self.cx.unit.sites;
                let reason = [Reason::LetGo, Reason::FieldUnset].into_iter()
                    .find(|r| sites.index_of(span, *r).is_some()).unwrap_or(Reason::FieldUnset);
                let cause = self.cause(span, reason);
                let val = self.empty(&ty, &cause)?;
                return Ok((ty, val));
            }
            _ => {}
        }
        if text.len() >= 2 && text.starts_with('\'') && text.ends_with('\'') {
            let c = fortis_graph::parse_char_literal(text).ok_or_else(invalid)?;
            return Ok((Ty::Char, Val::One(Value::int(32, u32::from(c)))));
        }
        if text.len() >= 2 && text.starts_with('"') && text.ends_with('"') {
            return Ok((Ty::Str, Val::One(self.cx.text(&text[1..text.len() - 1]))));
        }
        let ty = match ty.map(plain) {
            Some(ty @ (Ty::Float(_) | Ty::Decimal | Ty::Int(_))) => ty.clone(),
            _ if text.contains('.') => Ty::Float(64),
            _ => Ty::Int(fortis_graph::IntWidth::signed(64)),
        };
        let val = match &ty {
            Ty::Float(bits) => {
                let n = if *bits == 32 {
                    f64::from(text.parse::<f32>().map_err(|_| invalid())?)
                } else {
                    text.parse().map_err(|_| invalid())?
                };
                Val::One(float(n, *bits))
            }
            Ty::Decimal => Val::Mem(self.decimal_literal(text)?),
            Ty::Int(w) => Val::One(Value::int(w.bits, text.parse::<i128>().map_err(|_| invalid())?)),
            _ => return Err(invalid()),
        };
        Ok((ty, val))
    }

    /// A constant evaluated before the program starts, rebuilt at its use.
    pub fn constant(&mut self, literal: &ConstLit, ty: &Ty) -> Result<Val, Error> {
        let mismatch = || Error::new(format!("constant {literal:?} is not {}", ty.name()));
        Ok(match (literal, ty) {
            (ConstLit::Int(n), Ty::Int(w)) => Val::One(Value::int(w.bits, n)),
            (ConstLit::Unsigned(n), Ty::Int(w)) => Val::One(Value::int(w.bits, n)),
            (ConstLit::Int(n), Ty::Resource) => Val::One(Value::int(64, n)),
            (ConstLit::Float(n), Ty::Float(bits)) => Val::One(float(*n, *bits)),
            (ConstLit::Decimal(units, scale), Ty::Decimal) => Val::Mem(self.decimal(*units, *scale)),
            (ConstLit::Bool(b), Ty::Bool) => Val::One(Value::int(1, u8::from(*b))),
            (ConstLit::Char(c), Ty::Char) => Val::One(Value::int(32, u32::from(*c))),
            (ConstLit::Text(text), Ty::Str) => Val::One(self.cx.text(text)),
            (ConstLit::Empty(cause), Ty::Optional(..)) => self.empty(ty, &Value::int(64, *cause as i64))?,
            (ConstLit::Some(inner), Ty::Optional(to, _)) => {
                let val = self.constant(inner, to)?;
                self.wrap(&val, ty, to)?
            }
            (ConstLit::Record(_, given), Ty::Data(..)) => {
                let fields = self.cx.types.fields(ty)?;
                let (whole, base) = self.blank(ty)?;
                for (literal, field) in given.iter().zip(&fields) {
                    let val = self.constant(literal, &field.ty)?;
                    self.fill(field, &base, &val)?;
                }
                whole
            }
            (ConstLit::Variant(_, case, given), Ty::Enum(_)) => {
                let (whole, at) = self.blank(ty)?;
                let fields = self.tagged(ty, *case as usize, &at)?;
                for (literal, field) in given.iter().zip(&fields) {
                    let val = self.constant(literal, &field.ty)?;
                    self.fill(field, &at, &val)?;
                }
                whole
            }
            _ => return Err(mismatch()),
        })
    }

    // ---- optional layers ----

    pub fn empty_maybe(&mut self, ty: &Ty, site: u32, span: Span) -> Result<Val, Error> {
        let sites = self.cx.unit.sites;
        let known = (site != UNPLACED).then(|| sites.entries().get(site as usize).and_then(|s| s.reason)).flatten();
        let reason = known.unwrap_or_else(|| {
            [Reason::LetGo, Reason::FieldUnset, Reason::NotFound, Reason::KeyNotFound].into_iter()
                .find(|r| sites.index_of(span, *r).is_some()).unwrap_or(Reason::FieldUnset)
        });
        self.empty(ty, &packed(reason, site))
    }

    pub fn wrap(&mut self, val: &Val, whole: &Ty, inner: &Ty) -> Result<Val, Error> {
        let size = self.cx.types.size(whole)?;
        let out = self.f.slot(size);
        self.f.zero(&out, size);
        self.f.store(&yes(), &out);
        let at = self.f.at(&out, 1);
        self.write(val, inner, &at)?;
        Ok(Val::Mem(out))
    }

    pub fn present(&mut self, reg: Reg) -> Result<Value, Error> {
        let (ty, val) = self.plain(reg)?;
        if !matches!(ty, Ty::Optional(..)) {
            return Err(Error::new(format!("{} has no presence", ty.name())));
        }
        let at = self.mem(&val, &ty)?;
        Ok(self.f.load(I1, &at))
    }

    pub fn inside(&mut self, reg: Reg) -> Result<(Ty, Val), Error> {
        let (ty, val) = self.plain(reg)?;
        let Ty::Optional(inner, _) = &ty else { return Ok((ty, val)) };
        let at = self.mem(&val, &ty)?;
        let at = self.f.at(&at, 1);
        let val = self.read(inner, &at)?;
        Ok(((**inner).clone(), val))
    }

    // ---- records and variants ----

    /// Zeroed room for a record or variant, and the address of its fields.
    fn blank(&mut self, ty: &Ty) -> Result<(Val, Value), Error> {
        if self.cx.types.handle(ty) {
            let size = self.cx.object_size(ty)?;
            let block = self.f.call(LlvmTy::Ptr, "@fortis_alloc", &[i64v(i64::from(size))]);
            self.f.zero(&block, size);
            return Ok((Val::One(block.clone()), block));
        }
        let size = self.cx.types.size(ty)?;
        let at = self.f.slot(size);
        self.f.zero(&at, size);
        Ok((Val::Mem(at.clone()), at))
    }

    /// Stores an owned value into a field of raw bytes.
    fn fill(&mut self, field: &Field, base: &Value, val: &Val) -> Result<(), Error> {
        let at = self.f.at(base, field.offset);
        if field.boxed {
            let from = self.mem(val, &field.ty)?;
            return self.cx.enbox(&mut self.f, &field.ty, &at, &from);
        }
        self.write(val, &field.ty, &at)
    }

    fn tagged(&mut self, ty: &Ty, case: usize, at: &Value) -> Result<Vec<Field>, Error> {
        if let Some(tag) = self.cx.types.tag(ty)? {
            self.f.store(&Value::new(tag, case), at);
        }
        Ok(self.cx.types.cases(ty)?.swap_remove(case).fields)
    }

    fn default(&mut self, owners: &[&str], field: &Field, span: Span) -> Result<Val, Error> {
        let Some(name) = owners.iter().find_map(|o| self.cx.unit.defaults.get(&format!("{o}.{}", field.name))) else {
            if matches!(field.ty, Ty::Optional(..)) {
                return self.empty(&field.ty, &packed(Reason::FieldUnset, UNPLACED));
            }
            return Err(Error::new(format!("no default for {}.{}", owners[0], field.name)));
        };
        let name = name.clone();
        let (ty, val) = self.call_body(&name, &[], Some(span))?;
        self.coerce(&ty, val, &field.ty)
    }

    /// Fields given by name, the rest from their declared defaults.
    pub fn record(&mut self, name: &str, given: &[(String, Reg)], ty: &Ty, span: Span) -> Result<Val, Error> {
        let fields = self.cx.types.fields(ty)?;
        let mut vals = Vec::new();
        for (name, reg) in given {
            let field = fields.iter().find(|f| f.name == *name)
                .ok_or_else(|| Error::new(format!("no field {name} in {}", ty.name())))?;
            let val = self.consume(*reg, &field.ty)?;
            vals.push((name, self.snapshot(&val, &field.ty)?));
        }
        let (whole, base) = self.blank(ty)?;
        let target = self.target().unwrap_or(name);
        for field in &fields {
            let val = match vals.iter().find(|(n, _)| **n == field.name) {
                Some((_, val)) => val.clone(),
                None => self.default(&[target, name], field, span)?,
            };
            self.fill(field, &base, &val)?;
        }
        Ok(whole)
    }

    pub fn variant(&mut self, name: &str, given: &[(String, Reg)], ty: &Ty, span: Span) -> Result<Val, Error> {
        let Ty::Enum(owner) = ty else { return Err(Error::new(format!("{} is not an enum", ty.name()))) };
        let case = self.case_index(ty, name)?;
        let mut vals = Vec::new();
        let fields = self.cx.types.cases(ty)?.swap_remove(case).fields;
        for (name, reg) in given {
            let field = fields.iter().find(|f| f.name == *name)
                .ok_or_else(|| Error::new(format!("no payload {name} in {}", ty.name())))?;
            let val = self.consume(*reg, &field.ty)?;
            vals.push((name, self.snapshot(&val, &field.ty)?));
        }
        let (whole, at) = self.blank(ty)?;
        self.tagged(ty, case, &at)?;
        let owner = format!("{owner}.{}", variant_name(name));
        for field in &fields {
            let val = match vals.iter().find(|(n, _)| **n == field.name) {
                Some((_, val)) => val.clone(),
                None => self.default(&[&owner], field, span)?,
            };
            self.fill(field, &at, &val)?;
        }
        Ok(whole)
    }

    fn case_index(&mut self, ty: &Ty, name: &str) -> Result<usize, Error> {
        let name = variant_name(name);
        self.cx.types.cases(ty)?.iter().position(|c| c.name == name)
            .ok_or_else(|| Error::new(format!("no variant {name} in {}", ty.name())))
    }

    pub fn is_variant(&mut self, reg: Reg, name: &str) -> Result<Value, Error> {
        let (ty, val) = self.plain(reg)?;
        let case = self.case_index(&ty, name)?;
        let Some(tag) = self.cx.types.tag(&ty)? else { return Ok(yes()) };
        let at = self.mem(&val, &ty)?;
        let held = self.f.load(tag.clone(), &at);
        Ok(self.f.icmp(IntPred::Eq, &held, &Value::new(tag, case)))
    }

    /// Reads a field. A field of a fresh value has no place, so it is read from
    /// the bytes at hand.
    pub fn field(&mut self, base: Reg, name: &str) -> Result<(Ty, Val), Error> {
        let (mut ty, mut val) = self.plain(base)?;
        while let Ty::Ptr(inner) | Ty::MutPtr(inner) = ty {
            let Val::One(at) = val else { return Err(Error::new("a pointer is not in a register")) };
            ty = *inner;
            val = self.read(&ty, &at)?;
        }
        if matches!(ty, Ty::Span(_) | Ty::MutSpan(_)) && name == "len" {
            let at = self.mem(&val, &ty)?;
            let at = self.f.at(&at, 8);
            return Ok((Ty::Int(fortis_graph::IntWidth::signed(64)), Val::One(self.f.load(I64, &at))));
        }
        let field = self.field_info(&ty, name)?;
        let from = match (&val, self.cx.types.handle(&ty)) {
            (Val::One(head), true) => head.clone(),
            _ => self.mem(&val, &ty)?,
        };
        let at = self.f.at(&from, field.offset);
        if !field.boxed {
            let val = self.read(&field.ty, &at)?;
            return Ok((field.ty, val));
        }
        let size = self.cx.types.size(&field.ty)?;
        let room = self.f.slot(size);
        self.cx.unbox(&mut self.f, &field.ty, &at, &room)?;
        Ok((field.ty, Val::Mem(room)))
    }

    // ---- writes along a path ----

    /// Type of the part a path leads to.
    fn leaf(&mut self, ty: &Ty, path: &[Part]) -> Result<Ty, Error> {
        let mut ty = ty.clone();
        for part in path {
            while let Ty::Ptr(inner) | Ty::MutPtr(inner) | Ty::Ref(inner) | Ty::MutRef(inner) = ty {
                ty = *inner;
            }
            ty = match (part, &ty) {
                (Part::Field(name), _) => self.field_info(&ty, name)?.ty,
                (Part::Index(_), Ty::List(item) | Ty::Map(_, item, _)) => (**item).clone(),
                _ => return Err(Error::new(format!("no part of {} at {part:?}", ty.name()))),
            };
        }
        Ok(ty)
    }

    /// Replaces the part of the value at `place` that `path` leads to.
    pub fn assign(&mut self, mut ty: Ty, mut place: Place, path: &[Part], value: Reg, span: Span) -> Result<(), Error> {
        let leaf = self.leaf(&ty, path)?;
        let val = self.consume(value, &leaf)?;
        let val = self.snapshot(&val, &leaf)?;
        for (i, part) in path.iter().enumerate() {
            while let Ty::Ref(inner) | Ty::MutRef(inner) = ty {
                place.at = self.f.load(LlvmTy::Ptr, &place.at);
                ty = *inner;
            }
            (ty, place) = self.through_pointer(ty, place);
            (ty, place) = match part {
                Part::Field(name) => self.field_place(&ty, place, name, true)?,
                Part::Index(at) if i + 1 == path.len() && matches!(ty, Ty::Map(..)) => {
                    let Ty::Map(key, _, _) = &ty else { unreachable!("matched above") };
                    let head = self.f.load(LlvmTy::Ptr, &place.at);
                    let key = self.consume(*at, key)?;
                    return self.put(&ty, &head, &key, &val);
                }
                Part::Index(at) => self.item_place(&ty, place, *at, Some(span))?,
            };
        }
        self.cx.drop_at(&mut self.f, &leaf, &place.at)?;
        self.write(&val, &leaf, &place.at)
    }

    /// Place of a list element or map value; `check` names the failing operation.
    pub fn item_place(&mut self, ty: &Ty, from: Place, at: Reg, check: Option<Span>) -> Result<(Ty, Place), Error> {
        let head = self.f.load(LlvmTy::Ptr, &from.at);
        let (item, at) = self.element(ty, &head, at, check)?;
        Ok((item, Place { at, root: from.root.behind() }))
    }

    /// Address of the element `at` selects behind a collection handle.
    pub fn element(&mut self, ty: &Ty, head: &Value, at: Reg, check: Option<Span>) -> Result<(Ty, Value), Error> {
        if let Ty::Map(key, value, _) = ty {
            let want = self.value(at, key)?;
            let i = self.cx.find(&mut self.f, ty, head, &want)?;
            if let Some(span) = check {
                let missing = self.f.icmp(IntPred::Slt, &i, &i64v(0));
                self.guard(&missing, span, Reason::KeyNotFound)?;
            }
            let entry = self.cx.entry(&mut self.f, ty, head, &i)?;
            let off = self.cx.types.size(key)?;
            return Ok(((**value).clone(), self.f.at(&entry, u64::from(off))));
        }
        let Ty::List(inner) = ty else { return Err(Error::new(format!("{} has no elements", ty.name()))) };
        let stride = self.cx.item_stride(ty)?;
        let (count, items) = header(&mut self.f, head);
        let i = self.index(at)?;
        if let Some(span) = check {
            let bad = self.f.icmp(IntPred::Uge, &i, &count);
            self.guard_index(&bad, span, at, &count)?;
        }
        Ok(((**inner).clone(), item(&mut self.f, &items, &i, stride)))
    }

    /// `m[key] = value`: an existing key keeps its position.
    pub fn put(&mut self, ty: &Ty, head: &Value, key: &Val, val: &Val) -> Result<(), Error> {
        let Ty::Map(_, val_ty, _) = ty else { return Err(Error::new(format!("{} is not a map", ty.name()))) };
        let old = self.swap(ty, head, key, val)?;
        let present = self.f.load(I1, &old);
        self.f.when(&present, |f| {
            let at = f.at(&old, 1);
            self.cx.drop_at(f, val_ty, &at)
        })
    }

    /// Puts an entry and leaves the previous value in the returned `~V` bytes.
    pub fn swap(&mut self, ty: &Ty, head: &Value, key: &Val, val: &Val) -> Result<Value, Error> {
        let Ty::Map(key_ty, val_ty, kind) = ty else { return Err(Error::new(format!("{} is not a map", ty.name()))) };
        let kind = *kind;
        let key = self.snapshot(key, key_ty)?;
        let key = self.mem(&key, key_ty)?;
        let val = self.mem(val, val_ty)?;
        let (key_size, val_size) = (self.cx.types.size(key_ty)?, self.cx.types.size(val_ty)?);
        let stride = self.cx.item_stride(ty)?;
        let size = self.cx.types.size(&Ty::optional(val_ty.clone()))?;
        let old = self.f.slot(size);
        self.f.zero(&old, size);
        let i = self.cx.find(&mut self.f, ty, head, &Val::Mem(key.clone()))?;
        let found = self.f.icmp(IntPred::Sge, &i, &i64v(0));
        let missing = self.f.not(&found);
        self.f.when(&found, |f| {
            let entry = self.cx.entry(f, ty, head, &i)?;
            let at = f.at(&entry, u64::from(key_size));
            let into = f.at(&old, 1);
            f.copy(&into, &at, val_size);
            f.copy(&at, &val, val_size);
            f.store(&yes(), &old);
            self.cx.drop_at(f, key_ty, &key)
        })?;
        let hash_fn = matches!(kind, MapKind::Hash).then(|| {
            let hash_name = self.cx.glue(Glue::Hash, key_ty);
            Value::new(LlvmTy::Ptr, hash_name)
        });
        self.f.when(&missing, |f| {
            let entry = match kind {
                MapKind::Hash => f.call(LlvmTy::Ptr, "@ft.list_push", &[
                    head.clone(), i64v(i64::from(stride)),
                ]),
                MapKind::Tree => {
                    let rank = f.bin(Binary::Xor, &i, &i64v(-1));
                    f.call(LlvmTy::Ptr, "@fortis_tree_insert", &[
                        head.clone(), rank, i64v(i64::from(stride)),
                    ])
                }
            };
            f.copy(&entry, &key, key_size);
            let at = f.at(&entry, u64::from(key_size));
            f.copy(&at, &val, val_size);
            let cause = f.at(&old, 1);
            f.store(&packed(Reason::KeyNotFound, UNPLACED), &cause);
            if let Some(hash_fn) = hash_fn {
                f.call(LlvmTy::Void, "@ft.map_insert", &[
                    head.clone(), i64v(i64::from(stride)), hash_fn,
                ]);
            }
        });
        Ok(old)
    }
}

fn float(n: f64, bits: u32) -> Value {
    if bits == 32 {
        // LLVM spells a float constant by the double with the same value.
        Value::new(LlvmTy::F32, float_bits(f64::from(n as f32)))
    } else {
        Value::new(LlvmTy::F64, float_bits(n))
    }
}
