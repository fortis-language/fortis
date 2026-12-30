//! Per-type helpers: release, deep copy, equality, and printing.

use fortis_graph::{MapKind, Ty};
use fortis_trap::NAMED_FAULT;

use super::Cx;
use super::fun::{Fun, I1, I64, i64v, no, null, yes};
use super::types::{Field, Val, plain};
use crate::Error;
use crate::writer::{Binary, Cast, FloatPred, IntPred, LlvmTy, Value};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Glue {
    Drop,
    Copy,
    Eq,
    KeyEq,
    Hash,
    Show,
    Cmp,
}

fn ptr(name: &str) -> Value {
    Value::new(LlvmTy::Ptr, name)
}

/// Length and items of a list or map header.
pub(super) fn header(f: &mut Fun, head: &Value) -> (Value, Value) {
    let count = f.load(I64, head);
    let place = f.at(head, 16);
    let items = f.load(LlvmTy::Ptr, &place);
    (count, items)
}

pub(super) fn item(f: &mut Fun, items: &Value, i: &Value, stride: u32) -> Value {
    let by = f.bin(Binary::Mul, i, &i64v(i64::from(stride)));
    f.idx(items, &by)
}

/// Named-fault code carried in a cause at offset 1 of an optional slot.
pub(super) fn cause_code(f: &mut Fun, slot: &Value) -> Value {
    let at = f.at(slot, 1);
    let cause = f.load(I64, &at);
    f.bin(Binary::Lshr, &cause, &i64v(48))
}

/// Whether a boxed `~T` field points at a block. Absence is `cause << 1 | 1`.
fn boxed_live(f: &mut Fun, held: &Value) -> Value {
    let bits = f.cast(Cast::Ptrtoint, held, I64);
    let low = f.bin(Binary::And, &bits, &i64v(1));
    let even = f.icmp(IntPred::Eq, &low, &i64v(0));
    let some = f.icmp(IntPred::Ne, &bits, &i64v(0));
    f.bin(Binary::And, &even, &some)
}

impl Cx<'_> {
    /// Codes and types of the named faults of an optional type.
    pub(super) fn named_codes(&mut self, ty: &Ty) -> Result<Vec<(u16, Ty)>, Error> {
        let Ty::Optional(_, faults) = ty else {
            return Ok(Vec::new());
        };
        let mut out = Vec::new();
        for atom in faults.types() {
            let code = self.fault_code(atom)?;
            out.push((code, atom.clone()));
        }
        Ok(out)
    }

    pub fn glue(&mut self, which: Glue, ty: &Ty) -> String {
        let id = self.known.iter().position(|k| k == ty).unwrap_or_else(|| {
            self.known.push(ty.clone());
            self.known.len() - 1
        });
        if self.requested.insert((which, id)) {
            self.pending.push((which, id));
        }
        format!("@ft.{}.{id}", match which {
            Glue::Drop => "drop", Glue::Copy => "copy", Glue::Eq => "eq",
            Glue::KeyEq => "keyeq", Glue::Hash => "hash", Glue::Show => "show",
            Glue::Cmp => "cmp",
        })
    }

    /// Generates every helper requested so far, including those they request.
    pub fn generate(&mut self) -> Result<(), Error> {
        while let Some((which, id)) = self.pending.pop() {
            let ty = self.known[id].clone();
            let mut f = Fun::new(0);
            let (name, params, result) = match which {
                Glue::Drop => {
                    self.drop_body(&mut f, &ty)?;
                    ("drop", "ptr %p", "void")
                }
                Glue::Copy => {
                    self.copy_body(&mut f, &ty)?;
                    ("copy", "ptr %to, ptr %p", "void")
                }
                Glue::Eq => {
                    self.eq_body_with(&mut f, &ty, false)?;
                    ("eq", "ptr %p, ptr %q, i32 %site", "i1")
                }
                Glue::KeyEq => {
                    self.eq_body_with(&mut f, &ty, true)?;
                    ("keyeq", "ptr %p, ptr %q", "i1")
                }
                Glue::Hash => {
                    self.hash_body(&mut f, &ty)?;
                    ("hash", "ptr %p, i64 %state", "i64")
                }
                Glue::Show => {
                    self.show_body(&mut f, &ty)?;
                    ("show", "ptr %sink, ptr %p, i1 %inside", "void")
                }
                Glue::Cmp => {
                    self.cmp_body(&mut f, &ty)?;
                    ("cmp", "ptr %p, ptr %q", "i32")
                }
            };
            match which {
                Glue::Eq | Glue::KeyEq => f.w.ret(Some(&yes())),
                Glue::Hash | Glue::Cmp => {}
                _ => f.w.ret(None),
            }
            self.out.push_str(&f.finish(&format!("{result} @ft.{name}.{id}({params})")));
        }
        Ok(())
    }

    /// Releases what the value at `at` owns. The bytes themselves stay.
    pub fn drop_at(&mut self, f: &mut Fun, ty: &Ty, at: &Value) -> Result<(), Error> {
        if !self.types.owns(ty)? {
            return Ok(());
        }
        if matches!(ty, Ty::Str) {
            let held = f.load(LlvmTy::Ptr, at);
            f.call(LlvmTy::Void, "@fortis_free", &[held]);
        } else {
            let name = self.glue(Glue::Drop, ty);
            f.call(LlvmTy::Void, &name, std::slice::from_ref(at));
        }
        Ok(())
    }

    /// Writes an independent copy of the value at `from` into raw bytes at `to`.
    pub fn copy_at(&mut self, f: &mut Fun, ty: &Ty, to: &Value, from: &Value) -> Result<(), Error> {
        if !self.types.owns(ty)? {
            let size = self.types.size(ty)?;
            f.copy(to, from, size);
        } else if matches!(ty, Ty::Str) {
            let held = f.load(LlvmTy::Ptr, from);
            let new = f.call(LlvmTy::Ptr, "@ft.text_copy", &[held]);
            f.store(&new, to);
        } else {
            let name = self.glue(Glue::Copy, ty);
            f.call(LlvmTy::Void, &name, &[to.clone(), from.clone()]);
        }
        Ok(())
    }

    /// Structural equality. `site` is reported when decimal scales cannot align.
    pub fn eq_at(&mut self, f: &mut Fun, ty: &Ty, a: &Value, b: &Value, site: &Value) -> Result<Value, Error> {
        self.eq_at_with(f, ty, a, b, site, false)
    }

    fn eq_at_with(
        &mut self,
        f: &mut Fun,
        ty: &Ty,
        a: &Value,
        b: &Value,
        site: &Value,
        total: bool,
    ) -> Result<Value, Error> {
        if total && matches!(ty, Ty::Decimal) {
            return Ok(f.call(I1, "@ft.dec_key_eq", &[a.clone(), b.clone()]));
        }
        Ok(match ty {
            Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Resource | Ty::Cell(_) | Ty::Addr(_) | Ty::Ptr(_) | Ty::MutPtr(_) => {
                let as_ty = self.types.scalar(ty)?.unwrap_or(I64);
                let (x, y) = (f.load(as_ty.clone(), a), f.load(as_ty, b));
                f.icmp(IntPred::Eq, &x, &y)
            }
            Ty::Float(bits) => {
                let as_ty = if *bits == 32 { LlvmTy::F32 } else { LlvmTy::F64 };
                let (x, y) = (f.load(as_ty.clone(), a), f.load(as_ty, b));
                f.fcmp(FloatPred::Oeq, &x, &y)
            }
            Ty::Str => {
                let (x, y) = (f.load(LlvmTy::Ptr, a), f.load(LlvmTy::Ptr, b));
                f.call(I1, "@ft.text_eq", &[x, y])
            }
            Ty::Unit => yes(),
            Ty::Ref(inner) | Ty::MutRef(inner) => {
                let (x, y) = (f.load(LlvmTy::Ptr, a), f.load(LlvmTy::Ptr, b));
                self.eq_at_with(f, inner, &x, &y, site, total)?
            }
            _ => {
                let name = if total {
                    self.glue(Glue::KeyEq, ty)
                } else {
                    self.glue(Glue::Eq, ty)
                };
                if total {
                    f.call(I1, &name, &[a.clone(), b.clone()])
                } else {
                    f.call(I1, &name, &[a.clone(), b.clone(), site.clone()])
                }
            }
        })
    }

    pub fn show_at(&mut self, f: &mut Fun, ty: &Ty, sink: &Value, at: &Value, inside: &Value) -> Result<(), Error> {
        match ty {
            Ty::Unit => {}
            Ty::Ref(inner) | Ty::MutRef(inner) | Ty::Ptr(inner) | Ty::MutPtr(inner) => {
                let to = f.load(LlvmTy::Ptr, at);
                self.show_at(f, inner, sink, &to, inside)?;
            }
            _ if self.types.scalar(ty)?.is_some() && !self.types.handle(ty) => {
                let as_ty = self.types.scalar(ty)?.unwrap_or(I64);
                let held = f.load(as_ty, at);
                self.show_scalar(f, ty, sink, &held, inside)?;
            }
            Ty::Decimal => {
                f.call(LlvmTy::Void, "@ft.put_decimal", &[sink.clone(), at.clone()]);
            }
            _ => {
                let name = self.glue(Glue::Show, ty);
                f.call(LlvmTy::Void, &name, &[sink.clone(), at.clone(), inside.clone()]);
            }
        }
        Ok(())
    }

    /// Fieldless variants use a table of names instead of one block per tag.
    fn put_enum_name(&mut self, f: &mut Fun, sink: &Value, at: &Value, tag: LlvmTy, name: &str, cases: &[super::types::Case]) {
        let symbol = format!("@enames{}", self.out.len());
        let mut bytes = Vec::new();
        let mut offsets = Vec::new();
        for case in cases {
            let text = format!("{name}::{}", case.name);
            offsets.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
            bytes.extend_from_slice(&(text.len() as u64).to_le_bytes());
            bytes.extend_from_slice(text.as_bytes());
            bytes.resize(bytes.len().next_multiple_of(8), 0);
        }
        self.out.push_str(&format!(
            "{symbol} = private constant [{} x i8] {}, align 8\n             {symbol}.offsets = private constant [{} x i8] {}, align 8\n",
            bytes.len(), crate::writer::byte_literal(&bytes),
            offsets.len(), crate::writer::byte_literal(&offsets),
        ));
        let idx = f.load(tag, at);
        let idx = f.cast(Cast::Zext, &idx, I64);
        let table = ptr(&format!("{symbol}.offsets"));
        let idx = f.w.gep(&I64, &table, &[idx]).into();
        let offset = f.load(I64, &idx);
        let raw = f.idx(&ptr(&symbol), &offset);
        let tagged = f.at(&raw, 1);
        f.call(LlvmTy::Void, "@ft.put", &[sink.clone(), tagged]);
    }

    pub fn put(&mut self, f: &mut Fun, sink: &Value, text: &str) {
        let text = self.text(text);
        f.call(LlvmTy::Void, "@ft.put", &[sink.clone(), text]);
    }

    pub fn show_scalar(&mut self, f: &mut Fun, ty: &Ty, sink: &Value, v: &Value, inside: &Value) -> Result<(), Error> {
        let (name, arg) = match ty {
            Ty::Int(w) if w.bits == 128 => ("@ft.put_wide", v.clone()),
            Ty::Int(w) if w.bits == 64 && !w.signed => {
                f.call(LlvmTy::Void, "@ft.put_u64", &[sink.clone(), v.clone(), no()]);
                return Ok(());
            }
            Ty::Int(w) => {
                let wide = if w.bits < 64 {
                    f.cast(if w.signed { Cast::Sext } else { Cast::Zext }, v, I64)
                } else {
                    v.clone()
                };
                ("@ft.put_i64", wide)
            }
            Ty::Float(32) => ("@ft.put_float", f.cast(Cast::Fpext, v, LlvmTy::F64)),
            Ty::Float(_) => ("@ft.put_float", v.clone()),
            Ty::Bool => {
                let (t, n) = (self.text("true"), self.text("false"));
                ("@ft.put", f.pick(v, &t, &n))
            }
            Ty::Str | Ty::Char => {
                let is_str = matches!(ty, Ty::Str);
                let (plain, quoted) = if is_str {
                    ("@ft.put", "@ft.put_quoted")
                } else {
                    ("@ft.put_char", "@ft.put_quoted_char")
                };
                let mut quoted_args = vec![sink.clone(), v.clone()];
                if is_str {
                    quoted_args.push(Value::int(8, 34));
                }
                if inside.name != "0" {
                    f.when(inside, |f| f.call(LlvmTy::Void, quoted, &quoted_args));
                }
                if inside.name != "1" {
                    let top = f.not(inside);
                    f.when(&top, |f| f.call(LlvmTy::Void, plain, &[sink.clone(), v.clone()]));
                }
                return Ok(());
            }
            Ty::Cause => {
                self.causes = true;
                ("@ft.put_cause", v.clone())
            }
            Ty::Resource => {
                self.put(f, sink, "bytes(");
                f.call(LlvmTy::Void, "@ft.put_i64", &[sink.clone(), v.clone()]);
                self.put(f, sink, ")");
                return Ok(());
            }
            Ty::Arena => {
                self.put(f, sink, "arena");
                return Ok(());
            }
            Ty::Cell(name) => {
                self.put(f, sink, &format!("cell {name}"));
                return Ok(());
            }
            Ty::Addr(name) => {
                self.put(f, sink, &format!("Addr<{name}>("));
                let slot = f.bin(Binary::Lshr, v, &i64v(32));
                f.call(LlvmTy::Void, "@ft.put_i64", &[sink.clone(), slot]);
                self.put(f, sink, ":");
                let generation = f.bin(Binary::And, v, &i64v(0xffff_ffff));
                f.call(LlvmTy::Void, "@ft.put_i64", &[sink.clone(), generation]);
                self.put(f, sink, ")");
                return Ok(());
            }
            _ => return Err(Error::new(format!("cannot print {}", ty.name()))),
        };
        f.call(LlvmTy::Void, name, &[sink.clone(), arg]);
        Ok(())
    }

    /// Copies a boxed `~T` field into plain bytes. The block keeps ownership.
    pub fn unbox(&mut self, f: &mut Fun, ty: &Ty, field: &Value, to: &Value) -> Result<(), Error> {
        let size = self.types.size(ty)?;
        let held = f.load(LlvmTy::Ptr, field);
        let bits = f.cast(Cast::Ptrtoint, &held, I64);
        let cause = f.bin(Binary::Lshr, &bits, &i64v(1));
        f.zero(to, size);
        let at = f.at(to, 1);
        f.store(&cause, &at);
        let live = boxed_live(f, &held);
        f.when(&live, |f| f.copy(to, &held, size));
        Ok(())
    }

    /// Moves plain `~T` bytes into a boxed field.
    pub fn enbox(&mut self, f: &mut Fun, ty: &Ty, field: &Value, from: &Value) -> Result<(), Error> {
        let size = self.types.size(ty)?;
        let at = f.at(from, 1);
        let cause = f.load(I64, &at);
        let twice = f.bin(Binary::Shl, &cause, &i64v(1));
        let tagged = f.bin(Binary::Or, &twice, &i64v(1));
        let absent = f.cast(Cast::Inttoptr, &tagged, LlvmTy::Ptr);
        f.store(&absent, field);
        let present = f.load(I1, from);
        f.when(&present, |f| {
            let block = f.call(LlvmTy::Ptr, "@fortis_alloc", &[i64v(i64::from(size))]);
            f.copy(&block, from, size);
            f.store(&block, field);
        });
        Ok(())
    }

    pub fn drop_field(&mut self, f: &mut Fun, field: &Field, at: &Value) -> Result<(), Error> {
        if !field.boxed {
            return self.drop_at(f, &field.ty, at);
        }
        let held = f.load(LlvmTy::Ptr, at);
        let live = boxed_live(f, &held);
        f.when(&live, |f| {
            self.drop_at(f, &field.ty, &held)?;
            f.call(LlvmTy::Void, "@fortis_free", std::slice::from_ref(&held));
            Ok(())
        })
    }

    fn copy_field(&mut self, f: &mut Fun, field: &Field, to: &Value, from: &Value) -> Result<(), Error> {
        if !field.boxed {
            return self.copy_at(f, &field.ty, to, from);
        }
        let size = self.types.size(&field.ty)?;
        let held = f.load(LlvmTy::Ptr, from);
        f.store(&held, to);
        let live = boxed_live(f, &held);
        f.when(&live, |f| {
            let block = f.call(LlvmTy::Ptr, "@fortis_alloc", &[i64v(i64::from(size))]);
            self.copy_at(f, &field.ty, &block, &held)?;
            f.store(&block, to);
            Ok(())
        })
    }

    /// Address of plain bytes holding the field, unboxing it when necessary.
    fn field_view(&mut self, f: &mut Fun, field: &Field, base: &Value) -> Result<Value, Error> {
        let at = f.at(base, field.offset);
        if !field.boxed {
            return Ok(at);
        }
        let size = self.types.size(&field.ty)?;
        let room = f.slot(size);
        self.unbox(f, &field.ty, &at, &room)?;
        Ok(room)
    }

    /// Runs `each` once per variant with fields, selected by the tag at `at`.
    pub fn by_case(
        &mut self, f: &mut Fun, ty: &Ty, at: &Value, all: bool,
        mut each: impl FnMut(&mut Self, &mut Fun, &super::types::Case) -> Result<(), Error>,
    ) -> Result<(), Error> {
        let cases = self.types.cases(ty)?;
        let Some(tag) = self.types.tag(ty)? else {
            return cases.first().map_or(Ok(()), |c| each(self, f, c));
        };
        let held = f.load(tag.clone(), at);
        let after = f.w.fresh_label();
        let arms = cases.iter().enumerate().filter(|(_, c)| all || !c.fields.is_empty())
            .map(|(i, c)| (Value::new(tag.clone(), i), f.w.fresh_label(), c)).collect::<Vec<_>>();
        let table = arms.iter().map(|(v, l, _)| (v.clone(), *l)).collect::<Vec<_>>();
        f.w.switch(&held, after, &table);
        for (_, label, case) in arms {
            f.w.block(label);
            each(self, f, case)?;
            f.w.br(after);
        }
        f.w.block(after);
        Ok(())
    }

    /// Returns early when the handle at `p` was moved away.
    fn live_handle(&mut self, f: &mut Fun) -> Value {
        let head = f.load(LlvmTy::Ptr, &ptr("%p"));
        let gone = f.is_null(&head);
        f.when(&gone, |f| {
            f.w.ret(None);
            let dead = f.w.fresh_label();
            f.w.block(dead);
        });
        head
    }

    fn drop_body(&mut self, f: &mut Fun, ty: &Ty) -> Result<(), Error> {
        let p = ptr("%p");
        match ty {
            Ty::Str => self.drop_at(f, ty, &p)?,
            Ty::Map(_, _, MapKind::Tree) => {
                let head = self.live_handle(f);
                let count = f.load(I64, &head);
                let parts = self.item_parts(ty)?;
                let mut owns = false;
                for (t, _) in &parts {
                    owns |= self.types.owns(t)?;
                }
                if owns {
                    f.each(&count, |f, i| {
                        let at = self.entry(f, ty, &head, i)?;
                        for (t, off) in &parts {
                            let part = f.at(&at, *off);
                            self.drop_at(f, t, &part)?;
                        }
                        Ok::<_, Error>(())
                    })?;
                }
                f.call(LlvmTy::Void, "@fortis_tree_free", &[head]);
            }
            Ty::List(_) | Ty::Map(_, _, MapKind::Hash) => {
                let head = self.live_handle(f);
                let (count, items) = header(f, &head);
                let parts = self.item_parts(ty)?;
                let stride = self.item_stride(ty)?;
                let mut owns = false;
                for (t, _) in &parts {
                    owns |= self.types.owns(t)?;
                }
                if owns {
                    f.each(&count, |f, i| {
                        let at = item(f, &items, i, stride);
                        for (t, off) in &parts {
                            let part = f.at(&at, *off);
                            self.drop_at(f, t, &part)?;
                        }
                        Ok::<_, Error>(())
                    })?;
                }
                if matches!(ty, Ty::Map(..)) {
                    let slots_at = f.at(&head, 24);
                    let slots = f.load(LlvmTy::Ptr, &slots_at);
                    f.call(LlvmTy::Void, "@fortis_free", &[slots]);
                }
                f.call(LlvmTy::Void, "@fortis_free", &[items]);
                f.call(LlvmTy::Void, "@fortis_free", &[head]);
            }
            Ty::Fn(_) => {
                let place = f.at(&p, 8);
                let env = f.load(LlvmTy::Ptr, &place);
                let none = f.is_null(&env);
                let some = f.not(&none);
                f.when(&some, |f| {
                    let release = f.load(LlvmTy::Ptr, &env);
                    f.call(LlvmTy::Void, &release.name, std::slice::from_ref(&env));
                    f.call(LlvmTy::Void, "@fortis_free", &[env]);
                });
            }
            Ty::Optional(inner, faults) => {
                let present = f.load(I1, &p);
                let absent = f.not(&present);
                f.when(&present, |f| {
                    let at = f.at(&p, 1);
                    self.drop_at(f, inner, &at)
                })?;
                if !faults.is_unnamed_only() {
                    let arms = self.named_codes(ty)?;
                    f.when(&absent, |f| {
                        if arms.is_empty() {
                            return Ok(());
                        }
                        let code = cause_code(f, &p);
                        let after = f.w.fresh_label();
                        let prepared: Vec<_> = arms.iter().map(|(code, atom)| {
                            (*code, f.w.fresh_label(), atom.clone())
                        }).collect();
                        let table = prepared.iter().map(|(code, label, _)| {
                            (Value::int(64, i64::from(*code)), *label)
                        }).collect::<Vec<_>>();
                        f.w.switch(&code, after, &table);
                        for (_, label, atom) in prepared {
                            f.w.block(label);
                            let at = f.at(&p, 9);
                            self.drop_at(f, &atom, &at)?;
                            f.w.br(after);
                        }
                        f.w.block(after);
                        Ok(())
                    })?;
                }
            }
            Ty::Data(..) => {
                let handle = self.types.handle(ty);
                let base = if handle { self.live_handle(f) } else { p };
                for field in self.types.fields(ty)? {
                    let at = f.at(&base, field.offset);
                    self.drop_field(f, &field, &at)?;
                }
                if handle {
                    f.call(LlvmTy::Void, "@fortis_free", &[base]);
                }
            }
            Ty::Enum(_) => self.by_case(f, ty, &p, false, |cx, f, case| {
                for field in &case.fields {
                    let at = f.at(&p, field.offset);
                    cx.drop_field(f, field, &at)?;
                }
                Ok(())
            })?,
            _ => return Err(Error::new(format!("nothing to release in {}", ty.name()))),
        }
        Ok(())
    }

    /// Element types of a collection with their offsets inside one item.
    pub fn item_parts(&mut self, ty: &Ty) -> Result<Vec<(Ty, u64)>, Error> {
        Ok(match plain(ty) {
            Ty::List(t) => vec![((**t).clone(), 0)],
            Ty::Map(k, v, _) => vec![((**k).clone(), 0), ((**v).clone(), u64::from(self.types.size(k)?))],
            _ => return Err(Error::new(format!("{} is not a collection", ty.name()))),
        })
    }

    pub fn item_stride(&mut self, ty: &Ty) -> Result<u32, Error> {
        Ok(match plain(ty) {
            Ty::Map(k, v, _) => (self.types.size(k)? + self.types.size(v)?).max(1),
            Ty::List(t) => self.types.stride(t)?,
            _ => return Err(Error::new(format!("{} is not a collection", ty.name()))),
        })
    }

    /// Address of entry `i` in a list or map handle.
    pub fn entry(&mut self, f: &mut Fun, ty: &Ty, head: &Value, i: &Value) -> Result<Value, Error> {
        if matches!(plain(ty), Ty::Map(_, _, MapKind::Tree)) {
            let stride = self.item_stride(ty)?;
            return Ok(f.call(LlvmTy::Ptr, "@fortis_tree_at", &[
                head.clone(), i.clone(), i64v(i64::from(stride)),
            ]));
        }
        let (_, items) = header(f, head);
        let stride = self.item_stride(ty)?;
        Ok(item(f, &items, i, stride))
    }

    fn copy_body(&mut self, f: &mut Fun, ty: &Ty) -> Result<(), Error> {
        let (to, p) = (ptr("%to"), ptr("%p"));
        match ty {
            Ty::Map(_, _, MapKind::Tree) => {
                f.store(&null(), &to);
                let head = self.live_handle(f);
                let count = f.load(I64, &head);
                let parts = self.item_parts(ty)?;
                let stride = self.item_stride(ty)?;
                let new = f.call(LlvmTy::Ptr, "@ft.tree_new", &[]);
                f.store(&new, &to);
                f.each(&count, |f, i| {
                    let from = self.entry(f, ty, &head, i)?;
                    let into = f.call(LlvmTy::Ptr, "@fortis_tree_insert", &[
                        new.clone(), i.clone(), i64v(i64::from(stride)),
                    ]);
                    for (t, off) in &parts {
                        let (a, b) = (f.at(&into, *off), f.at(&from, *off));
                        self.copy_at(f, t, &a, &b)?;
                    }
                    Ok::<_, Error>(())
                })?;
            }
            Ty::List(_) | Ty::Map(_, _, MapKind::Hash) => {
                f.store(&null(), &to);
                let head = self.live_handle(f);
                let (count, items) = header(f, &head);
                let parts = self.item_parts(ty)?;
                let stride = self.item_stride(ty)?;
                let new = if matches!(ty, Ty::Map(..)) {
                    f.call(LlvmTy::Ptr, "@ft.map_copy_head", &[
                        head.clone(), count.clone(), i64v(i64::from(stride)),
                    ])
                } else {
                    f.call(LlvmTy::Ptr, "@ft.list_new", &[count.clone(), i64v(i64::from(stride))])
                };
                f.store(&new, &to);
                let (_, room) = header(f, &new);
                f.each(&count, |f, i| {
                    let from = item(f, &items, i, stride);
                    let into = item(f, &room, i, stride);
                    for (t, off) in &parts {
                        let (a, b) = (f.at(&into, *off), f.at(&from, *off));
                        self.copy_at(f, t, &a, &b)?;
                    }
                    Ok::<_, Error>(())
                })?;
            }
            Ty::Fn(_) => {
                f.copy(&to, &p, 16);
                let place = f.at(&p, 8);
                let env = f.load(LlvmTy::Ptr, &place);
                let none = f.is_null(&env);
                let some = f.not(&none);
                f.when(&some, |f| {
                    let at = f.at(&env, 8);
                    let again = f.load(LlvmTy::Ptr, &at);
                    let new = f.call(LlvmTy::Ptr, &again.name, std::slice::from_ref(&env));
                    let at = f.at(&to, 8);
                    f.store(&new, &at);
                });
            }
            Ty::Optional(inner, faults) => {
                let size = self.types.size(ty)?;
                f.copy(&to, &p, size);
                let present = f.load(I1, &p);
                let absent = f.not(&present);
                f.when(&present, |f| {
                    let (a, b) = (f.at(&to, 1), f.at(&p, 1));
                    self.copy_at(f, inner, &a, &b)
                })?;
                if !faults.is_unnamed_only() {
                    let arms = self.named_codes(ty)?;
                    f.when(&absent, |f| {
                        if arms.is_empty() {
                            return Ok(());
                        }
                        let code = cause_code(f, &p);
                        let after = f.w.fresh_label();
                        let prepared: Vec<_> = arms.iter().map(|(code, atom)| {
                            (*code, f.w.fresh_label(), atom.clone())
                        }).collect();
                        let table = prepared.iter().map(|(code, label, _)| {
                            (Value::int(64, i64::from(*code)), *label)
                        }).collect::<Vec<_>>();
                        f.w.switch(&code, after, &table);
                        for (_, label, atom) in prepared {
                            f.w.block(label);
                            let (a, b) = (f.at(&to, 9), f.at(&p, 9));
                            self.copy_at(f, &atom, &a, &b)?;
                            f.w.br(after);
                        }
                        f.w.block(after);
                        Ok(())
                    })?;
                }
            }
            Ty::Data(..) => {
                let (mut into, mut from) = (to.clone(), p);
                if self.types.handle(ty) {
                    f.store(&null(), &to);
                    from = self.live_handle(f);
                    let size = self.object_size(ty)?;
                    into = f.call(LlvmTy::Ptr, "@fortis_alloc", &[i64v(i64::from(size))]);
                    f.store(&into, &to);
                }
                for field in self.types.fields(ty)? {
                    let (a, b) = (f.at(&into, field.offset), f.at(&from, field.offset));
                    self.copy_field(f, &field, &a, &b)?;
                }
            }
            Ty::Enum(_) => {
                let size = self.types.size(ty)?;
                f.copy(&to, &p, size);
                self.by_case(f, ty, &p, false, |cx, f, case| {
                    for field in &case.fields {
                        let (a, b) = (f.at(&to, field.offset), f.at(&p, field.offset));
                        cx.copy_field(f, field, &a, &b)?;
                    }
                    Ok(())
                })?;
            }
            _ => return Err(Error::new(format!("nothing to copy in {}", ty.name()))),
        }
        Ok(())
    }

    /// Bytes of the heap record behind an entity handle.
    pub fn object_size(&mut self, ty: &Ty) -> Result<u32, Error> {
        let fields = self.types.fields(ty)?;
        let end = match fields.last() {
            Some(last) => last.offset as u32 + if last.boxed { 8 } else { self.types.size(&last.ty)? },
            None => 0,
        };
        Ok(end.max(8))
    }

    /// Returns `false` from the helper being built when `same` does not hold.
    fn differ(&mut self, f: &mut Fun, same: &Value) {
        let differs = f.not(same);
        f.when(&differs, |f| {
            f.w.ret(Some(&no()));
            let dead = f.w.fresh_label();
            f.w.block(dead);
        });
    }

    fn eq_body_with(&mut self, f: &mut Fun, ty: &Ty, total: bool) -> Result<(), Error> {
        let (p, q) = (ptr("%p"), ptr("%q"));
        let site = Value::int(32, "%site");
        match ty {
            Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Resource | Ty::Cell(_) | Ty::Addr(_) | Ty::Ptr(_) | Ty::MutPtr(_)
            | Ty::Float(_) | Ty::Str | Ty::Unit => {
                let same = self.eq_at_with(f, ty, &p, &q, &site, total)?;
                self.differ(f, &same);
            }
            Ty::Ref(inner) | Ty::MutRef(inner) => {
                let (x, y) = (f.load(LlvmTy::Ptr, &p), f.load(LlvmTy::Ptr, &q));
                let same = self.eq_at_with(f, inner, &x, &y, &site, total)?;
                self.differ(f, &same);
            }
            Ty::Decimal if total => {
                let same = self.eq_at_with(f, ty, &p, &q, &site, total)?;
                self.differ(f, &same);
            }
            Ty::Decimal => {
                let pair = LlvmTy::Struct(vec![LlvmTy::Int(32), I1]);
                let both = f.call(pair, "@ft.dec_cmp", &[p, q]);
                let bad = f.part(&both, 1, I1);
                f.when(&bad, |f| {
                    let table = ptr("@fortis_site_table");
                    f.call(LlvmTy::Void, "@fortis_trap", &[site, table, i64v(0), i64v(0)]);
                });
                let sign = f.part(&both, 0, LlvmTy::Int(32));
                let same = f.icmp(IntPred::Eq, &sign, &Value::int(32, 0));
                self.differ(f, &same);
            }
            Ty::Range(_) => {
                for (off, bits) in [(0, 64), (8, 64), (16, 1)] {
                    let (a, b) = (f.at(&p, off), f.at(&q, off));
                    let (x, y) = (f.load(LlvmTy::Int(bits), &a), f.load(LlvmTy::Int(bits), &b));
                    let same = f.icmp(IntPred::Eq, &x, &y);
                    self.differ(f, &same);
                }
            }
            Ty::Span(_) | Ty::MutSpan(_) => {
                for off in [0, 8, 16] {
                    let (a, b) = (f.at(&p, off), f.at(&q, off));
                    let (x, y) = (f.load(I64, &a), f.load(I64, &b));
                    let same = f.icmp(IntPred::Eq, &x, &y);
                    self.differ(f, &same);
                }
            }
            Ty::Optional(inner, faults) if faults.is_unnamed_only() => {
                let (x, y) = (f.load(I1, &p), f.load(I1, &q));
                let same = f.icmp(IntPred::Eq, &x, &y);
                self.differ(f, &same);
                f.when(&x, |f| {
                    let (a, b) = (f.at(&p, 1), f.at(&q, 1));
                    let same = self.eq_at_with(f, inner, &a, &b, &site, total)?;
                    self.differ(f, &same);
                    Ok::<_, Error>(())
                })?;
            }
            Ty::Optional(inner, faults) => {
                let (x, y) = (f.load(I1, &p), f.load(I1, &q));
                let same = f.icmp(IntPred::Eq, &x, &y);
                self.differ(f, &same);
                let absent = f.not(&x);
                f.when(&x, |f| {
                    let (a, b) = (f.at(&p, 1), f.at(&q, 1));
                    let same = self.eq_at_with(f, inner, &a, &b, &site, total)?;
                    self.differ(f, &same);
                    Ok::<_, Error>(())
                })?;
                let arms = self.named_codes(ty)?;
                let unnamed = faults.has_unnamed();
                f.when(&absent, |f| {
                    let cx = cause_code(f, &p);
                    let cy = cause_code(f, &q);
                    let codes = f.icmp(IntPred::Eq, &cx, &cy);
                    let same_absent = if unnamed {
                        let ux = f.icmp(IntPred::Ult, &cx, &i64v(i64::from(NAMED_FAULT)));
                        let uy = f.icmp(IntPred::Ult, &cy, &i64v(i64::from(NAMED_FAULT)));
                        let both = f.bin(Binary::And, &ux, &uy);
                        f.bin(Binary::Or, &codes, &both)
                    } else {
                        codes
                    };
                    self.differ(f, &same_absent);
                    if !arms.is_empty() {
                        let after = f.w.fresh_label();
                        let prepared: Vec<_> = arms.iter().map(|(code, atom)| {
                            (*code, f.w.fresh_label(), atom.clone())
                        }).collect();
                        let table = prepared.iter().map(|(code, label, _)| {
                            (Value::int(64, i64::from(*code)), *label)
                        }).collect::<Vec<_>>();
                        f.w.switch(&cx, after, &table);
                        for (_, label, atom) in prepared {
                            f.w.block(label);
                            let (a, b) = (f.at(&p, 9), f.at(&q, 9));
                            let same = self.eq_at_with(f, &atom, &a, &b, &site, total)?;
                            self.differ(f, &same);
                            f.w.br(after);
                        }
                        f.w.block(after);
                    }
                    Ok(())
                })?;
            }
            Ty::Data(..) => {
                let (mut a, mut b) = (p, q);
                if self.types.handle(ty) {
                    a = f.load(LlvmTy::Ptr, &a);
                    b = f.load(LlvmTy::Ptr, &b);
                }
                for field in self.types.fields(ty)? {
                    self.eq_field_with(f, &field, &a, &b, &site, total)?;
                }
            }
            Ty::Enum(_) => {
                if let Some(tag) = self.types.tag(ty)? {
                    let (x, y) = (f.load(tag.clone(), &p), f.load(tag, &q));
                    let same = f.icmp(IntPred::Eq, &x, &y);
                    self.differ(f, &same);
                }
                self.by_case(f, ty, &p, false, |cx, f, case| {
                    for field in &case.fields {
                        cx.eq_field_with(f, field, &p, &q, &site, total)?;
                    }
                    Ok(())
                })?;
            }
            Ty::Map(key, value, MapKind::Tree) => {
                let (a, b) = (f.load(LlvmTy::Ptr, &p), f.load(LlvmTy::Ptr, &q));
                let (n, m) = (f.load(I64, &a), f.load(I64, &b));
                let same = f.icmp(IntPred::Eq, &n, &m);
                self.differ(f, &same);
                let cmp_name = self.glue(Glue::Cmp, key);
                let cmp = Value::new(LlvmTy::Ptr, cmp_name);
                let off = u64::from(self.types.size(key)?);
                f.each(&n, |f, i| {
                    let x = self.entry(f, ty, &a, i)?;
                    let y = self.entry(f, ty, &b, i)?;
                    let keys = f.call(LlvmTy::Int(32), &cmp.name, &[x.clone(), y.clone()]);
                    let same = f.icmp(IntPred::Eq, &keys, &Value::int(32, 0));
                    self.differ(f, &same);
                    let (x, y) = (f.at(&x, off), f.at(&y, off));
                    let same = self.eq_at_with(f, value, &x, &y, &site, total)?;
                    self.differ(f, &same);
                    Ok::<_, Error>(())
                })?;
            }
            Ty::List(_) | Ty::Map(_, _, MapKind::Hash) => {
                let (a, b) = (f.load(LlvmTy::Ptr, &p), f.load(LlvmTy::Ptr, &q));
                let ((n, xs), (m, ys)) = (header(f, &a), header(f, &b));
                let same = f.icmp(IntPred::Eq, &n, &m);
                self.differ(f, &same);
                let stride = self.item_stride(ty)?;
                let parts = self.item_parts(ty)?;
                f.each(&n, |f, i| {
                    let x = item(f, &xs, i, stride);
                    let y = if parts.len() == 1 {
                        item(f, &ys, i, stride)
                    } else {
                        // Maps compare by key, whatever the insertion order.
                        let at = self.find(f, ty, &b, &Val::Mem(x.clone()))?;
                        let found = f.icmp(IntPred::Sge, &at, &i64v(0));
                        self.differ(f, &found);
                        item(f, &ys, &at, stride)
                    };
                    let (value, off) = &parts[parts.len() - 1];
                    let (x, y) = (f.at(&x, *off), f.at(&y, *off));
                    let same = self.eq_at_with(f, value, &x, &y, &site, total)?;
                    self.differ(f, &same);
                    Ok::<_, Error>(())
                })?;
            }
            _ => self.differ(f, &no()),
        }
        Ok(())
    }

    fn eq_field_with(
        &mut self,
        f: &mut Fun,
        field: &Field,
        a: &Value,
        b: &Value,
        site: &Value,
        total: bool,
    ) -> Result<(), Error> {
        let (x, y) = (self.field_view(f, field, a)?, self.field_view(f, field, b)?);
        let same = self.eq_at_with(f, &field.ty, &x, &y, site, total)?;
        self.differ(f, &same);
        Ok(())
    }

    /// Position of the key at `key` in the map, or -1.
    pub fn find(&mut self, f: &mut Fun, map: &Ty, head: &Value, key: &Val) -> Result<Value, Error> {
        let parts = self.item_parts(map)?;
        let stride = self.item_stride(map)?;
        let key_ty = parts[0].0.clone();
        if matches!(plain(map), Ty::Map(_, _, MapKind::Tree)) {
            let at = match key {
                Val::One(v) => {
                    let size = self.types.size(&key_ty)?;
                    let place = f.slot(size);
                    f.store(v, &place);
                    place
                }
                Val::Mem(place) => place.clone(),
            };
            let cmp_name = self.glue(Glue::Cmp, &key_ty);
            let cmp = Value::new(LlvmTy::Ptr, cmp_name);
            return Ok(f.call(I64, "@fortis_tree_find", &[
                head.clone(), at, i64v(i64::from(stride)), cmp,
            ]));
        }
        let hash_name = self.glue(Glue::Hash, &key_ty);
        let eq_name = self.glue(Glue::KeyEq, &key_ty);
        let slots = f.at(head, 24);
        let slots = f.load(LlvmTy::Ptr, &slots);
        let indexed = f.icmp(IntPred::Ne, &slots, &null());
        let found = f.slot(8);
        f.store(&i64v(-1), &found);
        f.when(&indexed, |f| {
            let at = match key {
                Val::One(v) => {
                    let size = self.types.size(&key_ty)?;
                    let place = f.slot(size);
                    f.store(v, &place);
                    place
                }
                Val::Mem(place) => place.clone(),
            };
            let hash = Value::new(LlvmTy::Ptr, hash_name);
            let eq = Value::new(LlvmTy::Ptr, eq_name);
            let i = f.call(I64, "@ft.map_find", &[
                head.clone(), at, i64v(i64::from(stride)), hash, eq,
            ]);
            f.store(&i, &found);
            Ok::<_, Error>(())
        })?;
        let linear = f.not(&indexed);
        f.when(&linear, |f| {
            let (count, items) = header(f, head);
            let done = f.w.fresh_label();
            f.each(&count, |f, i| {
                let at = item(f, &items, i, stride);
                let same = self.eq_key_at(f, &key_ty, &at, key)?;
                f.when(&same, |f| {
                    f.store(i, &found);
                    f.w.br(done);
                    let dead = f.w.fresh_label();
                    f.w.block(dead);
                });
                Ok::<_, Error>(())
            })?;
            f.w.br(done);
            f.w.block(done);
            Ok::<_, Error>(())
        })?;
        Ok(f.load(I64, &found))
    }

    /// Compares map entry bytes at `at` with a key value, avoiding a spill for scalars.
    fn eq_key_at(&mut self, f: &mut Fun, ty: &Ty, at: &Value, key: &Val) -> Result<Value, Error> {
        let Val::One(held) = key else {
            let Val::Mem(place) = key else { unreachable!() };
            let name = self.glue(Glue::KeyEq, ty);
            return Ok(f.call(I1, &name, &[at.clone(), place.clone()]));
        };
        Ok(match ty {
            Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Resource | Ty::Cell(_) | Ty::Addr(_)
            | Ty::Ptr(_) | Ty::MutPtr(_) => {
                let as_ty = self.types.scalar(ty)?.unwrap_or(I64);
                let x = f.load(as_ty, at);
                f.icmp(IntPred::Eq, &x, held)
            }
            Ty::Str => {
                let x = f.load(LlvmTy::Ptr, at);
                f.call(I1, "@ft.text_eq", &[x, held.clone()])
            }
            _ => {
                let size = self.types.size(ty)?;
                let place = f.slot(size);
                f.store(held, &place);
                let name = self.glue(Glue::KeyEq, ty);
                f.call(I1, &name, &[at.clone(), place])
            }
        })
    }

    /// Hashes the value at `at`, continuing from `state`.
    fn hash_at(&mut self, f: &mut Fun, ty: &Ty, at: &Value, state: &Value) -> Result<Value, Error> {
        match ty {
            Ty::Str => {
                let text = f.load(LlvmTy::Ptr, at);
                let raw = f.call(LlvmTy::Ptr, "@ft.raw", &[text]);
                let len = f.load(I64, &raw);
                let total = f.bin(Binary::Add, &len, &i64v(8));
                Ok(f.call(I64, "@fortis_hash", &[state.clone(), raw, total]))
            }
            Ty::Decimal => {
                let slot = f.slot(24);
                f.call(LlvmTy::Void, "@ft.dec_canon", &[slot.clone(), at.clone()]);
                Ok(f.call(I64, "@fortis_hash", &[state.clone(), slot, i64v(24)]))
            }
            Ty::Optional(inner, faults) => {
                let present = f.load(I1, at);
                let absent = f.not(&present);
                let flag = f.slot(1);
                f.store(&present, &flag);
                let slot = f.slot(8);
                let start = f.call(I64, "@fortis_hash", &[state.clone(), flag, i64v(1)]);
                f.store(&start, &slot);
                f.when(&present, |f| -> Result<(), Error> {
                    let payload = f.at(at, 1);
                    let now = f.load(I64, &slot);
                    let next = self.hash_at(f, inner, &payload, &now)?;
                    f.store(&next, &slot);
                    Ok(())
                })?;
                if !faults.is_unnamed_only() {
                    let arms = self.named_codes(ty)?;
                    f.when(&absent, |f| -> Result<(), Error> {
                        if arms.is_empty() {
                            return Ok(());
                        }
                        let code = cause_code(f, at);
                        let after = f.w.fresh_label();
                        let prepared: Vec<_> = arms.iter().map(|(code, atom)| {
                            (*code, f.w.fresh_label(), atom.clone())
                        }).collect();
                        let table = prepared.iter().map(|(code, label, _)| {
                            (Value::int(64, i64::from(*code)), *label)
                        }).collect::<Vec<_>>();
                        f.w.switch(&code, after, &table);
                        for (code, label, atom) in prepared {
                            f.w.block(label);
                            let now = f.load(I64, &slot);
                            let bits = f.slot(8);
                            f.store(&Value::int(64, i64::from(code)), &bits);
                            let mixed = f.call(I64, "@fortis_hash", &[now, bits, i64v(8)]);
                            let payload = f.at(at, 9);
                            let next = self.hash_at(f, &atom, &payload, &mixed)?;
                            f.store(&next, &slot);
                            f.w.br(after);
                        }
                        f.w.block(after);
                        Ok(())
                    })?;
                }
                Ok(f.load(I64, &slot))
            }
            Ty::List(inner) => {
                let head = f.load(LlvmTy::Ptr, at);
                let slot = f.slot(8);
                let start = f.call(I64, "@fortis_hash", &[state.clone(), head.clone(), i64v(8)]);
                f.store(&start, &slot);
                let (count, items) = header(f, &head);
                let stride = self.item_stride(ty)?;
                f.each(&count, |f, i| -> Result<(), Error> {
                    let entry = item(f, &items, i, stride);
                    let now = f.load(I64, &slot);
                    let next = self.hash_at(f, inner, &entry, &now)?;
                    f.store(&next, &slot);
                    Ok(())
                })?;
                Ok(f.load(I64, &slot))
            }
            Ty::Map(_, _, MapKind::Tree) => {
                Err(Error::new("cannot hash a TreeMap"))
            }
            Ty::Map(key, value, MapKind::Hash) => {
                let head = f.load(LlvmTy::Ptr, at);
                let base = f.call(I64, "@fortis_hash", &[state.clone(), head.clone(), i64v(8)]);
                let sum = f.slot(8);
                f.store(&i64v(0), &sum);
                let (count, items) = header(f, &head);
                let stride = self.item_stride(ty)?;
                let key_size = self.types.size(key)?;
                f.each(&count, |f, i| -> Result<(), Error> {
                    let entry = item(f, &items, i, stride);
                    let kh = self.hash_at(f, key, &entry, state)?;
                    let vat = f.at(&entry, u64::from(key_size));
                    let pair = self.hash_at(f, value, &vat, &kh)?;
                    let total = f.load(I64, &sum);
                    let next = f.bin(Binary::Add, &total, &pair);
                    f.store(&next, &sum);
                    Ok(())
                })?;
                let total = f.load(I64, &sum);
                Ok(f.bin(Binary::Add, &base, &total))
            }
            Ty::Data(..) => {
                let base = if self.types.handle(ty) {
                    f.load(LlvmTy::Ptr, at)
                } else {
                    at.clone()
                };
                let slot = f.slot(8);
                f.store(state, &slot);
                for field in self.types.fields(ty)? {
                    let view = self.field_view(f, &field, &base)?;
                    let now = f.load(I64, &slot);
                    let next = self.hash_at(f, &field.ty, &view, &now)?;
                    f.store(&next, &slot);
                }
                Ok(f.load(I64, &slot))
            }
            _ => {
                if self.types.scalar(ty)?.is_some() {
                    let size = self.types.size(ty)?;
                    Ok(f.call(I64, "@fortis_hash", &[
                        state.clone(), at.clone(), i64v(i64::from(size)),
                    ]))
                } else {
                    Err(Error::new(format!("cannot hash {}", ty.name())))
                }
            }
        }
    }

    fn signed_rank(&self, f: &mut Fun, x: &Value, y: &Value, gt: IntPred, lt: IntPred) -> Value {
        let up = f.icmp(gt, x, y);
        let down = f.icmp(lt, x, y);
        let up = f.cast(Cast::Zext, &up, LlvmTy::Int(32));
        let down = f.cast(Cast::Sext, &down, LlvmTy::Int(32));
        f.bin(Binary::Or, &up, &down)
    }

    fn cmp_body(&mut self, f: &mut Fun, ty: &Ty) -> Result<(), Error> {
        let (p, q) = (ptr("%p"), ptr("%q"));
        let r = match ty {
            Ty::Int(w) => {
                let as_ty = LlvmTy::Int(w.bits);
                let (x, y) = (f.load(as_ty.clone(), &p), f.load(as_ty, &q));
                let (gt, lt) = if w.signed {
                    (IntPred::Sgt, IntPred::Slt)
                } else {
                    (IntPred::Ugt, IntPred::Ult)
                };
                self.signed_rank(f, &x, &y, gt, lt)
            }
            Ty::Char => {
                let as_ty = LlvmTy::Int(32);
                let (x, y) = (f.load(as_ty.clone(), &p), f.load(as_ty, &q));
                self.signed_rank(f, &x, &y, IntPred::Ugt, IntPred::Ult)
            }
            Ty::Str => {
                let (x, y) = (f.load(LlvmTy::Ptr, &p), f.load(LlvmTy::Ptr, &q));
                f.call(LlvmTy::Int(32), "@ft.text_cmp", &[x, y])
            }
            Ty::Decimal => f.call(LlvmTy::Int(32), "@ft.dec_key_cmp", &[p, q]),
            other => return Err(Error::new(format!("cannot compare {} keys", other.name()))),
        };
        f.w.ret(Some(&r));
        Ok(())
    }

    fn hash_body(&mut self, f: &mut Fun, ty: &Ty) -> Result<(), Error> {
        let p = ptr("%p");
        let state = Value::int(64, "%state");
        let out = self.hash_at(f, ty, &p, &state)?;
        f.w.ret(Some(&out));
        Ok(())
    }

    fn show_fields(&mut self, f: &mut Fun, fields: &[Field], base: &Value) -> Result<(), Error> {
        let sink = ptr("%sink");
        for (i, field) in fields.iter().enumerate() {
            let lead = if i > 0 { ", " } else { "" };
            self.put(f, &sink, &format!("{lead}{} = ", field.name));
            let at = self.field_view(f, field, base)?;
            self.show_at(f, &field.ty, &sink, &at, &yes())?;
        }
        self.put(f, &sink, " }");
        Ok(())
    }

    fn show_body(&mut self, f: &mut Fun, ty: &Ty) -> Result<(), Error> {
        let (sink, p) = (ptr("%sink"), ptr("%p"));
        match ty {
            Ty::Range(w) => {
                let end_at = f.at(&p, 8);
                let through_at = f.at(&p, 16);
                let (start, end) = (f.load(I64, &p), f.load(I64, &end_at));
                let through = f.load(I1, &through_at);
                let bound = Ty::Int(fortis_graph::IntWidth { bits: 64, signed: w.signed });
                self.show_scalar(f, &bound, &sink, &start, &no())?;
                self.put(f, &sink, "..");
                let closed = f.not(&through);
                f.when(&closed, |f| self.show_scalar(f, &bound, &sink, &end, &no()))?;
            }
            Ty::Span(_) | Ty::MutSpan(_) => self.put(f, &sink, "view"),
            Ty::Fn(_) => self.put(f, &sink, "<function>"),
            Ty::Optional(inner, _) => {
                let present = f.load(I1, &p);
                f.when(&present, |f| {
                    let at = f.at(&p, 1);
                    self.show_at(f, inner, &sink, &at, &Value::int(1, "%inside"))
                })?;
                let absent = f.not(&present);
                f.when(&absent, |f| self.put(f, &sink, "empty"));
            }
            Ty::Data(name, _) if self.types.is_state(name) => self.put(f, &sink, &format!("cell {name}")),
            Ty::Data(name, _) => {
                self.put(f, &sink, &format!("{name} {{ "));
                let base = if self.types.handle(ty) { f.load(LlvmTy::Ptr, &p) } else { p };
                let fields = self.types.fields(ty)?;
                self.show_fields(f, &fields, &base)?;
            }
            Ty::Enum(name) => {
                let cases = self.types.cases(ty)?;
                if let Some(tag) = self.types.tag(ty)?
                    && cases.iter().all(|c| c.fields.is_empty())
                {
                    self.put_enum_name(f, &sink, &p, tag, name, &cases);
                    return Ok(());
                }
                self.by_case(f, ty, &p, true, |cx, f, case| {
                if case.fields.is_empty() {
                    cx.put(f, &sink, &format!("{name}::{}", case.name));
                    return Ok(());
                }
                cx.put(f, &sink, &format!("{name}::{} {{ ", case.name));
                cx.show_fields(f, &case.fields, &p)
                })?;
            }
            Ty::List(_) | Ty::Map(_, _, _) => {
                let head = f.load(LlvmTy::Ptr, &p);
                let count = f.load(I64, &head);
                let (open, close) = match ty {
                    Ty::List(_) => ("[", "]"),
                    Ty::Map(_, _, MapKind::Tree) => ("TreeMap {", "}"),
                    _ => ("Map {", "}"),
                };
                self.put(f, &sink, open);
                let parts = self.item_parts(ty)?;
                f.each(&count, |f, i| {
                    let later = f.icmp(IntPred::Sgt, i, &i64v(0));
                    f.when(&later, |f| self.put(f, &sink, ","));
                    if parts.len() == 1 {
                        f.when(&later, |f| self.put(f, &sink, " "));
                    } else {
                        self.put(f, &sink, " ");
                    }
                    let at = self.entry(f, ty, &head, i)?;
                    for (n, (t, off)) in parts.iter().enumerate() {
                        if n > 0 {
                            self.put(f, &sink, " = ");
                        }
                        let part = f.at(&at, *off);
                        self.show_at(f, t, &sink, &part, &yes())?;
                    }
                    Ok::<_, Error>(())
                })?;
                if parts.len() > 1 {
                    let any = f.icmp(IntPred::Sgt, &count, &i64v(0));
                    f.when(&any, |f| self.put(f, &sink, " "));
                }
                self.put(f, &sink, close);
            }
            _ => return Err(Error::new(format!("cannot print {}", ty.name()))),
        }
        Ok(())
    }
}
