//! Lists, maps, walks, ranges, and the operations that undo list and map writes.

use fortis_diagnostics::Span;
use fortis_graph::{BlockId, Instr, IntWidth, MapKind, Op, Reg, Ty};
use fortis_trap::Reason;

use super::body::Body;
use super::fun::{I1, I64, i64v, no, yes};
use super::glue::{header, item};
use super::types::{Val, plain};
use crate::Error;
use crate::writer::{Binary, Cast, IntPred, LlvmTy, Value};

fn int() -> Ty {
    Ty::Int(IntWidth::signed(64))
}

/// Stack bytes of one sort state. The runtime asserts that its state fits, and
/// writes the state on the first step.
const SORT_RUN_BYTES: u32 = 1648;

impl Body<'_, '_> {
    pub fn new_list(&mut self, ty: &Ty, count: &Value) -> Result<Value, Error> {
        let stride = self.cx.item_stride(ty)?;
        Ok(self.f.call(LlvmTy::Ptr, "@ft.list_new", &[count.clone(), i64v(i64::from(stride))]))
    }

    pub fn list(&mut self, items: &[Reg], ty: &Ty) -> Result<Val, Error> {
        let Ty::List(inner) = ty else { return Err(Error::new(format!("{} is not a list", ty.name()))) };
        let mut vals = Vec::new();
        for reg in items {
            let val = self.consume(*reg, inner)?;
            vals.push(self.snapshot(&val, inner)?);
        }
        let head = self.new_list(ty, &i64v(items.len() as i64))?;
        let stride = self.cx.item_stride(ty)?;
        let (_, room) = header(&mut self.f, &head);
        for (i, val) in vals.iter().enumerate() {
            let at = self.f.at(&room, i as u64 * u64::from(stride));
            self.write(val, inner, &at)?;
        }
        Ok(Val::One(head))
    }

    // ---- ranges and walks ----

    pub fn range(&mut self, start: Reg, end: Option<Reg>) -> Result<(Ty, Val), Error> {
        let (ty, _) = self.plain(start)?;
        let Ty::Int(w) = ty else { return Err(Error::new("range bounds are not integers")) };
        if w.bits > 64 {
            return Err(Error::unsupported("128-bit range"));
        }
        let from = self.index_bits(start, w)?;
        let to = match end {
            Some(reg) => self.index_bits(reg, w)?,
            None => Value::int(64, w.max()),
        };
        let out = self.f.slot(17);
        self.f.store(&from, &out);
        let at = self.f.at(&out, 8);
        self.f.store(&to, &at);
        let at = self.f.at(&out, 16);
        self.f.store(&Value::int(1, u8::from(end.is_none())), &at);
        Ok((Ty::Range(w), Val::Mem(out)))
    }

    fn index_bits(&mut self, reg: Reg, w: IntWidth) -> Result<Value, Error> {
        let v = self.scalar(reg, &Ty::Int(w))?;
        if w.bits == 64 {
            return Ok(v);
        }
        Ok(self.f.cast(if w.signed { Cast::Sext } else { Cast::Zext }, &v, I64))
    }

    /// Reserves a remembered length for every walk whose position is a binding.
    pub fn open_walks(&mut self, order: &[BlockId]) {
        for id in order {
            for instr in &self.graph.blocks[id.0 as usize].instrs {
                if let Instr::Set { op: Op::More { at, .. }, .. } = instr
                    && let Some(Op::Load { binding, .. }) = self.op_of(*at)
                    && !self.walks.contains_key(binding)
                {
                    let slot = self.f.slot(8);
                    self.f.store(&i64v(-1), &slot);
                    self.walks.insert(*binding, slot);
                }
            }
        }
    }

    /// Reserves a sort state slot for every sort whose place is a binding.
    pub fn open_sorts(&mut self, order: &[BlockId]) {
        for id in order {
            for instr in &self.graph.blocks[id.0 as usize].instrs {
                if let Instr::Set { op: Op::SortNext { at, .. }, .. } = instr
                    && let Some(Op::Load { binding, .. }) = self.op_of(*at)
                    && !self.sorts.contains_key(binding)
                {
                    let slot = self.f.slot(SORT_RUN_BYTES);
                    self.sorts.insert(*binding, slot);
                }
            }
        }
    }

    pub fn sort_next(&mut self, list: Reg, at: Reg, before: Reg) -> Result<(Ty, Val), Error> {
        let (ty, val) = self.plain(list)?;
        let Ty::List(_) = &ty else {
            return Err(Error::new(format!("{} is not a list", ty.name())));
        };
        let Val::One(head) = val else {
            return Err(Error::new("sort target is not a list handle"));
        };
        let (len, items) = header(&mut self.f, &head);
        let stride = self.cx.item_stride(&ty)?;
        let place = self.scalar(at, &Ty::Int(IntWidth::signed(64)))?;
        let answer = self.scalar(before, &Ty::Bool)?;
        let Some(Op::Load { binding, .. }) = self.op_of(at) else {
            return Err(Error::new("sort place is not a binding"));
        };
        let slot = self.sorts.get(binding).cloned()
            .ok_or_else(|| Error::new("sort has no state slot"))?;
        let idx = self.f.call(
            LlvmTy::Int(64),
            "@fortis_sort_next",
            &[slot, items, len, i64v(i64::from(stride)), place, answer],
        );
        Ok((Ty::Int(IntWidth::signed(64)), Val::One(idx)))
    }

    pub fn more(&mut self, source: Reg, at: Reg, span: Span) -> Result<Value, Error> {
        let (ty, val) = self.plain(source)?;
        let i = self.index(at)?;
        match (&ty, &val) {
            (Ty::Range(w), Val::Mem(range)) => {
                let end_at = self.f.at(range, 8);
                let through_at = self.f.at(range, 16);
                let (next, end) = (self.f.load(I64, range), self.f.load(I64, &end_at));
                let through = self.f.load(I1, &through_at);
                let sign = if w.signed { 's' } else { 'u' };
                let pair = LlvmTy::Struct(vec![I64, I1]);
                let both = self.f.call(pair, &format!("@llvm.{sign}add.with.overflow.i64"), &[next, i]);
                let (now, over) = (self.f.part(&both, 0, I64), self.f.part(&both, 1, I1));
                let (lt, le) = if w.signed { (IntPred::Slt, IntPred::Sle) } else { (IntPred::Ult, IntPred::Ule) };
                let (open, closed) = (self.f.icmp(lt, &now, &end), self.f.icmp(le, &now, &end));
                let inside = self.f.pick(&through, &closed, &open);
                let fits = self.f.not(&over);
                Ok(self.f.bin(Binary::And, &fits, &inside))
            }
            (Ty::List(_) | Ty::Map(..), Val::One(head)) => {
                let len = self.f.load(I64, head);
                if let Some(Op::Load { binding, .. }) = self.op_of(at)
                    && let Some(walk) = self.walks.get(binding).cloned()
                {
                    let seen = self.f.load(I64, &walk);
                    let first = self.f.icmp(IntPred::Slt, &seen, &i64v(0));
                    let expected = self.f.pick(&first, &len, &seen);
                    self.f.store(&expected, &walk);
                    let changed = self.f.icmp(IntPred::Ne, &expected, &len);
                    if self.cx.unit.sites.index_of(span, Reason::CollectionModifiedDuringIteration).is_some() {
                        self.guard(&changed, span, Reason::CollectionModifiedDuringIteration)?;
                    }
                }
                Ok(self.f.icmp(IntPred::Ult, &i, &len))
            }
            (Ty::Str, Val::One(text)) => {
                let len = self.f.call(I64, "@ft.text_chars", std::slice::from_ref(text));
                Ok(self.f.icmp(IntPred::Ult, &i, &len))
            }
            _ => Err(Error::new(format!("cannot walk over {}", ty.name()))),
        }
    }

    pub fn next(&mut self, source: Reg, at: Reg, value: bool) -> Result<(Ty, Val), Error> {
        let (ty, val) = self.plain(source)?;
        let i = self.index(at)?;
        match (&ty, &val) {
            (Ty::Range(w), Val::Mem(range)) => {
                let from = self.f.load(I64, range);
                let mut now = self.f.bin(Binary::Add, &from, &i);
                if w.bits < 64 {
                    now = self.f.cast(Cast::Trunc, &now, LlvmTy::Int(w.bits));
                }
                Ok((Ty::Int(*w), Val::One(now)))
            }
            (Ty::List(inner), Val::One(head)) => {
                let (_, items) = header(&mut self.f, head);
                let stride = self.cx.item_stride(&ty)?;
                let at = item(&mut self.f, &items, &i, stride);
                Ok(((**inner).clone(), self.read(inner, &at)?))
            }
            (Ty::Map(key, value_ty, _), Val::One(head)) => {
                let entry = self.cx.entry(&mut self.f, &ty, head, &i)?;
                let (part, at) = if value {
                    let off = u64::from(self.cx.types.size(key)?);
                    ((**value_ty).clone(), self.f.at(&entry, off))
                } else {
                    ((**key).clone(), entry)
                };
                let val = self.read(&part, &at)?;
                Ok((part, val))
            }
            (Ty::Str, Val::One(text)) => {
                Ok((Ty::Char, Val::One(self.f.call(LlvmTy::Int(32), "@ft.text_nth", &[text.clone(), i]))))
            }
            _ => Err(Error::new(format!("cannot walk over {}", ty.name()))),
        }
    }

    pub fn within(&mut self, at: Reg, list: Reg) -> Result<Value, Error> {
        let (ty, val) = self.plain(list)?;
        if let (Ty::Range(w), Val::Mem(range)) = (&ty, &val) {
            let n = self.index_bits(at, *w)?;
            let start = self.f.load(I64, range);
            let end_at = self.f.at(range, 8);
            let end = self.f.load(I64, &end_at);
            let through_at = self.f.at(range, 16);
            let through = self.f.load(I1, &through_at);
            let (ge, lt, le) = if w.signed {
                (IntPred::Sge, IntPred::Slt, IntPred::Sle)
            } else {
                (IntPred::Uge, IntPred::Ult, IntPred::Ule)
            };
            let lower = self.f.icmp(ge, &n, &start);
            let open = self.f.icmp(lt, &n, &end);
            let closed = self.f.icmp(le, &n, &end);
            let upper = self.f.pick(&through, &closed, &open);
            return Ok(self.f.bin(Binary::And, &lower, &upper));
        }
        let Val::One(head) = val else { return Err(Error::new(format!("{} has no members", ty.name()))) };
        if matches!(ty, Ty::Map(..)) {
            let i = self.key_index(&ty, &head, at)?;
            return Ok(self.f.icmp(IntPred::Sge, &i, &i64v(0)));
        }
        let i = self.index(at)?;
        let len = self.f.load(I64, &head);
        Ok(self.f.icmp(IntPred::Ult, &i, &len))
    }

    fn key_index(&mut self, ty: &Ty, head: &Value, key: Reg) -> Result<Value, Error> {
        let Ty::Map(key_ty, _, _) = ty else { return Err(Error::new(format!("{} is not a map", ty.name()))) };
        let key = self.value(key, key_ty)?;
        self.cx.find(&mut self.f, ty, head, &key)
    }

    // ---- methods ----

    /// `~T` over bytes of a part that stays with its owner.
    pub fn view(&mut self, whole: &Ty, item: &Ty, present: &Value, at: &Value, cause: &Value) -> Result<Val, Error> {
        let Ty::Optional(want, _) = whole else {
            return Err(Error::new(format!("{} is not optional", whole.name())));
        };
        self.maybe(whole, present, cause, |body, out| {
            if matches!(**want, Ty::Ref(_) | Ty::MutRef(_)) && !matches!(item, Ty::Ref(_) | Ty::MutRef(_)) {
                body.f.store(at, out);
                return Ok(());
            }
            let size = body.cx.types.size(item)?;
            body.f.copy(out, at, size);
            Ok(())
        })
    }

    pub fn list_method(&mut self, ty: &Ty, head: &Value, name: &str, args: &[Reg], span: Span, want: Option<&Ty>) -> Result<(Ty, Val), Error> {
        let Ty::List(inner) = ty else { return Err(Error::new(format!("{} is not a list", ty.name()))) };
        let stride = self.cx.item_stride(ty)?;
        let step = i64v(i64::from(stride));
        let maybe = want.cloned().unwrap_or_else(|| Ty::optional(inner.clone()));
        Ok(match name {
            "len" => (int(), Val::One(self.f.load(I64, head))),
            "is_empty" => {
                let len = self.f.load(I64, head);
                (Ty::Bool, Val::One(self.f.icmp(IntPred::Eq, &len, &i64v(0))))
            }
            "push" => {
                let val = self.consume(args[0], inner)?;
                let at = self.f.call(LlvmTy::Ptr, "@ft.list_push", &[head.clone(), step]);
                self.write(&val, inner, &at)?;
                self.none()
            }
            "pop" => {
                let (len, items) = header(&mut self.f, head);
                let some = self.f.icmp(IntPred::Sgt, &len, &i64v(0));
                let last = self.f.add(&len, -1);
                let left = self.f.pick(&some, &last, &len);
                self.f.store(&left, head);
                let at = item(&mut self.f, &items, &last, stride);
                let cause = self.cause(span, Reason::IndexOutOfBounds);
                let whole = Ty::optional(inner.clone());
                let val = self.view(&whole, inner, &some, &at, &cause)?;
                (whole, val)
            }
            "first" | "last" | "at" => {
                let (len, items) = header(&mut self.f, head);
                let i = match name {
                    "first" => i64v(0),
                    "last" => self.f.add(&len, -1),
                    _ => self.index(args[0])?,
                };
                let some = self.f.icmp(IntPred::Ult, &i, &len);
                let at = item(&mut self.f, &items, &i, stride);
                let cause = self.cause(span, Reason::IndexOutOfBounds);
                let val = self.view(&maybe, inner, &some, &at, &cause)?;
                (maybe, val)
            }
            "all" | "found" => return self.present_items(ty, inner, head, name == "all"),
            "cut~" => {
                let (len, items) = header(&mut self.f, head);
                let n = self.index(args[0])?;
                let low = self.f.icmp(IntPred::Slt, &n, &i64v(0));
                let n = self.f.pick(&low, &i64v(0), &n);
                let extra = self.f.bin(Binary::Sub, &len, &n);
                self.f.each(&extra, |f, i| {
                    let i = f.bin(Binary::Add, &n, i);
                    let at = item(f, &items, &i, stride);
                    self.cx.drop_at(f, inner, &at)
                })?;
                let shorter = self.f.icmp(IntPred::Slt, &n, &len);
                let left = self.f.pick(&shorter, &n, &len);
                self.f.store(&left, head);
                self.none()
            }
            _ => return Err(Error::new(format!("unknown list method {name}"))),
        })
    }

    /// `.all()` keeps every value or answers with the first absence; `.found()`
    /// keeps the values that are present.
    fn present_items(&mut self, ty: &Ty, inner: &Ty, head: &Value, all: bool) -> Result<(Ty, Val), Error> {
        let Ty::Optional(part, _) = plain(inner) else {
            return Err(Error::new(format!("{} is not optional", inner.name())));
        };
        let result = Ty::List(part.clone());
        let stride = self.cx.item_stride(ty)?;
        let step = i64v(i64::from(self.cx.item_stride(&result)?));
        let (len, items) = header(&mut self.f, head);
        let (complete, cause) = (self.f.slot(1), self.f.slot(8));
        self.f.store(&yes(), &complete);
        self.f.store(&i64v(0), &cause);
        if all {
            self.f.each(&len, |f, i| {
                let at = item(f, &items, i, stride);
                let (present, so_far) = (f.load(I1, &at), f.load(I1, &complete));
                let absent = f.not(&present);
                let first = f.bin(Binary::And, &absent, &so_far);
                f.when(&first, |f| {
                    let at = f.at(&at, 1);
                    let held = f.load(I64, &at);
                    f.store(&held, &cause);
                    f.store(&no(), &complete);
                });
            });
        }
        let complete = self.f.load(I1, &complete);
        let cause = self.f.load(I64, &cause);
        let whole = if all { Ty::optional(result.clone()) } else { result.clone() };
        let gather = |body: &mut Self| -> Result<Value, Error> {
            let new = body.new_list(&result, &i64v(0))?;
            body.f.each(&len, |f, i| {
                let at = item(f, &items, i, stride);
                let present = f.load(I1, &at);
                f.when(&present, |f| {
                    let to = f.call(LlvmTy::Ptr, "@ft.list_push", &[new.clone(), step.clone()]);
                    let from = f.at(&at, 1);
                    body.cx.copy_at(f, part, &to, &from)
                })
            })?;
            Ok(new)
        };
        if !all {
            let new = gather(self)?;
            return Ok((whole, Val::One(new)));
        }
        let val = self.maybe(&whole, &complete, &cause, |body, out| {
            let new = gather(body)?;
            body.f.store(&new, out);
            Ok(())
        })?;
        Ok((whole, val))
    }

    pub fn map_method(&mut self, ty: &Ty, head: &Value, name: &str, args: &[Reg], span: Span, want: Option<&Ty>) -> Result<(Ty, Val), Error> {
        let Ty::Map(key, value, kind) = ty else { return Err(Error::new(format!("{} is not a map", ty.name()))) };
        let kind = *kind;
        let stride = self.cx.item_stride(ty)?;
        let off = u64::from(self.cx.types.size(key)?);
        let maybe = Ty::optional(value.clone());
        Ok(match name {
            "len" => (int(), Val::One(self.f.load(I64, head))),
            "is_empty" => {
                let len = self.f.load(I64, head);
                (Ty::Bool, Val::One(self.f.icmp(IntPred::Eq, &len, &i64v(0))))
            }
            "put" => {
                let k = self.consume(args[0], key)?;
                let v = self.consume(args[1], value)?;
                self.put(ty, head, &k, &v)?;
                self.none()
            }
            "swap~" => {
                let k = self.consume(args[0], key)?;
                let v = self.consume(args[1], value)?;
                (maybe, Val::Mem(self.swap(ty, head, &k, &v)?))
            }
            "find~" => (int(), Val::One(self.key_index(ty, head, args[0])?)),
            "get" => {
                let whole = want.cloned().unwrap_or(maybe);
                let i = self.key_index(ty, head, args[0])?;
                let some = self.f.icmp(IntPred::Sge, &i, &i64v(0));
                let entry = self.cx.entry(&mut self.f, ty, head, &i)?;
                let at = self.f.at(&entry, off);
                let cause = self.cause(span, Reason::KeyNotFound);
                let val = self.view(&whole, value, &some, &at, &cause)?;
                (whole, val)
            }
            "take~" => {
                let whole = want.cloned().unwrap_or(maybe);
                let i = self.key_index(ty, head, args[0])?;
                let some = self.f.icmp(IntPred::Sge, &i, &i64v(0));
                let cause = self.cause(span, Reason::KeyNotFound);
                let size = self.cx.types.size(value)?;
                let val = self.maybe(&whole, &some, &cause, |body, out| {
                    let entry = body.cx.entry(&mut body.f, ty, head, &i)?;
                    let at = body.f.at(&entry, off);
                    body.f.copy(out, &at, size);
                    body.cx.drop_at(&mut body.f, key, &entry)?;
                    match kind {
                        MapKind::Hash => {
                            let (len, items) = header(&mut body.f, head);
                            let last = body.f.add(&len, -1);
                            let count = body.f.bin(Binary::Sub, &last, &i);
                            let bytes = body.f.bin(Binary::Mul, &count, &i64v(i64::from(stride)));
                            let next = body.f.bin(Binary::Add, &i, &i64v(1));
                            let from = item(&mut body.f, &items, &next, stride);
                            body.f.call(
                                LlvmTy::Void,
                                "@llvm.memmove.p0.p0.i64",
                                &[entry.clone(), from, bytes, no()],
                            );
                            body.f.store(&last, head);
                            body.f.call(
                                LlvmTy::Void,
                                "@ft.map_remove",
                                &[head.clone(), i.clone()],
                            );
                        }
                        MapKind::Tree => {
                            body.f.call(
                                LlvmTy::Void,
                                "@fortis_tree_remove",
                                &[head.clone(), i.clone(), i64v(i64::from(stride))],
                            );
                        }
                    }
                    Ok(())
                })?;
                (whole, val)
            }
            "keys" if matches!(kind, MapKind::Hash) => {
                let result = Ty::List(key.clone());
                let (len, items) = header(&mut self.f, head);
                let new = self.new_list(&result, &len)?;
                let (_, room) = header(&mut self.f, &new);
                let step = self.cx.item_stride(&result)?;
                self.f.each(&len, |f, i| {
                    let (to, from) = (item(f, &room, i, step), item(f, &items, i, stride));
                    self.cx.copy_at(f, key, &to, &from)
                })?;
                (result, Val::One(new))
            }
            "back~" => {
                let i = self.index(args[0])?;
                let old = self.consume(args[1], &maybe)?;
                let old = self.mem(&old, &maybe)?;
                let size = self.cx.types.size(value)?;
                let replaced = self.f.icmp(IntPred::Sge, &i, &i64v(0));
                let added = self.f.not(&replaced);
                match kind {
                    MapKind::Hash => {
                        let (len, items) = header(&mut self.f, head);
                        let last = self.f.add(&len, -1);
                        let at_i = self.f.pick(&replaced, &i, &last);
                        let entry = item(&mut self.f, &items, &at_i, stride);
                        let at = self.f.at(&entry, off);
                        self.cx.drop_at(&mut self.f, value, &at)?;
                        self.f.when(&replaced, |f| {
                            let from = f.at(&old, 1);
                            f.copy(&at, &from, size);
                        });
                        self.f.when(&added, |f| {
                            f.store(&last, head);
                            f.call(
                                LlvmTy::Void,
                                "@ft.map_remove",
                                &[head.clone(), last.clone()],
                            );
                            self.cx.drop_at(f, key, &entry)
                        })?;
                    }
                    MapKind::Tree => {
                        self.f.when(&replaced, |f| {
                            let entry = self.cx.entry(f, ty, head, &i)?;
                            let at = f.at(&entry, off);
                            self.cx.drop_at(f, value, &at)?;
                            let from = f.at(&old, 1);
                            f.copy(&at, &from, size);
                            Ok(())
                        })?;
                        self.f.when(&added, |f| {
                            let rank = f.bin(Binary::Xor, &i, &i64v(-1));
                            let entry = self.cx.entry(f, ty, head, &rank)?;
                            let at = f.at(&entry, off);
                            self.cx.drop_at(f, value, &at)?;
                            self.cx.drop_at(f, key, &entry)?;
                            f.call(
                                LlvmTy::Void,
                                "@fortis_tree_remove",
                                &[head.clone(), rank, i64v(i64::from(stride))],
                            );
                            Ok(())
                        })?;
                    }
                }
                self.none()
            }
            _ => return Err(Error::new(format!("unknown map method {name}"))),
        })
    }
}
