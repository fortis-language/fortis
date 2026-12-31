//! Arenas: a budget in bytes, blocks released together, and checked views.
//!
//! An arena value is its number. Open arenas form a stack linked through the
//! frames that opened them, so a view into a closed arena is recognized by its
//! number and stops the program.

use fortis_check::{Layout, Size};
use fortis_diagnostics::Span;
use fortis_graph::{BlockId, End, Instr, Op, Reg, RegionId, Ty};
use fortis_trap::Reason;

use super::body::Body;
use super::fun::{Fun, I64, i64v};
use super::glue::{Glue, cause_code, item};
use super::types::Val;
use super::Cx;
use crate::writer::{Binary, Cast, IntPred, LlvmTy, Value};
use crate::{Error, sites};

/// An arena opened by this body and the region that closes it.
pub(super) struct Region {
    at: (BlockId, usize),
    region: RegionId,
    record: Value,
}

/// Bytes of `{ id, previous record, bytes left, blocks, label, position }`.
///
/// The position counts the slots handed out so far. It stands in for the address
/// of an empty view; strings live outside the slots and do not advance it.
const RECORD: u32 = 48;

impl Body<'_, '_> {
    pub fn open_arenas(&mut self, order: &[BlockId]) -> Result<(), Error> {
        for id in order {
            let block = &self.graph.blocks[id.0 as usize];
            for (i, instr) in block.instrs.iter().enumerate() {
                if !matches!(instr, Instr::Set { op: Op::Arena { .. }, .. }) {
                    continue;
                }
                let region = match block.end {
                    End::Goto(next) => self.graph.blocks[next.0 as usize].region,
                    _ => block.region,
                };
                let record = self.f.slot(RECORD);
                self.f.zero(&record, RECORD);
                self.arenas.push(Region { at: (*id, i), region, record });
            }
        }
        Ok(())
    }

    /// Closes arenas whose region does not contain `now`, innermost first.
    pub fn close_arenas(&mut self, now: Option<RegionId>) {
        let over = self.arenas.iter().rev()
            .filter(|a| now.is_none_or(|r| !self.graph.outlives(a.region, r)))
            .map(|a| a.record.clone()).collect::<Vec<_>>();
        for record in over {
            self.f.call(LlvmTy::Void, "@ft.arena_close", &[record]);
        }
    }

    pub fn arena(&mut self, cap: Reg, site: Reg, span: Span) -> Result<(Ty, Val), Error> {
        let cap = self.scalar(cap, &Ty::Resource)?;
        let named = self.defs.get(&site).map_or(span, |(_, span)| *span);
        let table = self.cx.unit.sites;
        let label = table.index_of(named, Reason::ArenaExhausted)
            .map(|i| sites::operation(&table.entries()[i as usize], self.cx.unit.files)).unwrap_or_default();
        let label = self.cx.text(&label);
        let bad = self.f.icmp(IntPred::Slt, &cap, &i64v(0));
        self.exhausted(&bad, &label, named)?;
        let record = self.arenas.iter().find(|a| a.at == self.here).map(|a| a.record.clone())
            .ok_or_else(|| Error::new("arena outside the body order"))?;
        let id = self.f.call(LlvmTy::Ptr, "@ft.arena_open", &[record, cap, label]);
        Ok((Ty::Arena, Val::One(id)))
    }

    /// Stops when the budget is spent; the message names the arena.
    fn exhausted(&mut self, bad: &Value, label: &Value, span: Span) -> Result<(), Error> {
        let raw = self.f.call(LlvmTy::Ptr, "@ft.raw", std::slice::from_ref(label));
        let len = self.f.call(I64, "@ft.text_len", std::slice::from_ref(label));
        let bytes = self.f.at(&raw, 8);
        let bytes = self.f.cast(Cast::Ptrtoint, &bytes, I64);
        self.guard_with(bad, span, Reason::ArenaExhausted, &bytes, &len)
    }

    /// Record of an open arena; a closed one stops the program.
    fn opened(&mut self, id: &Value, span: Span) -> Result<Value, Error> {
        let record = self.f.call(LlvmTy::Ptr, "@ft.arena_find", std::slice::from_ref(id));
        let closed = self.f.is_null(&record);
        if self.cx.unit.sites.index_of(span, Reason::EscapedArena).is_some() {
            self.guard(&closed, span, Reason::EscapedArena)?;
        }
        Ok(record)
    }

    /// Takes `cost` bytes from the budget and returns room for the items.
    fn room(&mut self, record: &Value, bytes: &Value, release: &Value) -> Value {
        self.f.call(LlvmTy::Ptr, "@ft.arena_block", &[record.clone(), bytes.clone(), release.clone()])
    }

    /// Moves the slot position forward and returns where it was.
    fn advance(&mut self, record: &Value, slots: &Value) -> Value {
        let at = self.f.at(record, 40);
        let now = self.f.load(I64, &at);
        let next = self.f.bin(Binary::Add, &now, slots);
        self.f.store(&next, &at);
        now
    }

    fn span_of(&mut self, items: &Value, len: &Value, id: &Value) -> Val {
        let out = self.f.slot(24);
        self.f.store(items, &out);
        let at = self.f.at(&out, 8);
        self.f.store(len, &at);
        let at = self.f.at(&out, 16);
        self.f.store(id, &at);
        Val::Mem(out)
    }

    pub fn arena_method(&mut self, id: &Value, name: &str, args: &[Reg], span: Span, want: Option<&Ty>) -> Result<(Ty, Val), Error> {
        let record = self.opened(id, span)?;
        if name == "copy_out" {
            let (ty, val) = self.plain(args[0])?;
            let (Ty::Span(inner) | Ty::MutSpan(inner)) = &ty else {
                return Err(Error::new(format!("{} is not a view", ty.name())));
            };
            let (items, len) = self.view_parts(&ty, &val, span)?;
            let result = Ty::List(inner.clone());
            let new = self.new_list(&result, &len)?;
            let (_, room) = super::glue::header(&mut self.f, &new);
            let stride = self.cx.types.stride(inner)?;
            self.f.each(&len, |f, i| {
                let (to, from) = (item(f, &room, i, stride), item(f, &items, i, stride));
                self.cx.copy_at(f, inner, &to, &from)
            })?;
            return Ok((result, Val::One(new)));
        }
        let ty = want.cloned().ok_or_else(|| Error::new(format!("{name} has no result type")))?;
        let (Ty::Span(inner) | Ty::MutSpan(inner)) = &ty else {
            return Err(Error::new(format!("{} is not a view", ty.name())));
        };
        let left_at = self.f.at(&record, 16);
        let left = self.f.load(I64, &left_at);
        let label_at = self.f.at(&record, 32);
        let label = self.f.load(LlvmTy::Ptr, &label_at);
        let size = self.cx.types.stride(inner)?;
        match name {
            "alloc" => {
                // The arena owns a copy; the argument stays with its owner.
                let val = self.value(args[0], inner)?;
                let val = self.duplicate(inner, &val)?;
                let from = self.mem(&val, inner)?;
                let cost = self.f.slot(8);
                self.f.store(&i64v(0), &cost);
                let layout = Layout::new(self.cx.unit.program);
                self.cx.measure(&mut self.f, &layout, inner, &from, &cost)?;
                let cost = self.f.load(I64, &cost);
                let free = self.f.icmp(IntPred::Slt, &cost, &i64v(1));
                let cost = self.f.pick(&free, &i64v(1), &cost);
                let bad = self.f.icmp(IntPred::Slt, &left, &cost);
                self.exhausted(&bad, &label, span)?;
                let now = self.f.bin(Binary::Sub, &left, &cost);
                self.f.store(&now, &left_at);
                let text = |t: &Ty| matches!(t, Ty::Str);
                let slots = !(text(inner) || matches!(&**inner, Ty::Optional(t, faults) if faults.is_unnamed_only() && text(t)));
                self.advance(&record, &i64v(i64::from(slots)));
                let release = if self.cx.types.owns(inner)? {
                    Value::new(LlvmTy::Ptr, self.cx.glue(Glue::Drop, inner))
                } else {
                    self.null()
                };
                let items = self.room(&record, &i64v(i64::from(size)), &release);
                self.write(&Val::Mem(from), inner, &items)?;
                let out = self.span_of(&items, &i64v(1), id);
                Ok((ty, out))
            }
            "alloc_zeroed" => {
                let count = self.index(args[0])?;
                let Size::Fixed(unit) = Layout::new(self.cx.unit.program).size_of(inner) else {
                    return Err(Error::new(format!("{} has no fixed size", inner.name())));
                };
                let fits = self.f.bin(Binary::Sdiv, &left, &i64v(unit.max(1) as i64));
                // A negative count is a huge unsigned one.
                let bad = self.f.icmp(IntPred::Ugt, &count, &fits);
                self.exhausted(&bad, &label, span)?;
                let cost = self.f.bin(Binary::Mul, &count, &i64v(unit.max(1) as i64));
                let now = self.f.bin(Binary::Sub, &left, &cost);
                self.f.store(&now, &left_at);
                let bytes = self.f.bin(Binary::Mul, &count, &i64v(i64::from(size)));
                let release = self.null();
                let items = self.room(&record, &bytes, &release);
                self.f.zero_n(&items, &bytes);
                let position = self.advance(&record, &count);
                let none = self.f.icmp(IntPred::Eq, &count, &i64v(0));
                let position = self.f.cast(Cast::Inttoptr, &position, LlvmTy::Ptr);
                let items = self.f.pick(&none, &position, &items);
                let out = self.span_of(&items, &count, id);
                Ok((ty, out))
            }
            _ => Err(Error::new(format!("unknown arena method {name}"))),
        }
    }

    /// Items and length of a view whose arena is still open.
    fn view_parts(&mut self, ty: &Ty, val: &Val, span: Span) -> Result<(Value, Value), Error> {
        let at = self.mem(val, ty)?;
        let items = self.f.load(LlvmTy::Ptr, &at);
        let len_at = self.f.at(&at, 8);
        let len = self.f.load(I64, &len_at);
        let id_at = self.f.at(&at, 16);
        let id = self.f.load(LlvmTy::Ptr, &id_at);
        self.opened(&id, span)?;
        Ok((items, len))
    }

    pub fn span_method(&mut self, ty: &Ty, val: &Val, name: &str, args: &[Reg], span: Span) -> Result<(Ty, Val), Error> {
        let (Ty::Span(inner) | Ty::MutSpan(inner)) = ty else {
            return Err(Error::new(format!("{} is not a view", ty.name())));
        };
        let (items, len) = self.view_parts(ty, val, span)?;
        let i = self.index(args[0])?;
        let some = self.f.icmp(IntPred::Ult, &i, &len);
        let stride = self.cx.types.stride(inner)?;
        let at = item(&mut self.f, &items, &i, stride);
        let cause = self.cause(span, Reason::IndexOutOfBounds);
        match name {
            "get" => {
                let whole = Ty::optional(inner.clone());
                let val = self.view(&whole, inner, &some, &at, &cause)?;
                Ok((whole, val))
            }
            "set" => {
                // Writable views hold only numbers, whose cost never changes.
                let new = self.consume(args[1], inner)?;
                let whole = Ty::optional(Ty::Unit);
                let val = self.maybe(&whole, &some, &cause, |body, _| body.write(&new, inner, &at))?;
                Ok((whole, val))
            }
            _ => Err(Error::new(format!("unknown view method {name}"))),
        }
    }
}

impl Cx<'_> {
    /// Adds the arena cost of the value at `at` to the counter at `sum`.
    fn measure(&mut self, f: &mut Fun, layout: &Layout, ty: &Ty, at: &Value, sum: &Value) -> Result<(), Error> {
        let more = |f: &mut Fun, by: &Value| {
            let now = f.load(I64, sum);
            let now = f.bin(Binary::Add, &now, by);
            f.store(&now, sum);
        };
        match layout.size_of(ty) {
            Size::Fixed(n) => {
                more(f, &i64v(n as i64));
                return Ok(());
            }
            Size::Unknown => return Err(Error::new(format!("{} has no arena size", ty.name()))),
            Size::Dynamic => {}
        }
        match ty {
            Ty::Str => {
                let text = f.load(LlvmTy::Ptr, at);
                let len = f.call(I64, "@ft.text_len", &[text]);
                more(f, &len);
            }
            Ty::Optional(inner, faults) if faults.is_unnamed_only() => {
                more(f, &i64v(1));
                let present = f.load(LlvmTy::Int(1), at);
                f.when(&present, |f| {
                    let at = f.at(at, 1);
                    self.measure(f, layout, inner, &at, sum)
                })?;
            }
            Ty::Optional(inner, _) => {
                more(f, &i64v(9));
                let present = f.load(LlvmTy::Int(1), at);
                f.when(&present, |f| {
                    let at = f.at(at, 1);
                    self.measure(f, layout, inner, &at, sum)
                })?;
                let arms = self.named_codes(ty)?;
                if !arms.is_empty() {
                    let absent = f.not(&present);
                    f.when(&absent, |f| {
                        let code = cause_code(f, at);
                        let after = f.w.fresh_label();
                        let prepared: Vec<_> = arms
                            .iter()
                            .map(|(code, atom)| {
                                (*code, f.w.fresh_label(), atom.clone())
                            })
                            .collect();
                        let table = prepared
                            .iter()
                            .map(|(code, label, _)| {
                                (Value::int(64, i64::from(*code)), *label)
                            })
                            .collect::<Vec<_>>();
                        f.w.switch(&code, after, &table);
                        for (_, label, atom) in prepared {
                            f.w.block(label);
                            let at = f.at(at, 9);
                            self.measure(f, layout, &atom, &at, sum)?;
                            f.w.br(after);
                        }
                        f.w.block(after);
                        Ok(())
                    })?;
                }
            }
            Ty::Data(..) => for field in self.types.fields(ty)? {
                let at = f.at(at, field.offset);
                self.measure(f, layout, &field.ty, &at, sum)?;
            },
            Ty::Enum(_) => self.by_case(f, ty, at, false, |cx, f, case| {
                for field in &case.fields {
                    let at = f.at(at, field.offset);
                    cx.measure(f, layout, &field.ty, &at, sum)?;
                }
                Ok(())
            })?,
            Ty::Span(inner) | Ty::MutSpan(inner) => {
                let items = f.load(LlvmTy::Ptr, at);
                let len_at = f.at(at, 8);
                let len = f.load(I64, &len_at);
                let stride = self.types.stride(inner)?;
                f.each(&len, |f, i| {
                    let at = item(f, &items, i, stride);
                    let one = f.slot(8);
                    f.store(&i64v(0), &one);
                    self.measure(f, layout, inner, &at, &one)?;
                    let cost = f.load(I64, &one);
                    let free = f.icmp(IntPred::Slt, &cost, &i64v(1));
                    let cost = f.pick(&free, &i64v(1), &cost);
                    more(f, &cost);
                    Ok::<_, Error>(())
                })?;
            }
            _ => return Err(Error::new(format!("{} has no arena size", ty.name()))),
        }
        Ok(())
    }
}
