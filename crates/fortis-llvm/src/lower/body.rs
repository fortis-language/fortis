//! One function: registers, places, ownership transfer, and calls.

use std::collections::{BTreeMap, BTreeSet};

use fortis_diagnostics::Span;
use fortis_graph::{BlockId, End, Graph, Instr, Op, Reg, Ty, UNPLACED, VerifiedMir};
use fortis_trap::Reason;
use fortis_tree::{BindingId, UnOp};

use super::fun::{Fun, I1, I64, i64v, no, null, unit, yes};
use super::glue::cause_code;
use super::owned::{LastUse, Owned, is_fresh, last_uses};
use super::types::{Field, Val, plain};
use super::{Cx, Routine};
use crate::Error;
use crate::writer::{Binary, Cast, IntPred, Label, LlvmTy, Value};

/// Who releases the memory reached through a place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Root {
    /// A slot of this function.
    Own,
    /// A second name for an owned value; `true` once the path crosses a pointer
    /// shared with the owner.
    Look(bool),
    Alien,
}

#[derive(Clone, Debug)]
pub(super) struct Place {
    pub at: Value,
    pub root: Root,
}

struct Slot {
    at: Value,
    ty: Ty,
}

/// An owned intermediate value and the flag telling whether it is still here.
struct Temp {
    at: Value,
    ty: Ty,
    live: Value,
}

pub(super) struct Body<'a, 'm> {
    pub cx: &'m mut Cx<'a>,
    pub f: Fun,
    pub name: String,
    pub graph: &'a Graph,
    pub routine: &'a Routine<'a>,
    owned: Owned,
    slots: BTreeMap<BindingId, Slot>,
    regs: BTreeMap<Reg, (Ty, Val)>,
    temps: BTreeMap<Reg, Temp>,
    last: LastUse,
    pub defs: BTreeMap<Reg, (&'a Op, Span)>,
    /// Collection length seen by the first step of a walk, per position binding.
    pub walks: BTreeMap<BindingId, Value>,
    pub sorts: BTreeMap<BindingId, Value>,
    pub arenas: Vec<super::arena::Region>,
    pub here: (BlockId, usize),
    line: Option<Value>,
}

/// Emits one body into the module.
pub(super) fn emit(cx: &mut Cx<'_>, name: &str) -> Result<(), Error> {
    let routine = cx.routine(name)?;
    let graph = routine.graph;
    VerifiedMir::new(graph, cx.unit.sites).map_err(|e| Error::new(e.to_string()))?;
    let owned = Owned::new(cx, routine)?;
    let defs = graph.blocks.iter().flat_map(|b| &b.instrs).filter_map(|i| match i {
        Instr::Set { dest, op, span } => Some((*dest, (op, *span))),
        _ => None,
    }).collect();
    let mut body = Body {
        f: Fun::new(graph.blocks.len() as u32), name: name.to_string(), graph, routine, owned,
        slots: BTreeMap::new(), regs: BTreeMap::new(), temps: BTreeMap::new(),
        last: LastUse::new(), defs, walks: BTreeMap::new(), sorts: BTreeMap::new(), arenas: Vec::new(),
        here: (BlockId(0), 0), line: None, cx,
    };
    let head = body.head(name)?;
    let head = match body.cx.dbg_scope(name) {
        Some(id) => format!("{head} !dbg !{id}"),
        None => head,
    };
    body.function(name)?;
    let Body { f, cx, .. } = body;
    cx.out.push_str(&f.finish(&head));
    Ok(())
}

impl<'a> Cx<'a> {
    /// Result type of a body; `Unit` when it returns nothing.
    pub fn result(&self, name: &str) -> Result<Ty, Error> {
        Ok(self.routine(name)?.graph.result.clone().unwrap_or(Ty::Unit))
    }

    /// Machine parameters: the environment of a closure first, then the language
    /// parameters (packed values by address), then room for a packed result.
    pub fn signature(&mut self, name: &str) -> Result<(LlvmTy, Vec<(String, LlvmTy)>), Error> {
        let routine = self.routine(name)?;
        let mut params = Vec::new();
        if !routine.captures.is_empty() {
            params.push(("%env".to_string(), LlvmTy::Ptr));
        }
        for (i, (_, _, ty)) in routine.graph.params.iter().enumerate() {
            match self.types.scalar(ty)? {
                Some(LlvmTy::Void) => {}
                Some(ty) => params.push((format!("%arg{i}"), ty)),
                None => params.push((format!("%arg{i}"), LlvmTy::Ptr)),
            }
        }
        let result = self.result(name)?;
        Ok(match self.types.scalar(&result)? {
            Some(ty) => (ty, params),
            None => {
                params.push(("%out".into(), LlvmTy::Ptr));
                (LlvmTy::Void, params)
            }
        })
    }

    /// Captured bindings with their types and offsets inside the environment,
    /// whose first two words release and duplicate it.
    pub fn captured(&mut self, name: &str) -> Result<(Vec<(BindingId, Ty, u64)>, u32), Error> {
        let routine = self.routine(name)?;
        let mut at = 16;
        let mut out = Vec::new();
        for (i, id) in routine.captures.iter().enumerate() {
            let ty = routine.graph.binding_types.get(id)
                .or_else(|| self.captured_as.get(name)?.get(i))
                .ok_or_else(|| Error::new(format!("captured binding {} has no type", id.0)))?.clone();
            let size = self.types.size(&ty)?;
            out.push((*id, ty, u64::from(at)));
            at += size;
        }
        Ok((out, at))
    }
}

impl<'a> Body<'a, '_> {
    /// Parameters carry no LLVM pointer attributes. A fault view may keep a
    /// pointer argument alive past the return through `%out`; never add
    /// `captures(none)`, `noalias`, `readonly` or `dereferenceable` here.
    fn head(&mut self, name: &str) -> Result<String, Error> {
        let (result, params) = self.cx.signature(name)?;
        let list = params.iter().map(|(n, t)| format!("{t} {n}")).collect::<Vec<_>>().join(", ");
        Ok(format!("{result} {}({list})", self.cx.symbol(name)))
    }

    fn function(&mut self, name: &str) -> Result<(), Error> {
        let order = self.graph.reverse_postorder();
        let captured = self.cx.captured(name)?.0;
        let mentioned = order.iter().flat_map(|id| &self.graph.blocks[id.0 as usize].instrs)
            .filter_map(|instr| match instr {
                Instr::Store { binding, .. } | Instr::Set { op: Op::Load { binding, .. }, .. } => Some(*binding),
                _ => None,
            }).chain(self.graph.params.iter().map(|(id, _, _)| *id)).collect::<BTreeSet<_>>();
        for binding in mentioned {
            let ty = self.graph.binding_types.get(&binding)
                .or_else(|| self.graph.params.iter().find(|(id, _, _)| *id == binding).map(|(_, _, ty)| ty))
                .or_else(|| captured.iter().find(|(id, _, _)| *id == binding).map(|(_, ty, _)| ty))
                .ok_or_else(|| Error::new(format!("binding {} has no MIR type", binding.0)))?.clone();
            let size = self.cx.types.size(&ty)?;
            let at = self.f.slot(size);
            // A scope closes its cells even on a path that created none.
            let cell = matches!(&ty, Ty::Cell(_)) || matches!(&ty, Ty::Optional(t, _) if matches!(**t, Ty::Cell(_)));
            if cell || self.owned.bindings.contains(&binding) {
                self.f.zero(&at, size);
            }
            self.slots.insert(binding, Slot { at, ty });
        }
        for (i, (id, _, ty)) in self.graph.params.iter().enumerate() {
            let at = self.slots[id].at.clone();
            match self.cx.types.scalar(ty)? {
                Some(LlvmTy::Void) => {}
                Some(scalar) => self.f.store(&Value::new(scalar, format!("%arg{i}")), &at),
                None if self.owned.kept.contains(id) => {
                    self.cx.copy_at(&mut self.f, ty, &at, &Value::new(LlvmTy::Ptr, format!("%arg{i}")))?;
                }
                None => {
                    let size = self.cx.types.size(ty)?;
                    self.f.copy(&at, &Value::new(LlvmTy::Ptr, format!("%arg{i}")), size);
                }
            }
        }
        for (id, ty, offset) in captured {
            let Some(slot) = self.slots.get(&id).map(|s| s.at.clone()) else { continue };
            let from = self.f.at(&Value::new(LlvmTy::Ptr, "%env"), offset);
            if self.owned.bindings.contains(&id) {
                self.cx.copy_at(&mut self.f, &ty, &slot, &from)?;
            } else {
                let size = self.cx.types.size(&ty)?;
                self.f.copy(&slot, &from, size);
            }
        }
        self.find_temps(&order)?;
        self.open_walks(&order);
        self.open_sorts(&order);
        self.open_arenas(&order)?;

        let result = self.graph.result.clone().unwrap_or(Ty::Unit);
        let scalar = self.cx.types.scalar(&result)?;
        let kept = match &scalar {
            Some(LlvmTy::Void) => None,
            Some(_) => Some(self.f.slot(16)),
            None => Some(Value::new(LlvmTy::Ptr, "%out")),
        };
        let leave = self.f.w.fresh_label();
        self.f.w.br(Label(self.graph.entry().0));
        for id in order {
            self.f.w.block(Label(id.0));
            let block = &self.graph.blocks[id.0 as usize];
            self.close_arenas(Some(block.region));
            for (i, instr) in block.instrs.iter().enumerate() {
                self.here = (id, i);
                self.instr(instr)?;
                self.drop_dead(i)?;
            }
            self.here = (id, block.instrs.len());
            match block.end {
                End::Goto(next) => self.f.w.br(Label(next.0)),
                End::Branch { cond, then, other } => {
                    let cond = self.scalar(cond, &Ty::Bool)?;
                    self.f.w.branch(&cond, Label(then.0), Label(other.0));
                }
                End::Return(value) => {
                    if let (Some(reg), Some(at)) = (value, &kept) {
                        let v = self.consume(reg, &result)?;
                        self.write(&v, &result, at)?;
                    } else if kept.is_some() {
                        return Err(Error::new("non-void MIR body returns nothing"));
                    }
                    self.f.w.br(leave);
                }
                End::Stop if kept.is_none() => self.f.w.br(leave),
                End::Stop => return Err(Error::new("non-void MIR body reached a valueless exit")),
            }
        }
        self.f.w.block(leave);
        self.close_arenas(None);
        self.release_all()?;
        match (scalar, kept) {
            (Some(ty), Some(at)) => {
                let v = self.f.load(ty, &at);
                self.f.w.ret(Some(&v));
            }
            _ => self.f.w.ret(None),
        }
        Ok(())
    }

    fn release_all(&mut self) -> Result<(), Error> {
        for id in self.owned.bindings.clone() {
            if let Some((at, ty)) = self.slots.get(&id).map(|s| (s.at.clone(), s.ty.clone())) {
                self.cx.drop_at(&mut self.f, &ty, &at)?;
            }
        }
        let crossing = self.temps.keys().copied().filter(|r| self.last[r].is_none()).collect::<Vec<_>>();
        for reg in crossing {
            self.drop_temp(reg)?;
        }
        Ok(())
    }

    /// Gives every owned intermediate value a slot and a presence flag.
    fn find_temps(&mut self, order: &[BlockId]) -> Result<(), Error> {
        let mut found = BTreeSet::new();
        for id in order {
            for instr in &self.graph.blocks[id.0 as usize].instrs {
                let Instr::Set { dest, op, .. } = instr else { continue };
                let constant = match op {
                    Op::BeforeRun { name } => self.cx.unit.constants.get(name).is_some_and(super::data::allocates),
                    _ => false,
                };
                let Some(ty) = self.reg_ty(*dest) else { continue };
                if (constant || is_fresh(self.graph, op, Some(ty))) && !matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) && self.cx.types.owns(ty)? {
                    found.insert(*dest);
                }
            }
        }
        let last = last_uses(
            self.graph,
            &self.owned.bindings,
            &found,
            &mut self.cx.types,
        )?;
        self.last = last;
        for reg in found {
            if self.last[&reg].is_none() {
                let live = self.f.flag();
                let ty = self.reg_ty(reg).cloned().unwrap_or(Ty::Unit);
                let size = self.cx.types.size(&ty)?;
                let at = self.f.slot(size);
                self.temps.insert(reg, Temp { at, ty, live });
            }
        }
        Ok(())
    }

    fn drop_temp(&mut self, reg: Reg) -> Result<(), Error> {
        let Some(Temp { at, ty, live }) = self.temps.get(&reg) else { return Ok(()) };
        let (at, ty, live) = (at.clone(), ty.clone(), live.clone());
        let held = self.f.load(I1, &live);
        self.f.when(&held, |f| self.cx.drop_at(f, &ty, &at))?;
        self.f.store(&no(), &live);
        Ok(())
    }

    fn drop_dead(&mut self, i: usize) -> Result<(), Error> {
        let (block, _) = self.here;
        let dead = self.temps.keys().copied().filter(|r| self.last[r] == Some(i)
            && self.graph.blocks[block.0 as usize].instrs.iter()
                .any(|x| matches!(x, Instr::Set { dest, .. } if dest == r))).collect::<Vec<_>>();
        for reg in dead {
            self.drop_temp(reg)?;
        }
        Ok(())
    }

    fn instr(&mut self, instr: &'a Instr) -> Result<(), Error> {
        match instr {
            Instr::Set { dest, op, span } => {
                let (ty, val) = self.op(*dest, op, *span).map_err(|e| match e {
                    Error::Failed(m) => Error::Failed(format!("{span:?}: {m}")),
                    other => other,
                })?;
                self.define(*dest, op, ty, val)
            }
            Instr::Store { binding, value, .. } => self.store(*binding, *value),
            Instr::Drop { .. } => Ok(()),
        }
    }

    fn define(&mut self, dest: Reg, op: &Op, ty: Ty, val: Val) -> Result<(), Error> {
        let fresh = is_fresh(self.graph, op, Some(&ty)) || matches!(op, Op::BeforeRun { .. }) && self.last.contains_key(&dest);
        if fresh && !matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) && self.cx.types.owns(&ty)? {
            if !self.temps.contains_key(&dest) {
                let size = self.cx.types.size(&ty)?;
                let (at, live) = (self.f.slot(size), self.f.flag());
                self.last.entry(dest).or_insert(None);
                self.temps.insert(dest, Temp { at, ty: ty.clone(), live });
            }
            self.drop_temp(dest)?;
            let (at, live) = (self.temps[&dest].at.clone(), self.temps[&dest].live.clone());
            self.write(&val, &ty, &at)?;
            self.f.store(&yes(), &live);
            let val = if matches!(val, Val::Mem(_)) { Val::Mem(at.clone()) } else { val };
            self.regs.insert(dest, (ty, val));
        } else {
            self.regs.insert(dest, (ty, val));
        }
        Ok(())
    }

    fn store(&mut self, binding: BindingId, value: Reg) -> Result<(), Error> {
        if matches!(self.op_of(value), Some(Op::Replace { .. })) {
            return Ok(());
        }
        if let Some(walk) = self.walks.get(&binding).cloned()
            && matches!(self.op_of(value), Some(Op::Const(text)) if text == "0")
        {
            self.f.store(&i64v(-1), &walk);
        }
        let slot = self.slots.get(&binding).ok_or_else(|| Error::new("store to an unknown binding"))?;
        let (at, ty) = (slot.at.clone(), slot.ty.clone());
        let owned = self.owned.bindings.contains(&binding);
        let val = if owned && self.owned.absences.contains(&self.here) {
            let (from, val) = self.plain(value)?;
            if absence_rejects_named(&from, &ty) {
                return Err(Error::new("named faults do not carry through absence"));
            }
            let empty = self.absence(&from, &val, &ty)?;
            Val::Mem(empty)
        } else if owned {
            self.consume(value, &ty)?
        } else {
            self.value(value, &ty)?
        };
        if owned {
            // The new value may be a part of the old one, so it is taken first.
            let val = self.snapshot(&val, &ty)?;
            self.cx.drop_at(&mut self.f, &ty, &at)?;
            return self.write(&val, &ty, &at);
        }
        self.write(&val, &ty, &at)
    }

    // ---- registers ----

    pub fn binding(&self, id: BindingId) -> Result<(Ty, Value), Error> {
        self.slots.get(&id).map(|s| (s.ty.clone(), s.at.clone()))
            .ok_or_else(|| Error::new(format!("binding {} has no slot", id.0)))
    }

    pub fn reg_ty(&self, reg: Reg) -> Option<&'a Ty> {
        self.graph.reg_types.get(reg.0 as usize).and_then(Option::as_ref)
    }

    pub fn op_of(&self, reg: Reg) -> Option<&'a Op> {
        self.defs.get(&reg).map(|(op, _)| *op)
    }

    pub fn raw(&self, reg: Reg) -> Result<(Ty, Val), Error> {
        self.regs.get(&reg).cloned().ok_or_else(|| Error::new(format!("r{} has no value", reg.0)))
    }

    /// The value with references followed.
    pub fn plain(&mut self, reg: Reg) -> Result<(Ty, Val), Error> {
        let (ty, val) = self.raw(reg)?;
        self.follow(ty, val)
    }

    pub fn follow(&mut self, mut ty: Ty, mut val: Val) -> Result<(Ty, Val), Error> {
        while let Ty::Ref(inner) | Ty::MutRef(inner) = ty {
            let at = self.mem(&val, &Ty::Ref(inner.clone()))?;
            let to = match val {
                Val::One(p) => p,
                Val::Mem(_) => self.f.load(LlvmTy::Ptr, &at),
            };
            ty = *inner;
            val = self.read(&ty, &to)?;
        }
        Ok((ty, val))
    }

    /// The value converted to `want`; ownership stays where it was.
    pub fn value(&mut self, reg: Reg, want: &Ty) -> Result<Val, Error> {
        if matches!(want, Ty::Ref(_) | Ty::MutRef(_)) {
            let (ty, val) = self.raw(reg)?;
            if matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) {
                return Ok(val);
            }
            if let Some(Op::Const(text)) = self.op_of(reg)
                && text.len() >= 2
                && text.starts_with('"')
                && text.ends_with('"')
            {
                return Ok(Val::One(self.cx.text_at(&text[1..text.len() - 1])));
            }
            if plain(want) == &ty && let Some(place) = self.place(reg)? {
                return Ok(Val::One(place.at));
            }
            let val = self.coerce(&ty, val, plain(want))?;
            let at = self.snapshot(&val, plain(want))?;
            return Ok(Val::One(self.mem(&at, plain(want))?));
        }
        let (ty, val) = self.plain(reg)?;
        self.coerce(&ty, val, want)
    }

    pub fn scalar(&mut self, reg: Reg, want: &Ty) -> Result<Value, Error> {
        match self.value(reg, want)? {
            Val::One(v) => Ok(v),
            Val::Mem(_) => Err(Error::new(format!("{} is not a scalar", want.name()))),
        }
    }

    /// Integer operand widened to 64 bits; values outside `i64` stay outside any
    /// collection.
    pub fn index(&mut self, reg: Reg) -> Result<Value, Error> {
        let (ty, val) = self.plain(reg)?;
        let (Ty::Int(w), Val::One(v)) = (&ty, val) else {
            return Err(Error::new(format!("{} is not an index", ty.name())));
        };
        Ok(match w.bits {
            64 if w.signed => v,
            64 => {
                let huge = self.f.icmp(IntPred::Slt, &v, &i64v(0));
                self.f.pick(&huge, &i64v(i64::MAX), &v)
            }
            128 => {
                let short = self.f.cast(Cast::Trunc, &v, I64);
                let back = self.f.cast(Cast::Sext, &short, LlvmTy::Int(128));
                let fits = self.f.icmp(IntPred::Eq, &back, &v);
                self.f.pick(&fits, &short, &i64v(i64::MAX))
            }
            _ => self.f.cast(if w.signed { Cast::Sext } else { Cast::Zext }, &v, I64),
        })
    }

    // ---- memory ----

    pub fn read(&mut self, ty: &Ty, at: &Value) -> Result<Val, Error> {
        Ok(match self.cx.types.scalar(ty)? {
            Some(scalar) => Val::One(self.f.load(scalar, at)),
            None => Val::Mem(at.clone()),
        })
    }

    pub fn write(&mut self, val: &Val, ty: &Ty, at: &Value) -> Result<(), Error> {
        match val {
            Val::One(v) => self.f.store(v, at),
            Val::Mem(from) => {
                let size = self.cx.types.size(ty)?;
                self.f.copy(at, from, size);
            }
        }
        Ok(())
    }

    /// Address of the value, spilling a scalar.
    pub fn mem(&mut self, val: &Val, ty: &Ty) -> Result<Value, Error> {
        match val {
            Val::Mem(at) => Ok(at.clone()),
            Val::One(_) => {
                let size = self.cx.types.size(ty)?;
                let at = self.f.slot(size);
                self.write(val, ty, &at)?;
                Ok(at)
            }
        }
    }

    /// A private copy of the bytes that later writes cannot change.
    pub fn snapshot(&mut self, val: &Val, ty: &Ty) -> Result<Val, Error> {
        match val {
            Val::One(_) => Ok(val.clone()),
            Val::Mem(from) => {
                let size = self.cx.types.size(ty)?;
                let at = self.f.slot(size);
                self.f.copy(&at, from, size);
                Ok(Val::Mem(at))
            }
        }
    }

    // ---- places ----

    /// Address the register was read from, when it names a place.
    pub fn place(&mut self, reg: Reg) -> Result<Option<Place>, Error> {
        self.place_mode(reg, false)
    }

    fn place_mode(&mut self, reg: Reg, moving: bool) -> Result<Option<Place>, Error> {
        let Some(op) = self.op_of(reg) else { return Ok(None) };
        Ok(match op {
            Op::Load { binding, .. } => {
                if moving && let Some(value) = self.renamed(*binding) {
                    return self.place_mode(value, moving);
                }
                let slot = &self.slots[binding];
                let at = slot.at.clone();
                if matches!(slot.ty, Ty::Ref(_) | Ty::MutRef(_)) {
                    let at = self.f.load(LlvmTy::Ptr, &at);
                    return Ok(Some(Place { at, root: Root::Alien }));
                }
                let lent = self.routine.captures.contains(binding)
                    || self.graph.params.iter().any(|(id, _, _)| id == binding);
                let root = if self.owned.bindings.contains(binding) {
                    Root::Own
                } else if lent {
                    Root::Alien
                } else {
                    Root::Look(false)
                };
                Some(Place { at, root })
            }
            Op::Field { base, name } => {
                let Some(from) = self.owner_place_mode(*base, moving)? else { return Ok(None) };
                let ty = plain(&self.raw(*base)?.0).clone();
                let (ty, from) = self.through_pointer(ty, from);
                Some(self.field_place(&ty, from, name)?.1)
            }
            Op::Index { base, at } => {
                let Some(from) = self.owner_place_mode(*base, moving)? else { return Ok(None) };
                let ty = plain(&self.raw(*base)?.0).clone();
                Some(self.item_place(&ty, from, *at, None)?.1)
            }
            Op::Next { source, at, value } => {
                let ty = plain(&self.raw(*source)?.0).clone();
                if !matches!(ty, Ty::List(_) | Ty::Map(..)) {
                    return Ok(None);
                }
                let Some(from) = self.owner_place(*source)? else { return Ok(None) };
                let head = self.f.load(LlvmTy::Ptr, &from.at);
                let i = self.index(*at)?;
                let mut at = self.cx.entry(&mut self.f, &ty, &head, &i)?;
                if *value && let Ty::Map(key, _, _) = &ty {
                    at = self.f.at(&at, u64::from(self.cx.types.size(key)?));
                }
                Some(Place { at, root: from.root.behind() })
            }
            Op::Inside(base) => {
                let Some(from) = self.owner_place_mode(*base, moving)? else { return Ok(None) };
                let at = self.f.at(&from.at, 1);
                Some(Place { at, root: from.root })
            }
            Op::FaultPart { value: base, .. } => {
                let Some(from) = self.owner_place(*base)? else { return Ok(None) };
                let at = self.f.at(&from.at, 9);
                Some(Place { at, root: from.root })
            }
            Op::Unary { op: UnOp::Deref, value } => {
                let (_, val) = self.plain(*value)?;
                match val {
                    Val::One(at) => Some(Place { at, root: Root::Alien }),
                    Val::Mem(_) => None,
                }
            }
            Op::MethodCall { base, name, args } if args.is_empty() && matches!(name.as_str(), "ref" | "mut_ref") => {
                self.owner_place(*base)?.map(|p| Place { root: Root::Alien, ..p })
            }
            _ => self.temps.get(&reg).map(|t| Place { at: t.at.clone(), root: Root::Own }),
        })
    }

    /// Place of the value behind the references a register may hold.
    pub fn owner_place(&mut self, reg: Reg) -> Result<Option<Place>, Error> {
        self.owner_place_mode(reg, false)
    }

    /// The load behind a hidden second name that is stored once: a part is
    /// moved out of the owner, not out of the second name.
    fn renamed(&self, binding: BindingId) -> Option<Reg> {
        if !self.graph.is_minted(binding) || self.owned.bindings.contains(&binding) {
            return None;
        }
        let mut stores = self.graph.blocks.iter().flat_map(|b| &b.instrs).filter_map(|i| match i {
            Instr::Store { binding: to, value, .. } if *to == binding => Some(*value),
            _ => None,
        });
        let value = stores.next().filter(|_| stores.next().is_none())?;
        matches!(self.op_of(value), Some(Op::Load { .. })).then_some(value)
    }

    fn owner_place_mode(&mut self, reg: Reg, moving: bool) -> Result<Option<Place>, Error> {
        let (ty, val) = self.raw(reg)?;
        if !matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) || matches!(self.op_of(reg), Some(Op::Load { .. })) {
            return self.place_mode(reg, moving);
        }
        let Val::One(at) = val else { return Ok(None) };
        Ok(Some(Place { at, root: Root::Alien }))
    }

    /// Field access applies to the pointee of a raw pointer.
    pub fn through_pointer(&mut self, mut ty: Ty, mut from: Place) -> (Ty, Place) {
        while let Ty::Ptr(inner) | Ty::MutPtr(inner) = ty {
            from = Place { at: self.f.load(LlvmTy::Ptr, &from.at), root: Root::Alien };
            ty = *inner;
        }
        (ty, from)
    }

    pub fn field_info(&mut self, ty: &Ty, name: &str) -> Result<Field, Error> {
        match name.split_once('.') {
            Some((variant, name)) => self.cx.types.cases(ty)?.into_iter().find(|c| c.name == variant)
                .and_then(|c| c.fields.into_iter().find(|f| f.name == name))
                .ok_or_else(|| Error::new(format!("no payload {variant}.{name} in {}", ty.name()))),
            None => self.cx.types.field(ty, name),
        }
    }

    /// Place of a field.
    pub fn field_place(&mut self, ty: &Ty, mut from: Place, name: &str) -> Result<(Ty, Place), Error> {
        let field = self.field_info(ty, name)?;
        if self.cx.types.handle(ty) {
            from = Place { at: self.f.load(LlvmTy::Ptr, &from.at), root: from.root.behind() };
        }
        let at = self.f.at(&from.at, field.offset);
        Ok((field.ty, Place { at, root: from.root }))
    }

    // ---- ownership ----

    /// The value converted to `want` and handed to a new owner.
    pub fn consume(&mut self, reg: Reg, want: &Ty) -> Result<Val, Error> {
        if matches!(want, Ty::Ref(_) | Ty::MutRef(_)) {
            return self.value(reg, want);
        }
        let (raw, _) = self.raw(reg)?;
        let (ty, val) = self.plain(reg)?;
        if !self.cx.types.owns(&ty)? {
            return self.coerce(&ty, val, want);
        }
        let val = if raw == ty { self.take(reg)? } else { self.duplicate(&ty, &val)? };
        self.coerce(&ty, val, want)
    }

    pub fn duplicate(&mut self, ty: &Ty, val: &Val) -> Result<Val, Error> {
        let from = self.mem(val, ty)?;
        let size = self.cx.types.size(ty)?;
        let to = self.f.slot(size);
        self.cx.copy_at(&mut self.f, ty, &to, &from)?;
        self.read(ty, &to)
    }

    /// Moves the value out of whatever holds it. A value owned by somebody else
    /// is duplicated instead.
    fn take(&mut self, reg: Reg) -> Result<Val, Error> {
        let (ty, val) = self.raw(reg)?;
        if self.temps.contains_key(&reg) {
            let live = self.temps[&reg].live.clone();
            self.f.store(&no(), &live);
            return self.snapshot(&val, &ty);
        }
        match self.op_of(reg) {
            Some(Op::WrapMaybe { value }) => {
                let Ty::Optional(inner, _) = &ty else {
                    return Err(Error::new(format!("{} is not optional", ty.name())));
                };
                let held = self.consume(*value, inner)?;
                return self.wrap(&held, &ty, inner);
            }
            Some(Op::Widen { value }) => {
                let (from_ty, _) = self.raw(*value)?;
                if matches!(from_ty, Ty::Ref(_) | Ty::MutRef(_)) {
                    return Ok(val);
                }
                let moved = self.consume(*value, &from_ty)?;
                return self.widened(&from_ty, moved, &ty);
            }
            Some(Op::Fault { value, cause, site }) => {
                let (atom_ty, _) = self.plain(*value)?;
                let payload = self.consume(*value, &atom_ty)?;
                let cause = match cause {
                    Some(reg) => self.scalar(*reg, &Ty::Cause)?,
                    None => {
                        let code = self.cx.fault_code(&atom_ty)?;
                        Value::int(64, fortis_trap::packed_cause(code, *site, 0) as i64)
                    }
                };
                return self.make_fault(&ty, &payload, &atom_ty, &cause);
            }
            Some(Op::FaultPart { value: base, fault }) => {
                let (base_ty, base_val) = self.plain(*base)?;
                let Ty::Optional(_, faults) = &base_ty else {
                    return Err(Error::new(format!("{} is not optional", base_ty.name())));
                };
                let atom = faults.types().find(|t| t.key() == *fault)
                    .cloned()
                    .ok_or_else(|| Error::new(format!("no fault {fault} in {}", base_ty.name())))?;
                let code = self.cx.fault_code(&atom)?;
                let at = self.mem(&base_val, &base_ty)?;
                let present = self.f.load(I1, &at);
                let got = cause_code(&mut self.f, &at);
                let matches = self.f.icmp(IntPred::Eq, &got, &i64v(i64::from(code)));
                let absent = self.f.not(&present);
                let under = self.f.bin(Binary::And, &absent, &matches);
                let size = self.cx.types.size(&ty)?;
                let out = self.f.slot(size);
                self.f.zero(&out, size);
                let (some, done) = (self.f.w.fresh_label(), self.f.w.fresh_label());
                self.f.w.branch(&under, some, done);
                self.f.w.block(some);
                let moved = self.take_part(reg, &ty, &val)?;
                self.write(&moved, &ty, &out)?;
                self.f.w.br(done);
                self.f.w.block(done);
                return self.read(&ty, &out);
            }
            Some(Op::EmptyMaybe { .. } | Op::Const(_)) => return Ok(val),
            Some(Op::MethodCall { name, .. }) if name == "leave~" => return Ok(val),
            Some(Op::MethodCall { base, name, args }) if matches!(name.as_str(), "or" | "or_stop") => {
                let whole = plain(&self.raw(*base)?.0).clone();
                let size = self.cx.types.size(&ty)?;
                let out = self.f.slot(size);
                let (_, held) = self.plain(*base)?;
                let held = self.mem(&held, &whole)?;
                let present = self.f.load(I1, &held);
                let (yes, not, done) = (self.f.w.fresh_label(), self.f.w.fresh_label(), self.f.w.fresh_label());
                self.f.w.branch(&present, yes, not);
                self.f.w.block(yes);
                let taken = self.consume(*base, &whole)?;
                let taken = self.mem(&taken, &whole)?;
                let inner = self.f.at(&taken, 1);
                self.f.copy(&out, &inner, size);
                self.f.w.br(done);
                self.f.w.block(not);
                if name == "or" {
                    let left = self.consume(*base, &whole)?;
                    let left = self.mem(&left, &whole)?;
                    self.cx.drop_at(&mut self.f, &whole, &left)?;
                    let spare = self.consume(args[0], &ty)?;
                    self.write(&spare, &ty, &out)?;
                }
                self.f.w.br(done);
                self.f.w.block(done);
                return self.read(&ty, &out);
            }
            Some(Op::Inside(base)) => {
                // Lowering unwraps before it asks about presence, and the bytes
                // of an absence hold a cause rather than a value.
                let present = self.present(*base)?;
                let size = self.cx.types.size(&ty)?;
                let out = self.f.slot(size);
                self.f.zero(&out, size);
                let (some, done) = (self.f.w.fresh_label(), self.f.w.fresh_label());
                self.f.w.branch(&present, some, done);
                self.f.w.block(some);
                let moved = self.take_part(reg, &ty, &val)?;
                self.write(&moved, &ty, &out)?;
                self.f.w.br(done);
                self.f.w.block(done);
                return self.read(&ty, &out);
            }
            Some(op @ (Op::Field { base, .. } | Op::Index { base, .. })) if self.passes_on(*base)? => {
                let (whole, _) = self.plain(*base)?;
                let taken = self.consume(*base, &whole)?;
                let at = self.mem(&taken, &whole)?;
                let from = Place { at: at.clone(), root: Root::Own };
                let place = match op {
                    Op::Field { name, .. } => self.field_place(&whole, from, name)?.1,
                    Op::Index { at, .. } => self.item_place(&whole, from, *at, None)?.1,
                    _ => unreachable!(),
                };
                let part = self.read(&ty, &place.at)?;
                let part = self.snapshot(&part, &ty)?;
                let size = self.cx.types.size(&ty)?;
                self.f.zero(&place.at, size);
                self.cx.drop_at(&mut self.f, &whole, &at)?;
                return Ok(part);
            }
            Some(Op::Load { .. } | Op::Field { .. } | Op::Index { .. } | Op::Next { .. }) => {
                return self.take_part(reg, &ty, &val);
            }
            _ => {}
        }
        self.duplicate(&ty, &val)
    }

    /// Whether `reg` is, or lies in, an answer of `.or` that is given away: it
    /// has no place of its own, so a part of it is moved by taking the answer.
    fn passes_on(&mut self, reg: Reg) -> Result<bool, Error> {
        if self.graph.condition_calls.contains_key(&(self.here.0.0, self.here.1))
            || matches!(self.raw(reg)?.0, Ty::Ref(_) | Ty::MutRef(_))
        {
            return Ok(false);
        }
        match self.op_of(reg) {
            Some(Op::Field { base, .. } | Op::Index { base, .. }) => self.passes_on(*base),
            Some(Op::MethodCall { base, name, .. }) if matches!(name.as_str(), "or" | "or_stop") => {
                Ok(self.temps.contains_key(base) || self.passes_on(*base)?
                    || self.place_mode(*base, true)?.is_some_and(|p| matches!(p.root, Root::Own | Root::Look(true))))
            }
            _ => Ok(false),
        }
    }

    /// Moves a part out of a place this function owns, or copies a borrowed one.
    /// A `requires` condition only looks: its arguments go to the call afterwards.
    fn take_part(&mut self, reg: Reg, ty: &Ty, val: &Val) -> Result<Val, Error> {
        let (block, at) = self.here;
        if !self.graph.condition_calls.contains_key(&(block.0, at))
            && let Some(place) = self.place_mode(reg, true)?
            && matches!(place.root, Root::Own | Root::Look(true))
        {
            let val = self.read(ty, &place.at)?;
            let val = self.snapshot(&val, ty)?;
            let size = self.cx.types.size(ty)?;
            self.f.zero(&place.at, size);
            return Ok(val);
        }
        self.duplicate(ty, val)
    }

    /// The result of `Op::Widen`. With equal fault sets only the contract of a
    /// function inside changes, and the value stays where it is.
    pub fn widened(&mut self, from: &Ty, val: Val, want: &Ty) -> Result<Val, Error> {
        if let (Ty::Optional(_, had), Ty::Optional(_, wanted)) = (from, want)
            && had == wanted
        {
            return Ok(val);
        }
        self.widen(from, &val, want)
    }

    /// A widened optional occupying room for `want`, copied from `val`.
    pub fn widen(&mut self, from: &Ty, val: &Val, want: &Ty) -> Result<Val, Error> {
        let from_size = self.cx.types.size(from)?;
        let want_size = self.cx.types.size(want)?;
        let out = self.f.slot(want_size);
        self.f.zero(&out, want_size);
        let at = self.mem(val, from)?;
        self.f.copy(&out, &at, from_size);
        Ok(Val::Mem(out))
    }

    /// A named fault of an optional occupying room for `ty`.
    pub fn make_fault(&mut self, ty: &Ty, payload: &Val, atom: &Ty, cause: &Value) -> Result<Val, Error> {
        let size = self.cx.types.size(ty)?;
        let out = self.f.slot(size);
        self.f.zero(&out, size);
        let cause_at = self.f.at(&out, 1);
        self.f.store(cause, &cause_at);
        let payload_at = self.f.at(&out, 9);
        self.write(payload, atom, &payload_at)?;
        Ok(Val::Mem(out))
    }

    /// Only the emptiness of `val`, typed as `want`; a present value reads as
    /// nothing because the step overwrites it first.
    pub fn absence(&mut self, from: &Ty, val: &Val, want: &Ty) -> Result<Value, Error> {
        let size = self.cx.types.size(want)?;
        let out = self.f.slot(size);
        self.f.zero(&out, size);
        let mut held = self.mem(val, from)?;
        let mut at = out.clone();
        let (mut a, mut b) = (from, want);
        let done = self.f.w.fresh_label();
        // A present outer layer leaves the source live, so only its own absence moves out.
        let mut outer = true;
        while let (Ty::Optional(x, fx), Ty::Optional(y, fy)) = (a, b) {
            let present = self.f.load(I1, &held);
            let (more, stop) = (self.f.w.fresh_label(), self.f.w.fresh_label());
            self.f.w.branch(&present, more, stop);
            self.f.w.block(stop);
            if outer {
                if !fx.is_unnamed_only() || !fy.is_unnamed_only() {
                    let from_size = self.cx.types.size(a)?;
                    let want_size = self.cx.types.size(b)?;
                    let bytes = from_size.min(want_size).saturating_sub(1);
                    if bytes > 0 {
                        let src = self.f.at(&held, 1);
                        let dst = self.f.at(&at, 1);
                        self.f.copy(&dst, &src, bytes);
                    }
                    let zero = self.cx.types.size(a)?;
                    self.f.zero(&held, zero);
                } else {
                    let (cause_at, to) = (self.f.at(&held, 1), self.f.at(&at, 1));
                    let cause = self.f.load(I64, &cause_at);
                    self.f.store(&cause, &to);
                }
            }
            self.f.w.br(done);
            self.f.w.block(more);
            if matches!((&**x, &**y), (Ty::Optional(..), Ty::Optional(..))) {
                self.f.store(&yes(), &at);
            }
            held = cause_at_of(&mut self.f, &held);
            at = cause_at_of(&mut self.f, &at);
            (a, b) = (x, y);
            outer = false;
        }
        self.f.w.br(done);
        self.f.w.block(done);
        Ok(out)
    }

    // ---- traps and calls ----

    /// Stops with `reason` when `bad` holds.
    pub fn guard(&mut self, bad: &Value, span: Span, reason: Reason) -> Result<(), Error> {
        self.guard_with(bad, span, reason, &i64v(0), &i64v(0))
    }

    pub fn guard_with(&mut self, bad: &Value, span: Span, reason: Reason, a: &Value, b: &Value) -> Result<(), Error> {
        let site = self.cx.site(span, reason)?;
        let dbg = self.cx.dbg_location(span, &self.name);
        self.f.trap_when_at(bad, &Value::int(32, site), a, b, dbg);
        Ok(())
    }

    /// Stops with `IndexOutOfBounds` if `bad`; the message shows the index as it was
    /// before it was narrowed to an address.
    pub fn guard_index(&mut self, bad: &Value, span: Span, index: Reg, count: &Value) -> Result<(), Error> {
        let (ty, val) = self.plain(index)?;
        let (Ty::Int(w), Val::One(index)) = (&ty, val) else {
            return Err(Error::new(format!("{} is not an index", ty.name())));
        };
        let widen = if w.signed { Cast::Sext } else { Cast::Zext };
        let site = Value::int(32, self.cx.site(span, Reason::IndexOutOfBounds)?);
        let dbg = self.cx.dbg_location(span, &self.name);
        let pair = self.f.index_pair();
        self.f.when(bad, |f| {
            let wide = if w.bits == 128 { index } else { f.cast(widen, &index, LlvmTy::Int(128)) };
            f.store(&wide, &pair);
            let count = f.cast(Cast::Sext, count, LlvmTy::Int(128));
            let at = f.at(&pair, 16);
            f.store(&count, &at);
            let detail = f.cast(Cast::Ptrtoint, &pair, I64);
            let table = Value::new(LlvmTy::Ptr, "@fortis_site_table");
            f.call_at(LlvmTy::Void, "@fortis_trap", &[site, table, detail, i64v(0)], dbg);
        });
        Ok(())
    }

    /// Calls a body by name. `args` match its parameters and are handed over.
    pub fn call_body(&mut self, name: &str, args: &[Val], span: Option<Span>) -> Result<(Ty, Val), Error> {
        let routine = self.cx.routine(name)?;
        if routine.graph.params.len() != args.len() || !routine.captures.is_empty() {
            return Err(Error::new(format!("call of {name} does not match its signature")));
        }
        let result = self.cx.result(name)?;
        let mut list = Vec::new();
        for (arg, (_, _, ty)) in args.iter().zip(&routine.graph.params) {
            match arg {
                Val::One(v) if v.ty == LlvmTy::Void => {}
                Val::One(v) => list.push(v.clone()),
                Val::Mem(_) => list.push(self.mem(arg, ty)?),
            }
        }
        let symbol = self.cx.routine_entry(name);
        let val = self.call_symbol(&symbol, list, &result, span)?;
        Ok((result, val))
    }

    /// Frame slot for an output line, shared by all writes of this body.
    pub(super) fn line_slot(&mut self) -> Value {
        if let Some(line) = &self.line {
            return line.clone();
        }
        let line = self.f.slot(fortis_trap::line::LINE_BYTES as u32);
        self.line = Some(line.clone());
        line
    }

    /// Emits a call whose arguments are already in machine form.
    pub fn call_symbol(&mut self, symbol: &str, mut args: Vec<Value>, result: &Ty, span: Option<Span>) -> Result<Val, Error> {
        let scalar = self.cx.types.scalar(result)?;
        let mut out = None;
        if scalar.is_none() {
            let size = self.cx.types.size(result)?;
            let at = self.f.slot(size);
            args.push(at.clone());
            out = Some(at);
        }
        let ty = scalar.unwrap_or(LlvmTy::Void);
        let got = match span {
            Some(span) => {
                let dbg = self.cx.dbg_location(span, &self.name);
                match self.cx.unit.sites.index_of(span, Reason::StackLimitExceeded) {
                    Some(site) => self.f.deeper(&Value::int(32, site), dbg, |f| f.call(ty, symbol, &args)),
                    None => self.f.call_at(ty, symbol, &args, dbg),
                }
            }
            None => self.f.call(ty, symbol, &args),
        };
        Ok(out.map_or(Val::One(got), Val::Mem))
    }

    /// Notes where an absence was received; the first place wins.
    pub fn mark_received(&mut self, ty: &Ty, val: &Val, span: Span) {
        let Some(site) = self.cx.unit.sites.index_of(span, Reason::StackLimitExceeded) else { return };
        let (Val::Mem(at), true) = (val, site < fortis_trap::MAX_SITES as u32) else { return };
        let mut at = at.clone();
        let mut ty = ty;
        let done = self.f.w.fresh_label();
        while let Ty::Optional(inner, _) = ty {
            let present = self.f.load(I1, &at);
            let payload = self.f.at(&at, 1);
            let (absent, next) = (self.f.w.fresh_label(), self.f.w.fresh_label());
            self.f.w.branch(&present, next, absent);
            self.f.w.block(absent);
            let cause = self.f.load(I64, &payload);
            let seen = self.f.bin(
                Binary::And,
                &cause,
                &i64v(fortis_trap::FIELD_MASK as i64),
            );
            let first = self.f.icmp(IntPred::Eq, &seen, &i64v(0));
            let marked = self.f.bin(Binary::Or, &cause, &i64v(i64::from(site + 1)));
            let kept = self.f.pick(&first, &marked, &cause);
            self.f.store(&kept, &payload);
            self.f.w.br(done);
            self.f.w.block(next);
            at = payload;
            ty = inner;
        }
        self.f.w.br(done);
        self.f.w.block(done);
    }

    /// Absent `~T` with the packed cause.
    pub fn empty(&mut self, ty: &Ty, cause: &Value) -> Result<Val, Error> {
        let size = self.cx.types.size(ty)?;
        let out = self.f.slot(size);
        self.f.zero(&out, size);
        let at = self.f.at(&out, 1);
        self.f.store(cause, &at);
        Ok(Val::Mem(out))
    }

    /// `~T` whose presence is known only at run time.
    pub fn maybe(&mut self, ty: &Ty, present: &Value, cause: &Value, fill: impl FnOnce(&mut Self, &Value) -> Result<(), Error>) -> Result<Val, Error> {
        let size = self.cx.types.size(ty)?;
        let out = self.f.slot(size);
        self.f.zero(&out, size);
        self.f.store(present, &out);
        let at = self.f.at(&out, 1);
        let (yes, not, done) = (self.f.w.fresh_label(), self.f.w.fresh_label(), self.f.w.fresh_label());
        self.f.w.branch(present, yes, not);
        self.f.w.block(yes);
        fill(self, &at)?;
        self.f.w.br(done);
        self.f.w.block(not);
        self.f.store(cause, &at);
        self.f.w.br(done);
        self.f.w.block(done);
        Ok(Val::Mem(out))
    }

    /// Packed cause of `reason` at `span`, unplaced when the checker recorded none.
    pub fn cause(&self, span: Span, reason: Reason) -> Value {
        let site = self.cx.unit.sites.index_of(span, reason).unwrap_or(UNPLACED);
        packed(reason, site)
    }

    /// Specialized callee or record name chosen for the current instruction.
    pub fn target(&self) -> Option<&'a str> {
        self.routine.targets.get(&(self.here.0.0, self.here.1)).map(String::as_str)
    }

    pub fn site_value(&self, span: Span, reason: Reason) -> Value {
        Value::int(32, self.cx.unit.sites.index_of(span, reason).unwrap_or(UNPLACED))
    }

    pub fn none(&self) -> (Ty, Val) {
        (Ty::Unit, Val::One(unit()))
    }

    pub fn null(&self) -> Value {
        null()
    }
}

fn cause_at_of(f: &mut Fun, at: &Value) -> Value {
    f.at(at, 1)
}

fn absence_rejects_named(from: &Ty, to: &Ty) -> bool {
    let named = |t: &Ty| matches!(t, Ty::Optional(_, f) if !f.is_unnamed_only());
    from != to && (named(from) || named(to))
}

pub(super) fn packed(reason: Reason, site: u32) -> Value {
    Value::int(64, fortis_trap::packed_cause(reason.code(), site, 0) as i64)
}

impl Root {
    pub fn behind(self) -> Self {
        if matches!(self, Root::Look(_)) { Root::Look(true) } else { self }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fortis_graph::{FaultAtom, Faults, IntWidth};

    #[test]
    fn absence_rejects_named_fault_sets() {
        let int = Ty::Int(IntWidth::signed(64));
        let named = Ty::Optional(
            Box::new(int.clone()),
            Faults::from_atoms([FaultAtom::Type(Ty::Data(
                "Short".into(),
                Vec::new(),
            ))]),
        );
        let unnamed = Ty::optional(int);
        assert!(absence_rejects_named(&named, &unnamed));
        assert!(absence_rejects_named(&unnamed, &named));
        assert!(!absence_rejects_named(&named, &named));
        assert!(!absence_rejects_named(&unnamed, &unnamed));
    }
}
