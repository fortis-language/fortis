//! Operation dispatch, calls, methods, closures, and printing.

use fortis_diagnostics::Span;
use fortis_graph::{Op, Piece, Reg, Ty};
use fortis_trap::Reason;
use fortis_tree::Numeric;

use super::{Cx, Part};
use super::body::Body;
use super::fun::{Fun, I1, I64, i64v, no};
use super::glue::cause_code;
use super::types::{Val, fault_atom, plain, pointed};
use crate::Error;
use crate::writer::{Binary, Cast, IntPred, LlvmTy, Value};

fn is_ref(ty: &Ty) -> bool {
    matches!(ty, Ty::Ref(_) | Ty::MutRef(_))
}

impl<'a> Body<'a, '_> {
    pub fn op(&mut self, dest: Reg, op: &'a Op, span: Span) -> Result<(Ty, Val), Error> {
        let want = self.reg_ty(dest);
        let typed = || want.map(plain).ok_or_else(|| Error::new(format!("r{} has no type", dest.0)));
        let safe = self.routine.facts.proven_safe(self.here.0, self.here.1);
        let flag = |v| Ok((Ty::Bool, Val::One(v)));
        match op {
            Op::Const(text) => self.literal(text, want, span),
            Op::Load { binding, .. } => {
                let (ty, at) = self.binding(*binding)?;
                let val = self.read(&ty, &at)?;
                self.held(ty, val)
            }
            Op::BeforeRun { name } => {
                let ty = typed()?.clone();
                let literal = self.cx.unit.constants.get(name)
                    .ok_or_else(|| Error::new(format!("no value for constant {name}")))?;
                let val = self.constant(literal, &ty)?;
                Ok((ty, val))
            }
            Op::EmptyMaybe { site } => {
                let ty = typed()?.clone();
                let val = self.empty_maybe(&ty, *site, span)?;
                Ok((ty, val))
            }
            Op::WrapMaybe { value } => {
                let (ty, val) = self.plain(*value)?;
                let whole = want.cloned().unwrap_or_else(|| Ty::optional(ty.clone()));
                let Ty::Optional(inner, _) = &whole else {
                    return Err(Error::new(format!("{} is not optional", whole.name())));
                };
                let val = if is_ref(inner) { self.value(*value, inner)? } else { self.coerce(&ty, val, inner)? };
                let val = self.wrap(&val, &whole, inner)?;
                Ok((whole, val))
            }
            Op::Present(reg) => flag(self.present(*reg)?),
            Op::Assert(reg) => {
                let held = self.scalar(*reg, &Ty::Bool)?;
                let bad = self.f.not(&held);
                self.guard(&bad, span, Reason::AssertionFailed)?;
                Ok(self.none())
            }
            Op::Require(reg) => {
                if !safe {
                    let held = self.scalar(*reg, &Ty::Bool)?;
                    let bad = self.f.not(&held);
                    self.guard(&bad, span, Reason::ContractUnmet)?;
                }
                Ok(self.none())
            }
            Op::Inside(base) => match self.looked(dest, want)? {
                Some(found) => Ok(found),
                None => {
                    let (ty, val) = self.inside(*base)?;
                    self.held(ty, val)
                }
            },
            Op::Fault { value, cause, site } => {
                let whole = typed()?.clone();
                let Ty::Optional(_, faults) = &whole else {
                    return Err(Error::new(format!("{} is not optional", whole.name())));
                };
                let (atom_ty, _) = self.plain(*value)?;
                if !faults.types().any(|atom| atom == &atom_ty) {
                    return Err(Error::new(format!(
                        "{} has no fault {}",
                        whole.name(),
                        atom_ty.name()
                    )));
                }
                let payload = self.value(*value, &atom_ty)?;
                let cause = match cause {
                    Some(reg) => self.scalar(*reg, &Ty::Cause)?,
                    None => {
                        let code = self.cx.fault_code(&atom_ty)?;
                        Value::int(64, fortis_trap::packed_cause(code, *site, 0) as i64)
                    }
                };
                let out = self.make_fault(&whole, &payload, &atom_ty, &cause)?;
                Ok((whole, out))
            }
            Op::IsFault { value, fault } => {
                let (ty, val) = self.plain(*value)?;
                let Ty::Optional(..) = &ty else {
                    return Err(Error::new(format!("{} is not optional", ty.name())));
                };
                let at = self.mem(&val, &ty)?;
                let present = self.f.load(I1, &at);
                let absent = self.f.not(&present);
                let found = match fault {
                    None => {
                        let code = cause_code(&mut self.f, &at);
                        let unnamed = self.f.icmp(
                            IntPred::Ult,
                            &code,
                            &i64v(i64::from(fortis_trap::NAMED_FAULT)),
                        );
                        self.f.bin(Binary::And, &absent, &unnamed)
                    }
                    Some(key) => {
                        let atom = fault_atom(&ty, key).ok_or_else(|| {
                            Error::new(format!("no fault {key} in {}", ty.name()))
                        })?;
                        let want = self.cx.fault_code(&atom)?;
                        let code = cause_code(&mut self.f, &at);
                        let same = self.f.icmp(
                            IntPred::Eq,
                            &code,
                            &i64v(i64::from(want)),
                        );
                        self.f.bin(Binary::And, &absent, &same)
                    }
                };
                flag(found)
            }
            Op::FaultPart { value, fault } => match self.looked(dest, want)? {
                Some(found) => Ok(found),
                None => {
                    let atom = typed()?.clone();
                    let (ty, val) = self.plain(*value)?;
                    let Ty::Optional(..) = &ty else {
                        return Err(Error::new(format!("{} is not optional", ty.name())));
                    };
                    let _ = fault_atom(&ty, fault).ok_or_else(|| {
                        Error::new(format!("no fault {fault} in {}", ty.name()))
                    })?;
                    let at = self.mem(&val, &ty)?;
                    let at = self.f.at(&at, 9);
                    let val = self.read(&atom, &at)?;
                    self.held(atom, val)
                }
            },
            Op::Widen { value } => {
                let whole = typed()?.clone();
                let (from_ty, val) = self.plain(*value)?;
                let out = self.widened(&from_ty, val, &whole)?;
                Ok((whole, out))
            }
            Op::Field { base, name } => match self.looked(dest, want)? {
                Some(found) => Ok(found),
                None => {
                    let (ty, val) = self.field(*base, name)?;
                    self.held(ty, val)
                }
            },
            Op::Next { source, at, value } => match self.looked(dest, want)? {
                Some(found) => Ok(found),
                None => {
                    let (ty, val) = self.next(*source, *at, *value)?;
                    self.held(ty, val)
                }
            },
            Op::SortNext { list, at, before } => self.sort_next(*list, *at, *before),
            Op::Index { base, at } => {
                let (ty, val) = self.plain(*base)?;
                let Val::One(head) = val else { return Err(Error::new(format!("{} has no elements", ty.name()))) };
                let (ty, at) = self.element(&ty, &head, *at, (!safe).then_some(span))?;
                if want.is_some_and(is_ref) && !is_ref(&ty) {
                    return Ok((Ty::Ref(Box::new(ty)), Val::One(at)));
                }
                let val = self.read(&ty, &at)?;
                self.held(ty, val)
            }
            Op::Unary { op, value } => self.unary(*op, *value, span),
            Op::Binary { op, left, right } => self.binary(*op, *left, *right, span, safe),
            Op::Join(pieces)
                if want.map(plain) == Some(&Ty::Text) =>
            {
                self.check_pieces(pieces, span)?;
                let mut desc = Vec::new();
                let mut addrs = Vec::new();
                for piece in pieces {
                    match piece {
                        Piece::Text(t) => {
                            desc.push(super::TextPiece::Text(t.clone()));
                        }
                        Piece::Value(reg) => {
                            let why = self.defs.get(reg).is_some_and(
                                |(_, sp)| {
                                    self.cx.unit.why_spans.contains(sp)
                                },
                            );
                            let (ty, val) = self.plain(*reg)?;
                            let addr = self.mem(&val, &ty)?;
                            desc.push(super::TextPiece::Value {
                                ty: ty.clone(),
                                why,
                            });
                            addrs.push(addr);
                        }
                    }
                }
                let table = self.cx.text_literal(desc, span)?;
                let record =
                    self.f.slot(8 * (addrs.len() as u32 + 1));
                self.f.store(
                    &Value::new(LlvmTy::Ptr, table),
                    &record,
                );
                for (i, addr) in addrs.iter().enumerate() {
                    let at =
                        self.f.at(&record, 8 * (i as u64 + 1));
                    self.f.store(addr, &at);
                }
                Ok((Ty::Text, Val::One(record)))
            }
            Op::Join(pieces) => {
                self.check_pieces(pieces, span)?;
                let sink = self.f.slot(16);
                self.f.zero(&sink, 16);
                for piece in pieces {
                    self.piece(piece, &sink)?;
                }
                Ok((Ty::Str, Val::One(self.f.call(LlvmTy::Ptr, "@ft.sink_text", &[sink]))))
            }
            Op::List(items) => {
                let ty = typed()?.clone();
                let val = self.list(items, &ty)?;
                Ok((ty, val))
            }
            Op::Range { start, end } => self.range(*start, *end),
            Op::More { source, at } => flag(self.more(*source, *at, span)?),
            Op::Within { at, list } => flag(self.within(*at, *list)?),
            Op::Record { name, fields } => {
                let ty = typed()?.clone();
                let val = self.record(name, fields, &ty, span)?;
                Ok((ty, val))
            }
            Op::Variant { name, fields } => {
                let ty = typed()?.clone();
                let val = self.variant(name, fields, &ty, span)?;
                Ok((ty, val))
            }
            Op::Is { value, variant } => flag(self.is_variant(*value, variant)?),
            Op::Replace { base, path, value, inserts } => {
                let (ty, _) = self.raw(*base)?;
                let place = self.owner_place(*base)?.ok_or_else(|| Error::new("assignment to a value without a place"))?;
                self.assign(plain(&ty).clone(), place, path, *value, span, *inserts)?;
                Ok(self.none())
            }
            Op::WriteThrough { ptr, path, value, inserts } => {
                let (ty, val) = self.plain(*ptr)?;
                let (Ty::Ptr(inner) | Ty::MutPtr(inner), Val::One(at)) = (&ty, val) else {
                    return Err(Error::new(format!("{} is not a pointer", ty.name())));
                };
                let place = super::body::Place { at, root: super::body::Root::Alien };
                self.assign((**inner).clone(), place, path, *value, span, *inserts)?;
                Ok(self.none())
            }
            Op::Arena { cap, site } => self.arena(*cap, *site, span),
            Op::Call { callee, args } => self.call(callee, args, span, want),
            Op::FnValue { name, captured } => {
                let ty = typed()?.clone();
                let val = self.closure(name, captured)?;
                Ok((ty, val))
            }
            Op::CallValue { callee, args } => self.call_value(*callee, args, span),
            Op::MethodCall { base, name, args } => self.method(*base, name, args, span, want),
            Op::Create { name, args } => self.create(name, args, span),
            Op::Message { letter, base, name, args } => self.message(*letter, *base, name, args, span),
            Op::Drain { cell, explicit } => self.drain(*cell, *explicit, span),
        }
    }

    /// Packed bytes read from a place are copied, so a later write to the place
    /// does not reach the register.
    fn held(&mut self, ty: Ty, val: Val) -> Result<(Ty, Val), Error> {
        let val = self.snapshot(&val, &ty)?;
        Ok((ty, val))
    }

    /// Address of a part when the register is typed as a reference to it.
    fn looked(&mut self, dest: Reg, want: Option<&Ty>) -> Result<Option<(Ty, Val)>, Error> {
        let Some(want) = want.filter(|t| is_ref(t)) else { return Ok(None) };
        let Some(
            Op::Field { base, .. }
            | Op::Inside(base)
            | Op::FaultPart { value: base, .. }
            | Op::Next { source: base, .. },
        ) = self.op_of(dest) else {
            return Ok(None);
        };
        let owner = plain(&self.raw(*base)?.0).clone();
        let part = match (self.op_of(dest), &owner) {
            (Some(Op::Inside(_)), Ty::Optional(inner, _)) => (**inner).clone(),
            (Some(Op::FaultPart { fault, .. }), Ty::Optional(_, faults)) => {
                let Some(atom) = faults.types().find(|t| t.key() == *fault).cloned() else {
                    return Ok(None);
                };
                atom
            }
            (Some(Op::Next { value: false, .. }), Ty::Map(key, _, _))
            | (Some(Op::Next { .. }), Ty::List(key)) => (**key).clone(),
            (Some(Op::Next { value: true, .. }), Ty::Map(_, value, _)) => (**value).clone(),
            (Some(Op::Field { name, .. }), _) => {
                let mut ty = owner;
                while let Ty::Ptr(inner) | Ty::MutPtr(inner) = ty {
                    ty = *inner;
                }
                self.field_info(&ty, name)?.ty
            }
            _ => return Ok(None),
        };
        if is_ref(&part) {
            return Ok(None);
        }
        Ok(self.place(dest)?.map(|p| (want.clone(), Val::One(p.at))))
    }

    // ---- printing ----

    /// Checks the nesting of every value of a text before the first one is printed.
    fn check_pieces(&mut self, pieces: &[Piece], span: Span) -> Result<(), Error> {
        for piece in pieces {
            if let Piece::Value(reg) = piece {
                let (ty, _) = self.raw(*reg)?;
                if self.cx.deep(pointed(&ty))? {
                    let (ty, val) = self.plain(*reg)?;
                    self.check_nesting(&ty, &val, span)?;
                }
            }
        }
        Ok(())
    }

    fn check_nesting(&mut self, ty: &Ty, val: &Val, span: Span) -> Result<(), Error> {
        if self.cx.deep(pointed(ty))? {
            let at = self.mem(val, ty)?;
            let site = self.cx.nesting_site(span);
            self.cx.check_nesting(&mut self.f, ty, &at, &site)?;
        }
        Ok(())
    }

    fn piece(&mut self, piece: &Piece, sink: &Value) -> Result<(), Error> {
        let reg = match piece {
            Piece::Text(text) => {
                self.cx.put(&mut self.f, sink, text);
                return Ok(());
            }
            Piece::Value(reg) => *reg,
        };
        let (ty, val) = self.plain(reg)?;
        let why = self.defs.get(&reg).is_some_and(|(_, span)| self.cx.unit.why_spans.contains(span));
        if why && matches!(ty, Ty::Optional(..)) {
            let at = self.mem(&val, &ty)?;
            let present = self.f.load(I1, &at);
            let absent = self.f.not(&present);
            self.cx.causes = true;
            self.f.when(&absent, |f| {
                let at = f.at(&at, 1);
                let cause = f.load(I64, &at);
                f.call(LlvmTy::Void, "@ft.put_cause", &[sink.clone(), cause]);
            });
            return self.f.when(&present, |f| self.cx.show_at(f, &ty, sink, &at, &no()));
        }
        self.show(&ty, &val, sink)
    }

    fn show(&mut self, ty: &Ty, val: &Val, sink: &Value) -> Result<(), Error> {
        match val {
            Val::One(v) if v.ty == LlvmTy::Void => Ok(()),
            Val::One(v) if !self.cx.types.handle(ty) && !matches!(ty, Ty::Ptr(_) | Ty::MutPtr(_)) => {
                self.cx.show_scalar(&mut self.f, ty, sink, v, &no())
            }
            _ => {
                let at = self.mem(val, ty)?;
                self.cx.show_at(&mut self.f, ty, sink, &at, &no())
            }
        }
    }

    // ---- calls ----

    fn call(&mut self, callee: &str, args: &[Reg], span: Span, want: Option<&Ty>) -> Result<(Ty, Val), Error> {
        match callee {
            "Resource::bytes" => {
                return Ok((Ty::Resource, Val::One(self.index(args[0])?)))
            }
            "Map" => {
                let ty = want.map(plain).ok_or_else(|| Error::new("a map without a type"))?.clone();
                let head = self.f.call(LlvmTy::Ptr, "@ft.map_new", &[i64v(0)]);
                return Ok((ty, Val::One(head)));
            }
            "TreeMap" => {
                let ty = want.map(plain).ok_or_else(|| Error::new("a tree map without a type"))?.clone();
                let head = self.f.call(LlvmTy::Ptr, "@ft.tree_new", &[]);
                return Ok((ty, Val::One(head)));
            }
            "Map::with_seed" => {
                let ty = want.map(plain).ok_or_else(|| Error::new("a map without a type"))?.clone();
                let seed_ty = Ty::Int(fortis_graph::IntWidth::unsigned(64));
                let seed = self.scalar(args[0], &seed_ty)?;
                let head = self.f.call(LlvmTy::Ptr, "@ft.map_new", &[seed]);
                return Ok((ty, Val::One(head)));
            }
            _ if callee.starts_with('$') => return Err(Error::unsupported(format!("scenario step {callee}"))),
            _ if fortis_graph::primitive(callee).is_some() => return self.primitive(callee, args, span),
            _ => {}
        }
        let program = self.cx.unit.program;
        let is_type = program.types.iter().any(|t| t.name == callee);
        if is_type && !self.cx.unit.routines.contains_key(callee) {
            let ty = want.map(plain).ok_or_else(|| Error::new(format!("{callee} without a type")))?.clone();
            self.cx.types.size(&ty)?;
            let val = self.record(callee, &[], &ty, span)?;
            return Ok((ty, val));
        }
        let params = self.cx.routine(callee)?.graph.params.iter().map(|(_, _, ty)| ty).collect::<Vec<_>>();
        let vals = self.handed(args, &params)?;
        let (ty, val) = self.call_body(callee, &vals, Some(span))?;
        if !is_type {
            self.mark_received(&ty, &val, span);
        }
        Ok((ty, val))
    }

    /// Arguments in order, each moved to the callee.
    pub fn handed(&mut self, args: &[Reg], params: &[&Ty]) -> Result<Vec<Val>, Error> {
        args.iter().zip(params).map(|(reg, ty)| {
            let val = self.consume(*reg, ty)?;
            self.snapshot(&val, ty)
        }).collect()
    }

    fn call_value(&mut self, callee: Reg, args: &[Reg], span: Span) -> Result<(Ty, Val), Error> {
        let (ty, val) = self.plain(callee)?;
        let Ty::Fn(shape) = &ty else { return Err(Error::new(format!("{} is not a function", ty.name()))) };
        let at = self.mem(&val, &ty)?;
        let code = self.f.load(LlvmTy::Ptr, &at);
        let env_at = self.f.at(&at, 8);
        let env = self.f.load(LlvmTy::Ptr, &env_at);
        let params = shape.params.iter().collect::<Vec<_>>();
        let mut given = vec![env];
        for (val, ty) in self.handed(args, &params)?.iter().zip(&params) {
            match val {
                Val::One(v) if v.ty == LlvmTy::Void => {}
                Val::One(v) => given.push(v.clone()),
                Val::Mem(_) => given.push(self.mem(val, ty)?),
            }
        }
        let result = shape.result.as_deref().cloned().unwrap_or(Ty::Unit);
        let val = self.call_symbol(&code.name, given, &result, Some(span))?;
        self.mark_received(&result, &val, span);
        Ok((result, val))
    }

    /// `{ code, environment }`; the environment is null when nothing is captured.
    fn closure(&mut self, name: &str, captured: &[Reg]) -> Result<Val, Error> {
        self.cx.queue.push((Part::Body, name.to_string()));
        self.cx.queue.push((Part::Value, name.to_string()));
        let number = self.cx.numbers.get(name).copied()
            .ok_or_else(|| Error::new(format!("no MIR body for {name}")))?;
        let out = self.f.slot(16);
        self.f.zero(&out, 16);
        let code = if captured.is_empty() { format!("@ft.v{number}") } else { self.cx.symbol(name) };
        self.f.store(&Value::new(LlvmTy::Ptr, code), &out);
        if captured.is_empty() {
            return Ok(Val::Mem(out));
        }
        let (slots, size) = self.cx.captured(name)?;
        if slots.len() != captured.len() {
            return Err(Error::new(format!("{name} captures {} values, {} given", slots.len(), captured.len())));
        }
        let mut vals = Vec::new();
        for (reg, (_, ty, _)) in captured.iter().zip(&slots) {
            let val = self.consume(*reg, ty)?;
            vals.push(self.snapshot(&val, ty)?);
        }
        let env = self.f.call(LlvmTy::Ptr, "@fortis_alloc", &[i64v(i64::from(size))]);
        self.f.store(&Value::new(LlvmTy::Ptr, format!("@ft.r{number}")), &env);
        let at = self.f.at(&env, 8);
        self.f.store(&Value::new(LlvmTy::Ptr, format!("@ft.d{number}")), &at);
        for (val, (_, ty, offset)) in vals.iter().zip(&slots) {
            let at = self.f.at(&env, *offset);
            self.write(val, ty, &at)?;
        }
        let at = self.f.at(&out, 8);
        self.f.store(&env, &at);
        Ok(Val::Mem(out))
    }

    // ---- methods ----

    fn method(&mut self, base: Reg, name: &str, args: &[Reg], span: Span, want: Option<&Ty>) -> Result<(Ty, Val), Error> {
        if matches!(name, "ref" | "mut_ref") && args.is_empty() {
            let (raw, _) = self.raw(base)?;
            let inner = plain(&raw).clone();
            let at = match self.owner_place(base)? {
                Some(place) => place.at,
                None => {
                    let (_, val) = self.plain(base)?;
                    let val = self.snapshot(&val, &inner)?;
                    self.mem(&val, &inner)?
                }
            };
            let ty = if name == "ref" { Ty::Ref(Box::new(inner)) } else { Ty::MutRef(Box::new(inner)) };
            return Ok((ty, Val::One(at)));
        }
        let (ty, val) = self.plain(base)?;
        if name == "leave~" {
            let to = want.cloned().unwrap_or_else(|| ty.clone());
            if !matches!((&ty, &to), (Ty::Optional(..), Ty::Optional(..))) {
                let val = self.coerce(&ty, val, &to)?;
                return Ok((to, val));
            }
            let named = |t: &Ty| {
                matches!(t, Ty::Optional(_, f) if !f.is_unnamed_only())
            };
            let val = if named(&ty) || named(&to) {
                self.consume(base, &ty)?
            } else {
                val
            };
            let at = self.absence(&ty, &val, &to)?;
            return Ok((to, Val::Mem(at)));
        }
        if name == "copy~" {
            let val = self.duplicate(&ty, &val)?;
            return Ok((ty, val));
        }
        if name == "cause~" {
            let at = self.mem(&val, &ty)?;
            let cause_at = self.f.at(&at, 1);
            let cause = self.f.load(I64, &cause_at);
            return Ok((Ty::Cause, Val::One(cause)));
        }
        if matches!(ty, Ty::Int(_) | Ty::Float(_) | Ty::Decimal) {
            return match Numeric::from_method(name) {
                Some(to) => self.convert(&ty, &val, to, span),
                None => self.arith_method(ty, val, name, args, span),
            };
        }
        let owner = match &ty {
            Ty::Data(name, _) | Ty::Enum(name) => Some(name.clone()),
            _ => None,
        };
        let own = owner.map(|o| self.target().map_or_else(|| format!("{o}.{name}"), str::to_string))
            .filter(|n| self.cx.unit.routines.contains_key(n));
        if let Some(own) = own {
            return self.own_method(&own, base, args, span);
        }
        if name == "copy" {
            let val = self.duplicate(&ty, &val)?;
            return Ok((ty, val));
        }
        match (&ty, &val) {
            (Ty::Optional(inner, _), _) => self.or(&ty, inner, &val, name, args, span),
            (Ty::List(_), Val::One(head)) => self.list_method(&ty, head, name, args, span, want),
            (Ty::Map(..), Val::One(head)) => self.map_method(&ty, head, name, args, span, want),
            (Ty::Arena, Val::One(id)) => self.arena_method(id, name, args, span, want),
            (Ty::Span(_) | Ty::MutSpan(_), _) => self.span_method(&ty, &val, name, args, span),
            (Ty::Str, Val::One(text)) if name == "len" => {
                let len = self.f.call(I64, "@ft.text_chars", std::slice::from_ref(text));
                Ok((Ty::Int(fortis_graph::IntWidth::signed(64)), Val::One(len)))
            }
            _ => Err(Error::new(format!("no method {name} on {}", ty.name()))),
        }
    }

    /// The receiver travels last and stays with the caller.
    fn own_method(&mut self, name: &str, base: Reg, args: &[Reg], span: Span) -> Result<(Ty, Val), Error> {
        let mut params = self.cx.routine(name)?.graph.params.iter().map(|(_, _, ty)| ty).collect::<Vec<_>>();
        let state = if params.len() > args.len() { params.pop() } else { None };
        let mut vals = self.handed(args, &params)?;
        if let Some(state) = state {
            vals.push(self.value(base, state)?);
        }
        if self.deals(name) {
            return self.sited(span, |body| body.call_body(name, &vals, Some(span)));
        }
        self.call_body(name, &vals, Some(span))
    }

    /// Unwraps `~T`: a present value wins, `.or` offers a spare one, `.or_stop`
    /// stops with the message and the cause.
    fn or(&mut self, whole: &Ty, inner: &Ty, val: &Val, name: &str, args: &[Reg], span: Span) -> Result<(Ty, Val), Error> {
        let at = self.mem(val, whole)?;
        let present = self.f.load(I1, &at);
        let payload = self.f.at(&at, 1);
        let size = self.cx.types.size(inner)?;
        match name {
            "or" => {
                let out = self.f.slot(size);
                self.f.copy(&out, &payload, size);
                let spare = self.value(args[0], inner)?;
                let absent = self.f.not(&present);
                let spare = self.mem(&spare, inner)?;
                self.f.when(&absent, |f| f.copy(&out, &spare, size));
                Ok((inner.clone(), self.read(inner, &out)?))
            }
            "or_stop" => {
                self.stop_with(args[0], &present, &payload, span)?;
                let val = self.read(inner, &payload)?;
                self.held(inner.clone(), val)
            }
            _ => Err(Error::new(format!("no method {name} on {}", whole.name()))),
        }
    }

    fn stop_with(&mut self, message: Reg, present: &Value, cause: &Value, span: Span) -> Result<(), Error> {
        let said = match self.defs.get(&message) {
            // A literal message is shown the way it is written in the source.
            Some((Op::Const(text), at)) if text.len() >= 2 && text.starts_with('"') => {
                let file = self.cx.unit.files.iter().find(|f| f.id == at.file);
                let written = file.and_then(|f| f.src.get(at.start as usize..at.end as usize)).unwrap_or("");
                self.cx.text(written.trim_matches('"'))
            }
            _ => self.scalar(message, &Ty::Str)?,
        };
        let site = self.cx.site(span, Reason::ExpectationFailed)?;
        let dbg = self.cx.dbg_location(span, &self.name);
        let bad = self.f.not(present);
        self.f.when(&bad, |f| {
            let raw = f.call(LlvmTy::Ptr, "@ft.raw", std::slice::from_ref(&said));
            let len = f.load(I64, &raw);
            let bytes = f.at(&raw, 8);
            let bytes = f.cast(Cast::Ptrtoint, &bytes, I64);
            let cause = f.load(I64, cause);
            let table = Value::new(LlvmTy::Ptr, "@fortis_site_table");
            f.call_at(LlvmTy::Void, "@fortis_trap_because", &[Value::int(32, site), table, bytes, len, cause], dbg);
        });
        Ok(())
    }
}

impl Cx<'_> {
    /// Companions of a function used as a value: a plain function gets an entry
    /// that ignores the environment, a closure gets the release and duplication
    /// of what it captured.
    pub fn closure_helpers(&mut self, name: &str) -> Result<(), Error> {
        let number = self.numbers[name];
        let captures = self.routine(name)?.captures.len();
        let mut f = Fun::new(0);
        if captures == 0 {
            let (result, params) = self.signature(name)?;
            let args = params.iter().map(|(n, ty)| Value::new(ty.clone(), n)).collect::<Vec<_>>();
            let out = f.call(result.clone(), &self.symbol(name), &args);
            f.w.ret((result != LlvmTy::Void).then_some(&out));
            let list = params.iter().map(|(n, ty)| format!(", {ty} {n}")).collect::<String>();
            self.out.push_str(&f.finish(&format!("{result} @ft.v{number}(ptr %env{list})")));
            return Ok(());
        }
        let (slots, size) = self.captured(name)?;
        let env = Value::new(LlvmTy::Ptr, "%env");
        let kind = self.closure_kind(name)?;
        if !kind.is_some_and(|k| k > 0) {
            for (_, ty, offset) in &slots {
                let at = f.at(&env, *offset);
                self.drop_at(&mut f, ty, &at)?;
            }
        }
        // In a ring of types the release reports what is left to the loop.
        let left = kind.map(|k| Value::int(32, k));
        f.w.ret(left.as_ref());
        let result = left.map_or(LlvmTy::Void, |v| v.ty);
        self.out.push_str(&f.finish(&format!("{result} @ft.r{number}(ptr %env)")));
        let mut f = Fun::new(0);
        let new = f.call(LlvmTy::Ptr, "@fortis_alloc", &[i64v(i64::from(size))]);
        f.copy(&new, &env, 16);
        for (_, ty, offset) in &slots {
            let (to, from) = (f.at(&new, *offset), f.at(&env, *offset));
            self.copy_at(&mut f, ty, &to, &from)?;
        }
        f.w.ret(Some(&new));
        self.out.push_str(&f.finish(&format!("ptr @ft.d{number}(ptr %env)")));
        Ok(())
    }
}
