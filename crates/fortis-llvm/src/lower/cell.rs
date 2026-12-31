//! Cells: mailboxes, messages, deals, and closing.
//!
//! A cell value is its generational address. The runtime slot holds the mailbox
//! `{ state, head, tail, busy }`, and a waiting letter is
//! `{ next, code, address, arguments }`. The queue of an idle cell is empty: every
//! path that clears `busy` drains the queue first.
//!
//! A deal runs on the live state. When its handler may write and may leave empty,
//! a deep copy taken beforehand is swapped back on an absence.

use fortis_diagnostics::Span;
use fortis_graph::{Letter, Reg, Ty};
use fortis_trap::Reason;
use fortis_tree::Method;

use super::body::Body;
use super::fun::{Fun, I1, I64, i64v, null, yes};
use super::types::Val;
use super::{Cx, Part};
use crate::Error;
use crate::writer::{LlvmTy, Value};

/// Offsets inside a mailbox and a letter.
const BUSY: u64 = 24;
const CODE: u64 = 8;
const TARGET: u64 = 16;
const ARGS: u32 = 24;

const I8: LlvmTy = LlvmTy::Int(8);
const I32: LlvmTy = LlvmTy::Int(32);

fn global(name: &str) -> Value {
    Value::new(LlvmTy::Ptr, format!("@ft.{name}"))
}

/// Type of the state behind a cell address.
fn state_of(cell: &str) -> Ty {
    Ty::Data(cell.to_string(), Vec::new())
}

impl<'a> Cx<'a> {
    fn deal(&self, name: &str) -> Option<&'a Method> {
        let (owner, method) = name.rsplit_once('.')?;
        self.unit.program.types.iter().find(|t| t.name == owner)?
            .methods.iter().find(|m| m.name == method && m.atomic)
    }

    /// Symbol that callers use: the deal around an `atomic` handler, or the body.
    pub fn routine_entry(&mut self, name: &str) -> String {
        self.queue.push((Part::Body, name.to_string()));
        if self.deal(name).is_none() {
            return self.symbol(name);
        }
        self.queue.push((Part::Deal, name.to_string()));
        format!("@ft.a{}", self.numbers[name])
    }

    /// Argument types of a handler with their offsets inside a letter.
    fn letter(&mut self, name: &str) -> Result<(Vec<(Ty, u64)>, u32), Error> {
        let mut at = ARGS;
        let mut slots = Vec::new();
        let params = &self.routine(name)?.graph.params;
        for (_, _, ty) in &params[..params.len() - 1] {
            slots.push((ty.clone(), u64::from(at)));
            at += self.types.size(ty)?;
        }
        Ok((slots, at))
    }

    /// Code carried by a letter: runs the handler, or only releases the arguments
    /// when there is no mailbox to run in.
    pub fn letter_code(&mut self, name: &str) -> Result<(), Error> {
        if self.result(name)? != Ty::Unit {
            return Err(Error::new(format!("{name} answers a message that waits for nothing")));
        }
        let (slots, _) = self.letter(name)?;
        let (mailbox, letter) = (Value::new(LlvmTy::Ptr, "%box"), Value::new(LlvmTy::Ptr, "%letter"));
        let mut f = Fun::new(0);
        let nowhere = f.is_null(&mailbox);
        let (discard, run) = (f.w.fresh_label(), f.w.fresh_label());
        f.w.branch(&nowhere, discard, run);
        f.w.block(discard);
        for (ty, offset) in &slots {
            let at = f.at(&letter, *offset);
            self.drop_at(&mut f, ty, &at)?;
        }
        f.w.ret(None);
        f.w.block(run);
        let mut args = Vec::new();
        for (ty, offset) in &slots {
            let at = f.at(&letter, *offset);
            match self.types.scalar(ty)? {
                Some(LlvmTy::Void) => {}
                Some(scalar) => args.push(f.load(scalar, &at)),
                None => args.push(at),
            }
        }
        args.push(f.load(LlvmTy::Ptr, &mailbox));
        let entry = self.routine_entry(name);
        let site = f.load(I32, &global("cell_deep"));
        f.deeper(&site, None, |f| f.call(LlvmTy::Void, &entry, &args));
        f.w.ret(None);
        self.out.push_str(&f.finish(&format!("void @ft.l{}(ptr %box, ptr %letter)", self.numbers[name])));
        Ok(())
    }

    /// Wraps an `atomic` handler: letters wait for the outcome, and an absent
    /// answer puts the state back and discards them.
    pub fn deal_code(&mut self, name: &str) -> Result<(), Error> {
        let (result, params) = self.signature(name)?;
        let answer = self.result(name)?;
        let writes = self.deal(name).is_some_and(|m| m.writes);
        let graph = self.routine(name)?.graph;
        let (_, _, state_ty) = graph.params.last().ok_or_else(|| Error::new(format!("{name} has no state")))?;
        let state = Value::new(LlvmTy::Ptr, format!("%arg{}", graph.params.len() - 1));
        let mut f = Fun::new(0);

        // `{ outer deal, head, tail }`, with the queue laid out as in a mailbox.
        let turn = f.slot(24);
        f.zero(&turn, 24);
        let outer = f.load(LlvmTy::Ptr, &global("deal"));
        f.store(&outer, &turn);
        f.store(&turn, &global("deal"));

        let may_fail = matches!(answer, Ty::Optional(..));
        let saved = if may_fail && writes {
            let (place, saved) = (f.slot(8), f.slot(8));
            f.store(&state, &place);
            self.copy_at(&mut f, state_ty, &saved, &place)?;
            Some(saved)
        } else {
            None
        };
        let args = params.iter().map(|(n, ty)| Value::new(ty.clone(), n)).collect::<Vec<_>>();
        let got = f.call(result.clone(), &self.symbol(name), &args);
        let done = if may_fail { f.load(I1, &Value::new(LlvmTy::Ptr, "%out")) } else { yes() };
        if let Some(saved) = saved {
            let size = self.object_size(state_ty)?;
            let spare = f.slot(size);
            let copy = f.load(LlvmTy::Ptr, &saved);
            let failed = f.not(&done);
            f.when(&failed, |f| {
                f.copy(&spare, &state, size);
                f.copy(&state, &copy, size);
                f.copy(&copy, &spare, size);
            });
            self.drop_at(&mut f, state_ty, &saved)?;
        }
        f.store(&outer, &global("deal"));
        let head = f.at(&turn, 8);
        let head = f.load(LlvmTy::Ptr, &head);
        f.call(LlvmTy::Void, "@ft.cell_settle", &[head, done]);
        f.w.ret((result != LlvmTy::Void).then_some(&got));
        let list = params.iter().map(|(n, ty)| format!("{ty} {n}")).collect::<Vec<_>>().join(", ");
        self.out.push_str(&f.finish(&format!("{result} @ft.a{}({list})", self.numbers[name])));
        Ok(())
    }
}

impl Body<'_, '_> {
    pub fn create(&mut self, name: &str, args: &[Reg], span: Span) -> Result<(Ty, Val), Error> {
        let (made, state) = if self.cx.unit.routines.contains_key(name) {
            let params = self.cx.routine(name)?.graph.params.iter().map(|(_, _, ty)| ty).collect::<Vec<_>>();
            let vals = self.handed(args, &params)?;
            self.call_body(name, &vals, Some(span))?
        } else {
            let ty = state_of(name);
            let state = self.record(name, &[], &ty, span)?;
            (ty, state)
        };
        let cell = Ty::Cell(name.to_string());
        let open = |body: &mut Self, state: Value| body.f.call(I64, "@ft.cell_open", &[state]);
        match (&made, state) {
            (Ty::Optional(..), Val::Mem(at)) => {
                let present = self.f.load(I1, &at);
                let payload = self.f.at(&at, 1);
                let cause = self.f.load(I64, &payload);
                let ty = Ty::optional(cell);
                let val = self.maybe(&ty, &present, &cause, |body, out| {
                    let state = body.f.load(LlvmTy::Ptr, &payload);
                    let addr = open(body, state);
                    body.f.store(&addr, out);
                    Ok(())
                })?;
                Ok((ty, val))
            }
            (_, Val::One(state)) => {
                let addr = open(self, state);
                Ok((cell, Val::One(addr)))
            }
            _ => Err(Error::new(format!("{} is not a cell state", made.name()))),
        }
    }

    pub fn message(&mut self, letter: Letter, base: Reg, name: &str, args: &[Reg], span: Span) -> Result<(Ty, Val), Error> {
        let (ty, val) = self.plain(base)?;
        let (Ty::Cell(cell) | Ty::Addr(cell), Val::One(addr)) = (&ty, val) else {
            return Err(Error::new(format!("{} takes no messages", ty.name())));
        };
        let handler = format!("{cell}.{name}");
        let params = self.cx.routine(&handler)?.graph.params.iter().map(|(_, _, ty)| ty).collect::<Vec<_>>();
        if params.len() != args.len() + 1 {
            return Err(Error::new(format!("message to {handler} does not match its signature")));
        }
        let mut vals = self.handed(args, &params[..args.len()])?;
        if letter == Letter::Emit {
            let letter = self.sealed(&handler, &addr, &vals)?;
            let deal = self.f.load(LlvmTy::Ptr, &global("deal"));
            self.f.call(LlvmTy::Void, "@ft.cell_append", &[deal, letter]);
            return Ok(self.none());
        }
        let mailbox = self.mailbox(&addr, span)?;
        if letter == Letter::Post {
            let letter = self.sealed(&handler, &addr, &vals)?;
            return self.sited(span, |body| {
                body.f.call(LlvmTy::Void, "@ft.cell_post", &[mailbox, letter]);
                Ok(body.none())
            });
        }
        let busy = self.idle(&mailbox, span)?;
        let dbg = self.cx.dbg_location(span, &self.name);
        self.sited(span, |body| {
            body.f.call_at(LlvmTy::Void, "@ft.cell_work", std::slice::from_ref(&mailbox), dbg);
            body.f.store(&Value::int(8, 1), &busy);
            vals.push(Val::One(body.f.load(LlvmTy::Ptr, &mailbox)));
            let answer = body.call_body(&handler, &vals, Some(span))?;
            body.f.store(&Value::int(8, 0), &busy);
            body.f.call_at(LlvmTy::Void, "@ft.cell_work", std::slice::from_ref(&mailbox), dbg);
            Ok(answer)
        })
    }

    /// Closes a cell after its letters. Only a written `drain` objects to a cell
    /// that has already stopped.
    pub fn drain(&mut self, cell: Reg, explicit: bool, span: Span) -> Result<(Ty, Val), Error> {
        let (ty, val) = self.plain(cell)?;
        let (inner, addr) = match (&ty, val) {
            (Ty::Optional(inner, _), Val::Mem(at)) => {
                let present = self.f.load(I1, &at);
                let at = self.f.at(&at, 1);
                let addr = self.f.load(I64, &at);
                (&**inner, self.f.pick(&present, &addr, &i64v(0)))
            }
            (_, Val::One(addr)) => (&ty, addr),
            _ => return Err(Error::new(format!("{} cannot be drained", ty.name()))),
        };
        let Ty::Cell(name) = inner else {
            return Err(Error::new(format!("{} cannot be drained", ty.name())));
        };
        if explicit {
            let mailbox = self.mailbox(&addr, span)?;
            self.idle(&mailbox, span)?;
        }
        let state = self.f.call(LlvmTy::Ptr, "@ft.cell_close", &[addr]);
        let place = self.f.slot(8);
        self.f.store(&state, &place);
        self.cx.drop_at(&mut self.f, &state_of(name), &place)?;
        Ok(self.none())
    }

    /// Mailbox of a live cell.
    fn mailbox(&mut self, addr: &Value, span: Span) -> Result<Value, Error> {
        let mailbox = self.f.call(LlvmTy::Ptr, "@fortis_cell_get", std::slice::from_ref(addr));
        let gone = self.f.is_null(&mailbox);
        self.guard(&gone, span, Reason::CellStopped)?;
        Ok(mailbox)
    }

    /// Stops unless the cell is free, and returns the address of its busy mark.
    fn idle(&mut self, mailbox: &Value, span: Span) -> Result<Value, Error> {
        let at = self.f.at(mailbox, BUSY);
        let busy = self.f.load(I8, &at);
        let busy = self.f.icmp(crate::writer::IntPred::Ne, &busy, &Value::int(8, 0));
        self.guard(&busy, span, Reason::CellBusy)?;
        Ok(at)
    }

    /// A letter that owns its arguments.
    fn sealed(&mut self, handler: &str, addr: &Value, vals: &[Val]) -> Result<Value, Error> {
        self.cx.queue.push((Part::Letter, handler.to_string()));
        let (slots, size) = self.cx.letter(handler)?;
        let letter = self.f.call(LlvmTy::Ptr, "@fortis_alloc", &[i64v(i64::from(size))]);
        self.f.store(&null(), &letter);
        let at = self.f.at(&letter, CODE);
        self.f.store(&global(&format!("l{}", self.cx.numbers[handler])), &at);
        let at = self.f.at(&letter, TARGET);
        self.f.store(addr, &at);
        for (val, (ty, offset)) in vals.iter().zip(&slots) {
            let at = self.f.at(&letter, *offset);
            self.write(val, ty, &at)?;
        }
        Ok(letter)
    }

    /// Letters delivered during `call` stop the program at `span`: their handlers
    /// have no call of their own in the source.
    pub fn sited<T>(&mut self, span: Span, call: impl FnOnce(&mut Self) -> Result<T, Error>) -> Result<T, Error> {
        let mut before = Vec::new();
        for (name, reason) in [("cell_stopped", Reason::CellStopped), ("cell_deep", Reason::StackLimitExceeded)] {
            let site = self.cx.site(span, reason)?;
            before.push((global(name), self.f.load(I32, &global(name))));
            self.f.store(&Value::int(32, site), &global(name));
        }
        let out = call(self)?;
        for (place, site) in before {
            self.f.store(&site, &place);
        }
        Ok(out)
    }

    /// Whether calling `name` directly settles a deal.
    pub fn deals(&self, name: &str) -> bool {
        self.cx.deal(name).is_some()
    }
}
