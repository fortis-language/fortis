//! Release of values whose type can contain itself.
//!
//! Types that reach each other through what they own form a ring, and a value of
//! such a type may be nested to any depth. One loop per ring releases it. Going
//! into a child, the loop leaves the way back in the slot that held the child:
//! the parent block and the place in the code to continue from. A block is freed
//! when its last child is done, so every block is entered once, freed once, and
//! the slot is dead memory all the while. Neither the machine stack nor the heap
//! grows with the depth.

use std::collections::{BTreeMap, BTreeSet};

use fortis_graph::{MapKind, Ty};

use super::Cx;
use super::fun::{Fun, I1, I64, i64v, null};
use super::glue::{Glue, cause_code, header};
use crate::Error;
use crate::writer::{Binary, Cast, IntPred, Label, LlvmTy, Value};

const I32: LlvmTy = LlvmTy::Int(32);

/// Width of an address of the supported 64-bit targets. The bits above it carry
/// the place to continue from.
const ADDRESS_BITS: u32 = 48;

/// A heap block that takes part in a ring.
#[derive(Clone)]
enum Kind {
    /// An entity, a list, or a map.
    Value(Ty),
    /// What the named closure captured.
    Captured(String),
}

/// Types that own each other, with their blocks. The number of a block kind is
/// its position plus one; zero is an environment with nothing of the ring in it.
#[derive(Clone)]
pub(super) struct Ring {
    members: BTreeSet<String>,
    kinds: Vec<Kind>,
}

#[derive(Default)]
pub(super) struct Rings {
    list: Vec<Ring>,
    /// Ring of every type examined so far.
    of: BTreeMap<String, Option<usize>>,
}

/// State of the search for strongly connected types.
#[derive(Default)]
struct Search {
    order: BTreeMap<String, usize>,
    open: Vec<(String, Ty)>,
}

/// The registers of a loop and the places it jumps to.
struct Loop {
    id: usize,
    /// Block being released.
    node: Value,
    /// Way back from `node`; zero at the outermost block.
    up: Value,
    /// Record, element, or environment inside `node` whose parts are released.
    at: Value,
    enter: Vec<Label>,
    env: Label,
    back: Label,
    resume: Vec<Label>,
}

/// Name of a type in the ownership graph. A function value may stand where a
/// weaker contract is asked for, so contracts do not tell function types apart.
pub(super) fn key(ty: &Ty) -> String {
    let Ty::Fn(sig) = ty else {
        return ty.key();
    };
    let params = sig.params.iter().map(Ty::name).collect::<Vec<_>>().join(", ");
    let result = sig.result.as_deref().map_or_else(|| Ty::Unit.name(), Ty::name);
    format!("fn ({params}) as {result}")
}

impl Cx<'_> {
    /// Ring of `ty`, or `None` when a value of this type cannot contain another.
    pub(super) fn ring(&mut self, ty: &Ty) -> Result<Option<usize>, Error> {
        let name = key(ty);
        if !self.rings.of.contains_key(&name) {
            self.connect(ty, &name, &mut Search::default())?;
        }
        Ok(self.rings.of[&name])
    }

    /// Visits what `ty` owns and closes the component it is the root of.
    fn connect(&mut self, ty: &Ty, name: &str, search: &mut Search) -> Result<usize, Error> {
        let number = search.order.len();
        search.order.insert(name.to_string(), number);
        let place = search.open.len();
        search.open.push((name.to_string(), ty.clone()));
        let (mut low, mut own) = (number, false);
        for part in self.owned_parts(ty)? {
            let part_name = key(&part);
            own |= part_name == name;
            if self.rings.of.contains_key(&part_name) {
                continue;
            }
            low = low.min(match search.order.get(&part_name) {
                Some(&seen) => seen,
                None => self.connect(&part, &part_name, search)?,
            });
        }
        if low == number {
            let found = search.open.split_off(place);
            let ring = (own || found.len() > 1).then_some(self.rings.list.len());
            for (name, _) in &found {
                self.rings.of.insert(name.clone(), ring);
            }
            if ring.is_some() {
                let ring = self.blocks_of(found)?;
                self.rings.list.push(ring);
            }
        }
        Ok(low)
    }

    fn blocks_of(&mut self, found: Vec<(String, Ty)>) -> Result<Ring, Error> {
        let members = found.iter().map(|(name, _)| name.clone()).collect::<BTreeSet<_>>();
        let mut kinds = Vec::new();
        for (_, ty) in found {
            if matches!(ty, Ty::Fn(_)) {
                for closure in self.closures_of(&ty) {
                    let (slots, _) = self.captured(&closure)?;
                    if slots.iter().any(|(_, ty, _)| members.contains(&key(ty))) {
                        kinds.push(Kind::Captured(closure));
                    }
                }
            } else if self.types.handle(&ty) {
                kinds.push(Kind::Value(ty));
            }
        }
        Ok(Ring { members, kinds })
    }

    /// Closures whose values may have the function type `ty`.
    fn closures_of(&self, ty: &Ty) -> Vec<String> {
        let name = key(ty);
        self.closures.iter().filter(|(_, made)| key(made) == name)
            .map(|(closure, _)| (*closure).to_string()).collect()
    }

    /// Types of the parts that a value of `ty` shows: items, fields, a present value
    /// and the data of its faults.
    pub(super) fn contents(&mut self, ty: &Ty) -> Result<Vec<Ty>, Error> {
        Ok(match ty {
            Ty::List(_) | Ty::Map(..) => self.item_parts(ty)?.into_iter().map(|(t, _)| t).collect(),
            Ty::Optional(inner, faults) => std::iter::once(&**inner).chain(faults.types()).cloned().collect(),
            Ty::Data(..) => self.types.fields(ty)?.into_iter().map(|f| f.ty).collect(),
            Ty::Enum(_) => self.types.cases(ty)?.into_iter().flat_map(|c| c.fields).map(|f| f.ty).collect(),
            _ => Vec::new(),
        })
    }

    /// Types a value of `ty` holds directly and has to release. Texts own nothing
    /// further and are left out.
    fn owned_parts(&mut self, ty: &Ty) -> Result<Vec<Ty>, Error> {
        let mut parts = self.contents(ty)?;
        if matches!(ty, Ty::Fn(_)) {
            for closure in self.closures_of(ty) {
                parts.extend(self.captured(&closure)?.0.into_iter().map(|(_, ty, _)| ty));
            }
        }
        let mut out = Vec::new();
        for part in parts {
            if !matches!(part, Ty::Str) && self.types.owns(&part)? {
                out.push(part);
            }
        }
        Ok(out)
    }

    /// Ring of the type of a closure, and the number of its environment there.
    pub(super) fn closure_kind(&mut self, closure: &str) -> Result<Option<usize>, Error> {
        let ty = self.closures.get(closure).cloned()
            .ok_or_else(|| Error::new(format!("{closure} has no function type")))?;
        let Some(id) = self.ring(&ty)? else {
            return Ok(None);
        };
        let found = self.rings.list[id].kinds.iter()
            .position(|k| matches!(k, Kind::Captured(name) if name == closure));
        Ok(Some(found.map_or(0, |i| i + 1)))
    }

    /// Releases the block `node` of the handle type `ty`, which is in ring `id`.
    pub(super) fn free_value(&mut self, f: &mut Fun, id: usize, ty: &Ty, node: &Value) -> Result<(), Error> {
        let number = self.kind_number(id, ty)?;
        self.free_block(f, id, node, &Value::int(32, number));
        Ok(())
    }

    /// Releases the environment `env` of a function whose type is in ring `id`.
    pub(super) fn free_environment(&mut self, f: &mut Fun, id: usize, env: &Value) {
        let release = f.load(LlvmTy::Ptr, env);
        let number = f.call(I32, &release.name, std::slice::from_ref(env));
        self.free_block(f, id, env, &number);
    }

    fn free_block(&mut self, f: &mut Fun, id: usize, node: &Value, number: &Value) {
        if self.requested.insert((Glue::Ring, id)) {
            self.pending.push((Glue::Ring, id));
        }
        f.call(LlvmTy::Void, &format!("@ft.free.{id}"), &[node.clone(), number.clone()]);
    }

    fn kind_number(&self, id: usize, ty: &Ty) -> Result<usize, Error> {
        let name = key(ty);
        self.rings.list[id].kinds.iter()
            .position(|k| matches!(k, Kind::Value(t) if key(t) == name)).map(|i| i + 1)
            .ok_or_else(|| Error::new(format!("{} is not a block of its ring", ty.name())))
    }

    /// The loop of ring `id`.
    pub(super) fn ring_body(&mut self, id: usize) -> Result<(), Error> {
        let kinds = self.rings.list[id].kinds.clone();
        let mut f = Fun::new(0);
        let mut run = Loop {
            id, node: f.slot(8), up: f.slot(8), at: f.slot(8),
            enter: kinds.iter().map(|_| f.w.fresh_label()).collect(),
            env: f.w.fresh_label(), back: f.w.fresh_label(), resume: Vec::new(),
        };
        f.store(&Value::new(LlvmTy::Ptr, "%node"), &run.node);
        f.store(&i64v(0), &run.up);
        let bare = f.w.fresh_label();
        let table = run.enter.iter().enumerate()
            .map(|(i, label)| (Value::int(32, i + 1), *label)).collect::<Vec<_>>();
        f.w.switch(&Value::new(I32, "%kind"), bare, &table);

        f.w.block(bare);
        self.leave(&mut f, &run);

        for (i, kind) in kinds.iter().enumerate() {
            f.w.block(run.enter[i]);
            match kind {
                Kind::Value(ty @ (Ty::List(_) | Ty::Map(..))) => self.release_items(&mut f, &mut run, kind, ty)?,
                Kind::Value(ty) => {
                    self.locate(&mut f, &run, kind)?;
                    for field in self.types.fields(ty)? {
                        self.release_part(&mut f, &mut run, kind, &field.ty, field.offset)?;
                    }
                    self.leave(&mut f, &run);
                }
                Kind::Captured(closure) => {
                    self.locate(&mut f, &run, kind)?;
                    for (_, ty, offset) in self.captured(closure)?.0 {
                        self.release_part(&mut f, &mut run, kind, &ty, offset)?;
                    }
                    self.leave(&mut f, &run);
                }
            }
        }

        if kinds.iter().any(|k| matches!(k, Kind::Captured(_))) {
            f.w.block(run.env);
            let env = f.load(LlvmTy::Ptr, &run.node);
            let release = f.load(LlvmTy::Ptr, &env);
            let number = f.call(I32, &release.name, &[env]);
            f.w.switch(&number, bare, &table);
        }

        f.w.block(run.back);
        let up = f.load(I64, &run.up);
        let parent = f.bin(Binary::And, &up, &i64v((1 << ADDRESS_BITS) - 1));
        let parent = f.cast(Cast::Inttoptr, &parent, LlvmTy::Ptr);
        f.store(&parent, &run.node);
        let place = f.bin(Binary::Lshr, &up, &i64v(i64::from(ADDRESS_BITS)));
        let done = f.w.fresh_label();
        let table = run.resume.iter().enumerate()
            .map(|(i, label)| (i64v(i as i64 + 1), *label)).collect::<Vec<_>>();
        f.w.switch(&place, done, &table);
        f.w.block(done);
        f.w.ret(None);
        self.out.push_str(&f.finish(&format!("void @ft.free.{id}(ptr %node, i32 %kind)")));
        Ok(())
    }

    /// Frees the current block and goes back to its parent.
    fn leave(&self, f: &mut Fun, run: &Loop) {
        let node = f.load(LlvmTy::Ptr, &run.node);
        f.call(LlvmTy::Void, "@fortis_free", &[node]);
        f.w.br(run.back);
    }

    /// Releases the items from the last one. The count goes down after an item is
    /// done, so it names the current item when the loop comes back from a child.
    fn release_items(&mut self, f: &mut Fun, run: &mut Loop, kind: &Kind, ty: &Ty) -> Result<(), Error> {
        let (ask, inside, after) = (f.w.fresh_label(), f.w.fresh_label(), f.w.fresh_label());
        f.w.br(ask);
        f.w.block(ask);
        let head = f.load(LlvmTy::Ptr, &run.node);
        let count = f.load(I64, &head);
        let more = f.icmp(IntPred::Ne, &count, &i64v(0));
        f.w.branch(&more, inside, after);

        f.w.block(inside);
        self.locate(f, run, kind)?;
        for (part, offset) in self.item_parts(ty)? {
            self.release_part(f, run, kind, &part, offset)?;
        }
        let head = f.load(LlvmTy::Ptr, &run.node);
        let count = f.load(I64, &head);
        let left = f.add(&count, -1);
        f.store(&left, &head);
        f.w.br(ask);

        f.w.block(after);
        let head = f.load(LlvmTy::Ptr, &run.node);
        self.free_storage(f, ty, &head);
        f.w.br(run.back);
        Ok(())
    }

    /// Sets `at` to the record, environment, or current item of the current block.
    fn locate(&mut self, f: &mut Fun, run: &Loop, kind: &Kind) -> Result<(), Error> {
        let node = f.load(LlvmTy::Ptr, &run.node);
        let at = match kind {
            Kind::Value(ty @ (Ty::List(_) | Ty::Map(..))) => {
                let count = f.load(I64, &node);
                let last = f.add(&count, -1);
                self.entry(f, ty, &node, &last)?
            }
            _ => node,
        };
        f.store(&at, &run.at);
        Ok(())
    }

    /// Releases the part of type `ty` at `offset` from `at`, going round the loop
    /// for blocks of the ring.
    fn release_part(&mut self, f: &mut Fun, run: &mut Loop, kind: &Kind, ty: &Ty, offset: u64) -> Result<(), Error> {
        if !self.types.owns(ty)? {
            return Ok(());
        }
        let base = f.load(LlvmTy::Ptr, &run.at);
        let at = f.at(&base, offset);
        if !self.rings.list[run.id].members.contains(&key(ty)) {
            return self.drop_at(f, ty, &at);
        }
        match ty {
            Ty::Fn(_) => {
                let env = run.env;
                self.descend(f, run, kind, offset + 8, env)?;
            }
            _ if self.types.handle(ty) => {
                let enter = run.enter[self.kind_number(run.id, ty)? - 1];
                self.descend(f, run, kind, offset, enter)?;
            }
            Ty::Optional(inner, _) => {
                // One branch into two arms: the code after a child is entered from
                // the loop, so nothing computed before it may be used there.
                let present = f.load(I1, &at);
                let (some, none, after) = (f.w.fresh_label(), f.w.fresh_label(), f.w.fresh_label());
                f.w.branch(&present, some, none);
                f.w.block(some);
                self.release_part(f, run, kind, inner, offset + 1)?;
                f.w.br(after);
                f.w.block(none);
                let arms = self.named_codes(ty)?;
                if !arms.is_empty() {
                    let code = cause_code(f, &at);
                    let arms = arms.into_iter().map(|(code, atom)| (code, f.w.fresh_label(), atom)).collect::<Vec<_>>();
                    let table = arms.iter()
                        .map(|(code, label, _)| (Value::int(64, *code), *label)).collect::<Vec<_>>();
                    f.w.switch(&code, after, &table);
                    for (_, label, atom) in arms {
                        f.w.block(label);
                        self.release_part(f, run, kind, &atom, offset + 9)?;
                        f.w.br(after);
                    }
                } else {
                    f.w.br(after);
                }
                f.w.block(after);
            }
            Ty::Data(..) => for field in self.types.fields(ty)? {
                self.release_part(f, run, kind, &field.ty, offset + field.offset)?;
            },
            Ty::Enum(_) => self.by_case(f, ty, &at, false, |cx, f, case| {
                for field in &case.fields {
                    cx.release_part(f, run, kind, &field.ty, offset + field.offset)?;
                }
                Ok(())
            })?,
            _ => return Err(Error::new(format!("nothing to release in {}", ty.name()))),
        }
        Ok(())
    }

    /// Goes into the block whose address is at `offset` from `at`, leaves the way
    /// back in that slot, and continues here when the block is released. A handle
    /// that was moved away is null.
    fn descend(&mut self, f: &mut Fun, run: &mut Loop, kind: &Kind, offset: u64, enter: Label) -> Result<(), Error> {
        let base = f.load(LlvmTy::Ptr, &run.at);
        let slot = f.at(&base, offset);
        let child = f.load(LlvmTy::Ptr, &slot);
        let some = f.icmp(IntPred::Ne, &child, &null());
        let (inside, resume, after) = (f.w.fresh_label(), f.w.fresh_label(), f.w.fresh_label());
        f.w.branch(&some, inside, after);

        f.w.block(inside);
        run.resume.push(resume);
        let place = u16::try_from(run.resume.len())
            .map_err(|_| Error::new("a type has too many parts that contain it"))?;
        let up = f.load(I64, &run.up);
        f.store(&up, &slot);
        let node = f.load(LlvmTy::Ptr, &run.node);
        let way = f.cast(Cast::Ptrtoint, &node, I64);
        let way = f.bin(Binary::Or, &way, &i64v((u64::from(place) << ADDRESS_BITS) as i64));
        f.store(&way, &run.up);
        f.store(&child, &run.node);
        f.w.br(enter);

        f.w.block(resume);
        self.locate(f, run, kind)?;
        let base = f.load(LlvmTy::Ptr, &run.at);
        let slot = f.at(&base, offset);
        let up = f.load(I64, &slot);
        f.store(&up, &run.up);
        f.w.br(after);
        f.w.block(after);
        Ok(())
    }

    /// Frees the blocks of a list or a map whose items are released.
    pub(super) fn free_storage(&mut self, f: &mut Fun, ty: &Ty, head: &Value) {
        if matches!(ty, Ty::Map(_, _, MapKind::Tree)) {
            f.call(LlvmTy::Void, "@fortis_tree_free", std::slice::from_ref(head));
            return;
        }
        let (_, items) = header(f, head);
        if matches!(ty, Ty::Map(..)) {
            let slots_at = f.at(head, 24);
            let slots = f.load(LlvmTy::Ptr, &slots_at);
            f.call(LlvmTy::Void, "@fortis_free", &[slots]);
        }
        f.call(LlvmTy::Void, "@fortis_free", &[items]);
        f.call(LlvmTy::Void, "@fortis_free", std::slice::from_ref(head));
    }
}
