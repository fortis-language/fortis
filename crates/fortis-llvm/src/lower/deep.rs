//! Comparison and printing of values whose type can contain itself.
//!
//! Such a value may be nested to any depth, so the depth is counted and limited
//! instead of left to the machine stack. A level is an entity, a list, or a map
//! that is entered; fields laid out in place add none. One loop compares, one
//! checks the nesting before anything is printed, and one prints. They keep a
//! frame per level in a static buffer of `MAX_NESTING` frames, so the machine
//! stack does not grow and nothing is allocated. The loops never run inside each
//! other: map keys cannot contain themselves and are compared by plain helpers.

use std::collections::{BTreeMap, BTreeSet};

use fortis_diagnostics::Span;
use fortis_graph::{MapKind, Ty};
use fortis_trap::{MAX_NESTING, Reason};

use super::Cx;
use super::fun::{Fun, I1, I64, i64v, yes};
use super::glue::{Glue, ptr};
use super::release::key;
use super::types::Val;
use crate::Error;
use crate::writer::{Binary, IntPred, Label, LlvmTy, Value};

/// What a loop does with the value it walks.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Walk {
    Same,
    Check,
    Show,
}

/// Types of the values the loops start from, and what is known about types.
#[derive(Default)]
pub(super) struct Deep {
    roots: BTreeMap<Walk, Vec<Ty>>,
    of: BTreeMap<String, bool>,
}

/// Offsets inside the frame of one level: the record or item whose parts are
/// walked, in both values; the list or map it belongs to; the number of the item;
/// and the place in the code to continue from when the level below is done.
const AT: u64 = 0;
const OTHER_AT: u64 = 8;
const HEAD: u64 = 16;
const OTHER_HEAD: u64 = 24;
const ITEM: u64 = 32;
const PLACE: u64 = 40;
const FRAME: i64 = 48;

const LEVELS: &str = "@ft.levels";

struct Loop {
    walk: Walk,
    /// Address of the current frame.
    frame: Value,
    /// Blocks entered by the loop, with the code of each.
    blocks: Vec<(Ty, Label)>,
    back: Label,
    resume: Vec<Label>,
}

impl Loop {
    fn load(&self, f: &mut Fun, ty: LlvmTy, field: u64) -> Value {
        let frame = f.load(LlvmTy::Ptr, &self.frame);
        let at = f.at(&frame, field);
        f.load(ty, &at)
    }

    fn store(&self, f: &mut Fun, value: &Value, field: u64) {
        let frame = f.load(LlvmTy::Ptr, &self.frame);
        let at = f.at(&frame, field);
        f.store(value, &at);
    }

    /// Address of the part at `offset`, and of its pair when two values are compared.
    fn part(&self, f: &mut Fun, offset: u64) -> (Value, Value) {
        let base = self.load(f, LlvmTy::Ptr, AT);
        let a = f.at(&base, offset);
        let b = if self.walk == Walk::Same {
            let base = self.load(f, LlvmTy::Ptr, OTHER_AT);
            f.at(&base, offset)
        } else {
            a.clone()
        };
        (a, b)
    }
}

fn sink() -> Value {
    ptr("%sink")
}

fn site() -> Value {
    Value::int(32, "%site")
}

impl Cx<'_> {
    /// Whether a value of `ty` may be nested to any depth.
    pub(super) fn deep(&mut self, ty: &Ty) -> Result<bool, Error> {
        let name = key(ty);
        if let Some(&known) = self.deep.of.get(&name) {
            return Ok(known);
        }
        let (mut seen, mut next, mut found) = (BTreeSet::from([name.clone()]), vec![ty.clone()], false);
        while let Some(ty) = next.pop() {
            if self.types.handle(&ty) && self.ring(&ty)?.is_some() {
                found = true;
                break;
            }
            for part in self.contents(&ty)? {
                if seen.insert(key(&part)) {
                    next.push(part);
                }
            }
        }
        self.deep.of.insert(name, found);
        Ok(found)
    }

    /// Whether `ty` holds an entity, a list, or a map in place.
    fn holds_block(&mut self, ty: &Ty) -> Result<bool, Error> {
        if self.types.handle(ty) {
            return Ok(true);
        }
        for part in self.contents(ty)? {
            if self.holds_block(&part)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether `ty` is a block with no other block in it.
    fn flat(&mut self, ty: &Ty) -> Result<bool, Error> {
        for part in self.contents(ty)? {
            if self.holds_block(&part)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn root(&mut self, walk: Walk, ty: &Ty) -> Value {
        let roots = self.deep.roots.entry(walk).or_default();
        let name = key(ty);
        let i = roots.iter().position(|t| key(t) == name).unwrap_or_else(|| {
            roots.push(ty.clone());
            roots.len() - 1
        });
        Value::int(32, i)
    }

    /// Place that a value nested too deep is reported at. The checker does not
    /// record it, because only the types in the machine code tell who needs it.
    pub(super) fn nesting_site(&mut self, span: Span) -> Value {
        Value::int(32, self.sites.note(span, Reason::StackLimitExceeded))
    }

    pub(super) fn same_deep(&mut self, f: &mut Fun, ty: &Ty, a: &Value, b: &Value, site: &Value) -> Value {
        let root = self.root(Walk::Same, ty);
        f.call(I1, "@ft.same", &[a.clone(), b.clone(), root, site.clone()])
    }

    /// Stops at `site` when the value is nested too deep to be printed.
    pub(super) fn check_nesting(&mut self, f: &mut Fun, ty: &Ty, at: &Value, site: &Value) -> Result<(), Error> {
        if let Ty::Ref(inner) | Ty::MutRef(inner) | Ty::Ptr(inner) | Ty::MutPtr(inner) = ty {
            let to = f.load(LlvmTy::Ptr, at);
            return self.check_nesting(f, inner, &to, site);
        }
        if self.deep(ty)? {
            let root = self.root(Walk::Check, ty);
            f.call(LlvmTy::Void, "@ft.nesting", &[at.clone(), root, site.clone()]);
        }
        Ok(())
    }

    /// Prints a value that `check_nesting` has let through.
    pub(super) fn show_deep(&mut self, f: &mut Fun, ty: &Ty, sink: &Value, at: &Value) {
        let root = self.root(Walk::Show, ty);
        f.call(LlvmTy::Void, "@ft.print", &[sink.clone(), at.clone(), root]);
    }

    /// Writes the loops that the program uses.
    pub(super) fn deep_loops(&mut self) -> Result<(), Error> {
        let roots = std::mem::take(&mut self.deep.roots);
        if !roots.is_empty() {
            let size = (i64::from(MAX_NESTING) + 1) * FRAME;
            self.out.push_str(&format!("{LEVELS} = internal global [{size} x i8] zeroinitializer, align 16\n\n"));
        }
        for (walk, types) in roots {
            self.deep_loop(walk, &types)?;
        }
        Ok(())
    }

    fn deep_loop(&mut self, walk: Walk, roots: &[Ty]) -> Result<(), Error> {
        let mut f = Fun::new(0);
        let mut run = Loop {
            walk, frame: f.slot(8), blocks: Vec::new(), back: f.w.fresh_label(), resume: Vec::new(),
        };
        f.store(&ptr(LEVELS), &run.frame);
        run.store(&mut f, &ptr("%p"), AT);
        if walk == Walk::Same {
            run.store(&mut f, &ptr("%q"), OTHER_AT);
        }
        let starts = roots.iter().map(|_| f.w.fresh_label()).collect::<Vec<_>>();
        let table = starts.iter().enumerate().skip(1)
            .map(|(i, label)| (Value::int(32, i), *label)).collect::<Vec<_>>();
        f.w.switch(&Value::int(32, "%root"), starts[0], &table);
        for (ty, start) in roots.iter().zip(starts) {
            f.w.block(start);
            self.walk_part(&mut f, &mut run, ty, 0)?;
            f.w.ret((walk == Walk::Same).then(yes).as_ref());
        }

        let mut done = 0;
        while let Some((ty, label)) = run.blocks.get(done).cloned() {
            f.w.block(label);
            self.walk_block(&mut f, &mut run, &ty)?;
            f.w.br(run.back);
            done += 1;
        }

        f.w.block(run.back);
        let frame = f.load(LlvmTy::Ptr, &run.frame);
        let above = f.idx(&frame, &i64v(-FRAME));
        f.store(&above, &run.frame);
        let place = run.load(&mut f, I64, PLACE);
        let table = run.resume.iter().enumerate().skip(1)
            .map(|(i, label)| (i64v(i as i64), *label)).collect::<Vec<_>>();
        let first = *run.resume.first().ok_or_else(|| Error::new("a deep value without a block"))?;
        f.w.switch(&place, first, &table);

        self.out.push_str(&f.finish(match walk {
            Walk::Same => "i1 @ft.same(ptr %p, ptr %q, i32 %root, i32 %site)",
            Walk::Check => "void @ft.nesting(ptr %p, i32 %root, i32 %site)",
            Walk::Show => "void @ft.print(ptr %sink, ptr %p, i32 %root)",
        }));
        Ok(())
    }

    /// Walks the part of type `ty` at `offset` from the current record or item. The
    /// code after a block is entered from the loop, so nothing computed before the
    /// block may be used there.
    fn walk_part(&mut self, f: &mut Fun, run: &mut Loop, ty: &Ty, offset: u64) -> Result<(), Error> {
        let block = self.types.handle(ty);
        if block && run.walk != Walk::Show {
            let frame = f.load(LlvmTy::Ptr, &run.frame);
            let last = f.at(&ptr(LEVELS), u64::from(MAX_NESTING) * FRAME as u64);
            let full = f.icmp(IntPred::Eq, &frame, &last);
            f.trap_when(&full, &site(), &i64v(0), &i64v(0));
        }
        if block && !self.flat(ty)? {
            self.enter(f, run, ty, offset);
            return Ok(());
        }
        if block || !self.holds_block(ty)? {
            return self.walk_plain(f, run, ty, offset);
        }
        match ty {
            Ty::Optional(inner, faults) => {
                let (a, b) = run.part(f, offset);
                let present = f.load(I1, &a);
                if run.walk == Walk::Same {
                    let other = f.load(I1, &b);
                    let same = f.icmp(IntPred::Eq, &present, &other);
                    self.differ(f, &same);
                }
                let (some, none, after) = (f.w.fresh_label(), f.w.fresh_label(), f.w.fresh_label());
                f.w.branch(&present, some, none);
                f.w.block(some);
                self.walk_part(f, run, inner, offset + 1)?;
                f.w.br(after);
                f.w.block(none);
                match run.walk {
                    Walk::Show => self.put(f, &sink(), "empty"),
                    Walk::Same if !faults.is_unnamed_only() => {
                        let code = self.same_cause(f, faults, &a, &b);
                        let arms = self.named_codes(ty)?.into_iter()
                            .map(|(code, atom)| (code, f.w.fresh_label(), atom)).collect::<Vec<_>>();
                        let table = arms.iter()
                            .map(|(code, label, _)| (Value::int(64, *code), *label)).collect::<Vec<_>>();
                        f.w.switch(&code, after, &table);
                        for (_, label, atom) in arms {
                            f.w.block(label);
                            self.walk_part(f, run, &atom, offset + 9)?;
                            f.w.br(after);
                        }
                        f.w.block(after);
                        return Ok(());
                    }
                    _ => {}
                }
                f.w.br(after);
                f.w.block(after);
            }
            Ty::Data(..) => self.walk_record(f, run, ty, offset)?,
            Ty::Enum(name) => {
                let (a, b) = run.part(f, offset);
                if run.walk == Walk::Same && let Some(tag) = self.types.tag(ty)? {
                    let (x, y) = (f.load(tag.clone(), &a), f.load(tag, &b));
                    let same = f.icmp(IntPred::Eq, &x, &y);
                    self.differ(f, &same);
                }
                self.by_case(f, ty, &a, run.walk == Walk::Show, |cx, f, case| {
                    let title = format!("{name}::{}", case.name);
                    if case.fields.is_empty() {
                        cx.put(f, &sink(), &title);
                        return Ok(());
                    }
                    cx.walk_fields(f, run, &title, &case.fields, offset)
                })?;
            }
            _ => return Err(Error::new(format!("{} inside a deep value", ty.name()))),
        }
        Ok(())
    }

    /// Walks a part that the plain helpers handle: it has no block in it, or it is a
    /// block with no other block in it.
    fn walk_plain(&mut self, f: &mut Fun, run: &Loop, ty: &Ty, offset: u64) -> Result<(), Error> {
        match run.walk {
            Walk::Same => {
                let (a, b) = run.part(f, offset);
                let same = self.eq_at(f, ty, &a, &b, &site())?;
                self.differ(f, &same);
            }
            Walk::Check => {}
            Walk::Show => {
                let (at, _) = run.part(f, offset);
                self.show_at(f, ty, &sink(), &at, &yes())?;
            }
        }
        Ok(())
    }

    fn walk_record(&mut self, f: &mut Fun, run: &mut Loop, ty: &Ty, offset: u64) -> Result<(), Error> {
        let Ty::Data(name, _) = ty else {
            return Err(Error::new(format!("{} has no fields", ty.name())));
        };
        let fields = self.types.fields(ty)?;
        self.walk_fields(f, run, name, &fields, offset)
    }

    fn walk_fields(
        &mut self, f: &mut Fun, run: &mut Loop, title: &str, fields: &[super::types::Field], offset: u64,
    ) -> Result<(), Error> {
        for (i, field) in fields.iter().enumerate() {
            if run.walk == Walk::Show {
                let lead = if i > 0 { ", ".to_string() } else { format!("{title} {{ ") };
                self.put(f, &sink(), &format!("{lead}{} = ", field.name));
            }
            self.walk_part(f, run, &field.ty, offset + field.offset)?;
        }
        if run.walk == Walk::Show {
            self.put(f, &sink(), " }");
        }
        Ok(())
    }

    /// Goes one level down, into the block whose address is at `offset`.
    fn enter(&mut self, f: &mut Fun, run: &mut Loop, ty: &Ty, offset: u64) {
        let name = key(ty);
        let code = run.blocks.iter().find(|(t, _)| key(t) == name).map(|(_, label)| *label)
            .unwrap_or_else(|| {
                let label = f.w.fresh_label();
                run.blocks.push((ty.clone(), label));
                label
            });
        let resume = f.w.fresh_label();
        let (a, b) = run.part(f, offset);
        run.store(f, &i64v(run.resume.len() as i64), PLACE);
        run.resume.push(resume);
        let (a, b) = (f.load(LlvmTy::Ptr, &a), (run.walk == Walk::Same).then(|| f.load(LlvmTy::Ptr, &b)));
        let frame = f.load(LlvmTy::Ptr, &run.frame);
        let below = f.idx(&frame, &i64v(FRAME));
        f.store(&below, &run.frame);
        run.store(f, &a, AT);
        if let Some(b) = b {
            run.store(f, &b, OTHER_AT);
        }
        f.w.br(code);
        f.w.block(resume);
    }

    /// Walks the entity, list, or map of the current frame.
    fn walk_block(&mut self, f: &mut Fun, run: &mut Loop, ty: &Ty) -> Result<(), Error> {
        if matches!(ty, Ty::Data(..)) {
            return self.walk_record(f, run, ty, 0);
        }
        let same = run.walk == Walk::Same;
        let a = run.load(f, LlvmTy::Ptr, AT);
        run.store(f, &a, HEAD);
        run.store(f, &i64v(0), ITEM);
        if same {
            let b = run.load(f, LlvmTy::Ptr, OTHER_AT);
            run.store(f, &b, OTHER_HEAD);
            let (n, m) = (f.load(I64, &a), f.load(I64, &b));
            let equal = f.icmp(IntPred::Eq, &n, &m);
            self.differ(f, &equal);
        }
        if run.walk == Walk::Show {
            self.put_open(f, &sink(), ty);
        }

        let (ask, inside, after) = (f.w.fresh_label(), f.w.fresh_label(), f.w.fresh_label());
        f.w.br(ask);
        f.w.block(ask);
        let (head, i) = (run.load(f, LlvmTy::Ptr, HEAD), run.load(f, I64, ITEM));
        let count = f.load(I64, &head);
        let more = f.icmp(IntPred::Slt, &i, &count);
        f.w.branch(&more, inside, after);

        f.w.block(inside);
        let mut parts = self.item_parts(ty)?;
        let at = self.entry(f, ty, &head, &i)?;
        run.store(f, &at, AT);
        if same {
            let other = run.load(f, LlvmTy::Ptr, OTHER_HEAD);
            let at = self.paired_entry(f, ty, &other, &i, &at)?;
            run.store(f, &at, OTHER_AT);
            parts = parts.split_off(parts.len() - 1);
        }
        if run.walk == Walk::Show {
            self.put_lead(f, &sink(), ty, &i);
        }
        for (n, (part, offset)) in parts.iter().enumerate() {
            if n > 0 && run.walk == Walk::Show {
                self.put(f, &sink(), " = ");
            }
            self.walk_part(f, run, part, *offset)?;
        }
        let i = run.load(f, I64, ITEM);
        let next = f.bin(Binary::Add, &i, &i64v(1));
        run.store(f, &next, ITEM);
        f.w.br(ask);

        f.w.block(after);
        if run.walk == Walk::Show {
            self.put_close(f, &sink(), ty, &count);
        }
        Ok(())
    }

    /// Entry of the map or list `other` that is compared with entry `i` at `at`:
    /// the same position, or the same key in a map without order.
    pub(super) fn paired_entry(
        &mut self, f: &mut Fun, ty: &Ty, other: &Value, i: &Value, at: &Value,
    ) -> Result<Value, Error> {
        match ty {
            Ty::Map(key, _, MapKind::Tree) => {
                let pair = self.entry(f, ty, other, i)?;
                let order = self.glue(Glue::Cmp, key);
                let order = f.call(LlvmTy::Int(32), &order, &[at.clone(), pair.clone()]);
                let same = f.icmp(IntPred::Eq, &order, &Value::int(32, 0));
                self.differ(f, &same);
                Ok(pair)
            }
            Ty::Map(..) => {
                let found = self.find(f, ty, other, &Val::Mem(at.clone()))?;
                let any = f.icmp(IntPred::Sge, &found, &i64v(0));
                self.differ(f, &any);
                self.entry(f, ty, other, &found)
            }
            _ => self.entry(f, ty, other, i),
        }
    }
}
