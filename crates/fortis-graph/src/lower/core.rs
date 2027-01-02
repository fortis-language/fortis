use super::*;
use crate::verify::recontracts;

impl<'a> Lower<'a> {
    pub(super) fn new(
        meta: LowerMeta<'a>,
        mut_ref: &'a dyn Fn(Span) -> bool,
        base: &str,
        binding: Option<BindingId>,
    ) -> Lower<'a> {
        let resolution = meta.resolution;
        let mut lifted = HashMap::new();
        if let Some(binding) = binding {
            lifted.insert(binding, base.to_string());
        }
        Lower {
            resolution,
            meta,
            mut_ref,
            typed: None,
            condition_bound: None,
            params: Vec::new(),
            result: None,
            reg_types: Vec::new(),
            binding_types: std::collections::BTreeMap::new(),
            site_ids: std::collections::BTreeMap::new(),
            lifted,
            base: base.to_string(),
            next_lifted: 0,
            decls: Vec::new(),
            blocks: vec![Raw {
                instrs: Vec::new(),
                end: None,
                region: RegionId(0),
            }],
            at: 0,
            next: 0,
            loops: Vec::new(),
            walks: Vec::new(),
            regions: vec![None],
            region: RegionId(0),
            minted: resolution.bindings.len() as u32 + 1,
            stepped: Vec::new(),
            params_at_call: HashMap::new(),
            reasons: Vec::new(),
            armed: Vec::new(),
            cell_frames: Vec::new(),
            bound_create: None,
            in_condition: Vec::new(),
            condition_calls: HashMap::new(),
            mir_meta: None,
            requires: None,
            ownership_scopes: Vec::new(),
            rollback: None,
            cell_return: false,
            store_target: None,
            pending_call_value: None,
            arm_reasons: HashMap::new(),
            frames: Vec::new(),
            push_plan: HashMap::new(),
            put_plan: HashMap::new(),
            undo_plan: HashMap::new(),
            in_compensation: 0,
            executing: Vec::new(),
            active_undo: BTreeMap::new(),
            index_values: HashMap::new(),
            index_ready: false,
        }
    }

    pub(super) fn create_expr_span(e: &Expr) -> Option<Span> {
        match &e.kind {
            ExprKind::Create { .. } => Some(e.span),
            ExprKind::MethodCall { base, name, .. } if name == "or_stop" => {
                Self::create_expr_span(base)
            }
            ExprKind::Try { base, .. } => Self::create_expr_span(base),
            _ => None,
        }
    }

    /// Merges cell-owner frames from branches converging after a fork.
    ///
    /// If a cell was closed on some paths but not others, introduces a liveness flag:
    /// closing paths clear it to `0`, live paths keep the `1` written at creation, and
    /// the scope-exit close checks the flag so the cell drains exactly once.
    pub(super) fn merge_cell_frames(
        &mut self,
        live: &[(BlockId, Vec<Vec<CellOwner>>)],
        saved: &[Vec<CellOwner>],
    ) -> Vec<Vec<CellOwner>> {
        if live.is_empty() {
            return vec![Vec::new(); saved.len()];
        }
        let depth = live
            .iter()
            .map(|(_, frames)| frames.len())
            .min()
            .unwrap_or(0);
        let mut merged = Vec::with_capacity(depth);
        for level in 0..depth {
            let mut frame: Vec<CellOwner> = Vec::new();
            for (_, frames) in live {
                for entry in &frames[level] {
                    let known = frame
                        .iter()
                        .any(|c| c.binding == entry.binding);
                    if !known {
                        frame.push(entry.clone());
                    }
                }
            }
            for entry in &mut frame {
                let states: Vec<Option<Option<BindingId>>> = live
                    .iter()
                    .map(|(_, frames)| {
                        frames[level]
                            .iter()
                            .find(|c| c.binding == entry.binding)
                            .map(|c| c.alive)
                    })
                    .collect();
                if states.iter().all(|s| matches!(s, Some(None))) {
                    continue;
                }
                if let Some(flag) = Self::one_flag(&states) {
                    for ((block, _), state) in
                        live.iter().zip(&states)
                    {
                        if state.is_none() {
                            let at = entry.at();
                            self.write_alive(*block, flag, "0", at);
                        }
                    }
                    entry.alive = Some(flag);
                    continue;
                }
                let flag = self.mark_alive(entry, live, &states);
                entry.alive = Some(flag);
            }
            merged.push(frame);
        }
        merged
    }

    /// Finds the single liveness flag used by live paths so paths that already closed
    /// the cell reuse the same flag.
    pub(super) fn one_flag(
        states: &[Option<Option<BindingId>>],
    ) -> Option<BindingId> {
        let mut seen: Option<BindingId> = None;
        for state in states {
            let Some(Some(flag)) = state else {
                continue;
            };
            match seen {
                Some(was) if was != *flag => return None,
                None => seen = Some(*flag),
                _ => {}
            }
        }
        seen
    }

    /// Creates a liveness flag and instructs closing paths to clear it to `0`. The
    /// initial `1` is emitted once at cell creation.
    pub(super) fn mark_alive(
        &mut self,
        entry: &CellOwner,
        live: &[(BlockId, Vec<Vec<CellOwner>>)],
        states: &[Option<Option<BindingId>>],
    ) -> BindingId {
        let flag = self.minted();
        let at = entry.at();
        self.write_alive(entry.decl, flag, "1", at);
        for ((block, _), state) in live.iter().zip(states) {
            match state {
                Some(None) => {}
                None => self.write_alive(*block, flag, "0", at),
                Some(Some(other)) => {
                    let read = self.fresh();
                    self.push_meta(
                        *block,
                        Instr::Set {
                            dest: read,
                            op: Op::Load {
                                binding: *other,
                                name: ALIVE.to_string(),
                            },
                            span: at,
                        },
                    );
                    self.push_meta(
                        *block,
                        Instr::Store {
                            binding: flag,
                            name: ALIVE.to_string(),
                            value: read,
                            span: at,
                        },
                    );
                }
            }
        }
        flag
    }

    /// Emits integer literal `text` in block `at` and stores it into `flag`.
    pub(super) fn write_alive(
        &mut self,
        at: BlockId,
        binding: BindingId,
        text: &str,
        span: Span,
    ) {
        self.write_constant(at, binding, ALIVE, text, span);
    }

    /// Appends an instruction to an already-built block (used when branches finish
    /// after merging) while recording its type and site metadata.
    pub(super) fn push_meta(&mut self, at: BlockId, instr: Instr) {
        let idx = self.blocks[at.0 as usize].instrs.len();
        self.record_instr_meta(at.0, idx, &instr);
        self.blocks[at.0 as usize].instrs.push(instr);
    }

    pub(super) fn moved_cell_source(&self, e: &Expr) -> Option<BindingId> {
        match &e.kind {
            ExprKind::Name(_) => self.resolution.use_at(e.span),
            ExprKind::Try { base, .. } => self.moved_cell_source(base),
            ExprKind::MethodCall { base, name, .. }
                if name == "or_stop" =>
            {
                self.moved_cell_source(base)
            }
            _ => None,
        }
    }

    pub(super) fn drop_cell_anywhere(&mut self, id: BindingId) {
        for frame in &mut self.cell_frames {
            frame.retain(|c| c.binding != id);
        }
    }

    pub(super) fn register_cell(
        &mut self,
        binding: BindingId,
        name: &str,
        span: Span,
        moved_from: Option<BindingId>,
    ) {
        let optional = self.resolution.is_optional_cell_owner(binding);
        let is_owner = self.resolution.is_cell_owner(binding) || optional;
        if !is_owner {
            if let Some(src) = moved_from {
                self.drop_cell_anywhere(src);
            }
            return;
        }
        let mut entry = CellOwner {
            binding,
            name: name.to_string(),
            span,
            optional,
            decl: self.here(),
            alive: None,
        };
        if let Some(src) = moved_from {
            entry.alive = self.alive_flag(src);
            if let Some(frame) = self.cell_frames.last_mut() {
                if let Some(slot) =
                    frame.iter_mut().find(|c| c.binding == src)
                {
                    *slot = entry;
                    return;
                }
            }
            self.drop_cell_anywhere(src);
        }
        if let Some(frame) = self.cell_frames.last_mut() {
            frame.push(entry);
        }
    }

    /// Returns the liveness flag binding tracking whether cell `id` is still open.
    pub(super) fn alive_flag(&self, id: BindingId) -> Option<BindingId> {
        self.cell_frames
            .iter()
            .flatten()
            .find(|c| c.binding == id)
            .and_then(|c| c.alive)
    }

    /// Reports whether closing active cells creates blocks (`~Cell` or partially
    /// closed cells), requiring return values to be parked in a binding across blocks.
    pub(super) fn close_makes_blocks(&self) -> bool {
        self.cell_frames
            .iter()
            .flatten()
            .any(|c| c.optional || c.alive.is_some())
    }

    /// Closes live cell owners from frames `from..` in LIFO order.
    pub(super) fn close_cells(&mut self, from: usize) {
        let Some(slice) = self.cell_frames.get(from..) else {
            return;
        };
        let to_close: Vec<CellOwner> = slice
            .iter()
            .rev()
            .flat_map(|frame| frame.iter().rev().cloned())
            .collect();
        for entry in to_close {
            if self.is_closed() {
                break;
            }
            match entry.alive {
                Some(flag) => self.close_if_alive(&entry, flag),
                None => self.close_owner(&entry),
            }
        }
    }

    /// Emits a conditional `drain` guarded by `flag` so paths that closed the cell
    /// explicitly do not drain it a second time.
    pub(super) fn close_if_alive(&mut self, entry: &CellOwner, flag: BindingId) {
        let at = entry.at();
        let read = self.fresh();
        self.lay(Instr::Set {
            dest: read,
            op: Op::Load {
                binding: flag,
                name: ALIVE.to_string(),
            },
            span: at,
        });
        let zero = self.fresh();
        self.lay(Instr::Set {
            dest: zero,
            op: Op::Const("0".to_string()),
            span: at,
        });
        let alive = self.fresh();
        self.lay(Instr::Set {
            dest: alive,
            op: Op::Binary {
                op: BinOp::Ne,
                left: read,
                right: zero,
            },
            span: at,
        });
        let close_blk = self.opened();
        let after_blk = self.opened();
        self.seal_with(End::Branch {
            cond: alive,
            then: close_blk,
            other: after_blk,
        });
        self.switch_to(close_blk);
        self.close_owner(entry);
        self.seal_with(End::Goto(after_blk));
        self.switch_to(after_blk);
    }

    /// Closes `entry` here: emits `drain`, guarded by a presence check for `~Cell`.
    pub(super) fn close_owner(&mut self, entry: &CellOwner) {
        let loaded = self.fresh();
        self.lay(Instr::Set {
            dest: loaded,
            op: Op::Load {
                binding: entry.binding,
                name: entry.name.clone(),
            },
            span: entry.span,
        });
        if !entry.optional {
            let stopped = self.fresh();
            self.lay(Instr::Set {
                dest: stopped,
                op: Op::Drain {
                    cell: loaded,
                    explicit: false,
                },
                span: entry.span,
            });
            return;
        }
        let has = self.has_value(loaded, entry.span);
        let close_blk = self.opened();
        let after_blk = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: close_blk,
            other: after_blk,
        });
        self.switch_to(close_blk);
        let again = self.fresh();
        self.lay(Instr::Set {
            dest: again,
            op: Op::Load {
                binding: entry.binding,
                name: entry.name.clone(),
            },
            span: entry.span,
        });
        let inner = self.fresh();
        self.lay(Instr::Set {
            dest: inner,
            op: Op::Inside(again),
            span: entry.span,
        });
        let stopped = self.fresh();
        self.lay(Instr::Set {
            dest: stopped,
            op: Op::Drain {
                cell: inner,
                explicit: false,
            },
            span: entry.span,
        });
        self.seal_with(End::Goto(after_blk));
        self.switch_to(after_blk);
    }

    /// Allocates a fresh synthetic `BindingId` past all resolver-assigned IDs.
    pub(super) fn minted(&mut self) -> BindingId {
        let id = BindingId(self.minted);
        self.minted += 1;
        id
    }

    /// Allocates a fresh unique virtual register.
    pub(super) fn fresh(&mut self) -> Reg {
        let r = Reg(self.next);
        self.next += 1;
        r
    }

    /// Creates a new basic block without switching the current insertion point.
    pub(super) fn opened(&mut self) -> BlockId {
        self.blocks.push(Raw {
            instrs: Vec::new(),
            end: None,
            region: self.region,
        });
        BlockId((self.blocks.len() - 1) as u32)
    }

    pub(super) fn switch_to(&mut self, to: BlockId) {
        self.at = to.0 as usize;
    }

    /// Lifts a nested function body under `<owner>$<number>` with its capture list.
    pub(super) fn lift(&mut self, f: &Function, captures: Vec<Capture>) -> String {
        let name = format!("{}${}", self.base, self.next_lifted);
        self.next_lifted += 1;
        self.decls.push(Lifted {
            name: name.clone(),
            function: f.clone(),
            captures,
            condition_calls: self.in_condition.clone(),
        });
        name
    }

    pub(super) fn call_value(
        &mut self,
        callee: &Expr,
        args: &[Expr],
    ) -> Result<Op, Untranslated> {
        let mut all = vec![callee];
        all.extend(args);
        let mut values = self.operands_as(&all, |i| if i == 0 { Access::Read } else { Access::Give }, true)?.into_iter();
        if self.mir_meta.is_some() {
            let binding = self.resolution.use_at(callee.span);
            let sig = if !callee.id.is_dummy() {
                self.meta.types.get(callee.id).and_then(|t| match t {
                    Ty::Fn(sig) => Some(sig.clone()),
                    _ => None,
                })
            } else {
                None
            };
            self.pending_call_value = Some(CallValueMeta { binding, sig });
        }
        Ok(Op::CallValue {
            callee: values.next().expect("callee operand"),
            args: values.collect(),
        })
    }

    pub(super) fn is_expr_borrowed_mut(&self, e: &Expr) -> bool {
        let ty = self.meta.types.get(e.id).map(|t| match self.active_bound() {
            Some(bound) => substituted(t, bound),
            None => t.clone(),
        });
        ty.is_some_and(|t| t.is_borrowed_mut_or_opt())
    }

    pub(super) fn lay_store_as(&mut self, role: StoreRole, instr: Instr) {
        let prev = self.store_target;
        if let Instr::Store { binding, .. } = &instr {
            self.store_target = Some((*binding, role));
        }
        self.lay(instr);
        self.store_target = prev;
    }

    /// Returns the block currently receiving instructions.
    pub(super) fn here(&self) -> BlockId {
        BlockId(self.at as u32)
    }

    /// Creates a new memory region nested inside the current region.
    pub(super) fn opened_region(&mut self) -> RegionId {
        self.regions.push(Some(self.region));
        RegionId((self.regions.len() - 1) as u32)
    }

    /// Reports whether the current block already has a terminator (e.g. after
    /// `return`, trailing unreachable statements have nowhere to go).
    pub(super) fn is_closed(&self) -> bool {
        self.blocks[self.at].end.is_some()
    }

    pub(super) fn attach_typed(&mut self, typed: &'a TypedContext<'a>) {
        self.typed = Some(typed);
        self.params = typed
            .params
            .iter()
            .map(|(id, name, ty)| {
                let ty = substituted(ty, typed.bound).erased_effects();
                self.binding_types.insert(*id, ty.clone());
                (*id, name.clone(), ty)
            })
            .collect();
        self.result = typed
            .result
            .map(|ty| substituted(ty, typed.bound).erased_effects());
    }

    pub(super) fn active_bound(&self) -> Option<&HashMap<String, Ty>> {
        self.typed.map(|typed| self.condition_bound.as_ref().unwrap_or(typed.bound))
    }

    pub(super) fn ty_at(&self, span: Span) -> Option<Ty> {
        self.checked_ty(span, false)
    }

    pub(super) fn expr_type(&self, e: &Expr) -> Option<Ty> {
        self.node_type(e.id)
    }

    /// Checked type of a node with the active generic arguments applied.
    pub(super) fn node_type(&self, id: NodeId) -> Option<Ty> {
        let typed = self.meta.types.get(id)?;
        let ty = match self.active_bound() {
            Some(bound) => substituted(typed, bound),
            None => typed.clone(),
        };
        Some(ty.erased_effects())
    }

    pub(super) fn injected_at(&self, span: Span) -> Option<Ty> {
        self.checked_ty(span, true)
    }

    fn checked_ty(&self, span: Span, injection: bool) -> Option<Ty> {
        let typed = self.typed?;
        let table = if injection { typed.meta.injections } else { typed.meta.types };
        let ty = typed.nodes.get(table, span)?;
        Some(substituted(ty, self.active_bound()?))
    }

    pub(super) fn effective_at(&self, span: Span) -> Option<Ty> {
        self.injected_at(span).or_else(|| self.ty_at(span))
    }

    pub(super) fn set_reg_ty(&mut self, reg: Reg, ty: Ty) {
        if self.typed.is_none() {
            return;
        }
        let slot = reg.0 as usize;
        if self.reg_types.len() <= slot {
            self.reg_types.resize(slot + 1, None);
        }
        self.reg_types[slot] = Some(ty.erased_effects());
    }

    pub(super) fn set_binding_ty(&mut self, binding: BindingId, ty: Ty) {
        if self.typed.is_none() {
            return;
        }
        self.binding_types.insert(binding, ty.erased_effects());
    }

    pub(super) fn lay_i64(&mut self, text: &str, span: Span) -> Reg {
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::Const(text.to_string()),
            span,
        });
        self.set_reg_ty(dest, Ty::Int(IntWidth::signed(64)));
        dest
    }

    /// The value behind the reference `held`, if it has the type of `binding`.
    /// The value stays with its owner.
    pub(super) fn seen_through(
        &mut self,
        held: Reg,
        binding: BindingId,
        span: Span,
    ) -> Option<Reg> {
        let Some(Some(Ty::Ref(inner) | Ty::MutRef(inner))) =
            self.reg_types.get(held.0 as usize)
        else {
            return None;
        };
        if self.binding_types.get(&binding) != Some(&**inner) {
            return None;
        }
        let ty = inner.as_ref().clone();
        let seen = self.fresh();
        self.lay(Instr::Set {
            dest: seen,
            op: Op::Widen { value: held },
            span,
        });
        self.set_reg_ty(seen, ty);
        Some(seen)
    }

    pub(super) fn carry_empty_for_binding(
        &mut self,
        held: Reg,
        binding: BindingId,
        span: Span,
        whole: Span,
    ) -> Reg {
        let Some(target_ty) = self.binding_types.get(&binding).cloned() else {
            return held;
        };
        let step_ty = self.ty_at(whole).map(|t| t.erased_effects());
        let carried_ty = match &step_ty {
            Some(st) if opt_depth(&target_ty) > opt_depth(st) => st.clone(),
            _ => target_ty.clone(),
        };
        let cur = self.reg_types.get(held.0 as usize).and_then(Option::as_ref);
        let carried = if cur == Some(&carried_ty) {
            held
        } else {
            let c = self.method_op(held, "leave~", vec![], span);
            self.set_reg_ty(c, carried_ty.clone());
            c
        };
        let extra = opt_depth(&target_ty).saturating_sub(opt_depth(&carried_ty));
        if extra > 0 {
            self.wrap_n(carried, extra, span, &target_ty)
        } else {
            carried
        }
    }

    pub(super) fn lay_step_empty(
        &mut self,
        dest: Reg,
        op_span: Span,
        binding: BindingId,
        span: Span,
        whole: Span,
    ) -> Reg {
        self.lay_empty(dest, op_span, Some(binding), Some(whole));
        let Some(target_ty) = self.binding_types.get(&binding).cloned() else {
            return dest;
        };
        let Some(step_ty) = self.ty_at(whole).map(|t| t.erased_effects())
        else {
            return dest;
        };
        let extra = opt_depth(&target_ty).saturating_sub(opt_depth(&step_ty));
        if extra > 0 {
            self.set_reg_ty(dest, step_ty);
            self.wrap_n(dest, extra, span, &target_ty)
        } else {
            dest
        }
    }

    pub(super) fn site_at(&self, span: Span) -> u32 {
        self.typed.and_then(|typed| typed.meta.sites.first_at(span))
            .unwrap_or(crate::ir::UNPLACED)
    }

    pub(super) fn empty_op(&self, span: Span) -> Op {
        if self.typed.is_some() {
            Op::EmptyMaybe {
                site: self.site_at(span),
            }
        } else {
            Op::Const("empty".to_string())
        }
    }

    pub(super) fn lay_empty(
        &mut self,
        dest: Reg,
        span: Span,
        target: Option<BindingId>,
        type_span: Option<Span>,
    ) {
        let op = self.empty_op(span);
        self.lay(Instr::Set { dest, op, span });
        if self.typed.is_some() {
            let slot = dest.0 as usize;
            let from_type_span = type_span.and_then(|at| self.effective_at(at));
            let resolved = from_type_span.or_else(|| {
                if self.reg_types.get(slot).and_then(Option::as_ref).is_none() {
                    target
                        .and_then(|b| self.binding_types.get(&b))
                        .cloned()
                } else {
                    None
                }
            });
            if let Some(ty) = resolved {
                self.set_reg_ty(dest, ty);
            }
        }
    }

    pub(super) fn wrap_if_injected(
        &mut self,
        dest: Reg,
        span: Span,
    ) -> Reg {
        let Some(target) = self.injected_at(span) else {
            return dest;
        };
        let target = target.erased_effects();
        let Ty::Optional(..) = &target else {
            return dest;
        };
        if let Some(fitted) = self.fit(dest, &target, span) {
            return fitted;
        }
        dest
    }

    /// Brings `reg` to `want` when one layer or a fault-set step does it:
    /// widening an optional, or wrapping a value into an optional.
    pub(super) fn fit(
        &mut self,
        reg: Reg,
        want: &Ty,
        span: Span,
    ) -> Option<Reg> {
        let have = self
            .reg_types
            .get(reg.0 as usize)
            .and_then(Option::as_ref)
            .cloned()?;
        let want = want.erased_effects();
        if have == want {
            return None;
        }
        if let (
            Ty::Optional(got, from),
            Ty::Optional(want_inner, to),
        ) = (&have, &want)
            && ((from != to && from.is_subset_of(to) && fits_shape(got, want_inner))
                || recontracts(&have, &want))
        {
            let reg = if from == to {
                reg
            } else {
                self.with_contract(reg, &Ty::Optional(want_inner.clone(), from.clone()), span)
            };
            let widened = self.fresh();
            self.lay(Instr::Set {
                dest: widened,
                op: Op::Widen { value: reg },
                span,
            });
            self.set_reg_ty(widened, want);
            return Some(widened);
        }
        if let Ty::Optional(inner, faults) = &want
            && fits_shape(&have, inner)
        {
            let reg = self.with_contract(reg, inner, span);
            let have = if recontracts(&have, inner) {
                inner.as_ref().clone()
            } else {
                have
            };
            let wrapped = self.fresh();
            self.lay(Instr::Set {
                dest: wrapped,
                op: Op::WrapMaybe { value: reg },
                span,
            });
            let wrapped_ty = Ty::Optional(Box::new(have), faults.clone());
            self.set_reg_ty(wrapped, wrapped_ty);
            return Some(wrapped);
        }
        None
    }

    /// Gives a function, or an optional of one, the contract written in `want`.
    /// The type of an optional includes the contract of its payload, so the payload
    /// takes the wanted contract before it is wrapped.
    fn with_contract(&mut self, reg: Reg, want: &Ty, span: Span) -> Reg {
        let have = self.reg_types.get(reg.0 as usize).and_then(Option::as_ref);
        if !have.is_some_and(|have| recontracts(have, want)) {
            return reg;
        }
        if let Ty::Optional(..) = want {
            let widened = self.fresh();
            self.lay(Instr::Set {
                dest: widened,
                op: Op::Widen { value: reg },
                span,
            });
            self.set_reg_ty(widened, want.clone());
            return widened;
        }
        // A read has the type of the place it reads: by that type the place is
        // emptied or left as it is.
        if !matches!(
            self.def_op(reg),
            Some(
                Op::Load { .. } | Op::Field { .. } | Op::Index { .. } | Op::Next { .. }
                    | Op::Inside(_) | Op::FaultPart { .. } | Op::Unary { .. }
            )
        ) {
            self.set_reg_ty(reg, want.clone());
            return reg;
        }
        let kept = self.minted();
        self.set_binding_ty(kept, want.clone());
        self.lay(Instr::Store {
            binding: kept,
            name: "function".to_string(),
            value: reg,
            span,
        });
        self.read_minted(kept, "function", span)
    }

    fn def_op(&self, reg: Reg) -> Option<&Op> {
        self.blocks.iter().rev().flat_map(|b| b.instrs.iter().rev()).find_map(|i| match i {
            Instr::Set { dest, op, .. } if *dest == reg => Some(op),
            _ => None,
        })
    }

    pub(super) fn wrap_n(
        &mut self,
        mut reg: Reg,
        count: usize,
        span: Span,
        target: &Ty,
    ) -> Reg {
        if self.typed.is_none() || count == 0 {
            return reg;
        }
        let mut layers: Vec<Ty> = Vec::with_capacity(count);
        let mut cur = target;
        layers.push(cur.clone());
        for _ in 1..count {
            match cur {
                Ty::Optional(inner, _) => {
                    cur = inner;
                    layers.push(cur.clone());
                }
                _ => break,
            }
        }
        layers.reverse();
        while layers.len() < count {
            layers.push(target.clone());
        }
        if let Some(Ty::Optional(inner, _)) = layers.first() {
            let inner = inner.erased_effects();
            reg = self.with_contract(reg, &inner, span);
        }
        let mut current = self
            .reg_types
            .get(reg.0 as usize)
            .and_then(Option::as_ref)
            .cloned();
        for layer in layers.into_iter().take(count) {
            let wrapped_ty = match (&layer, &current) {
                (Ty::Optional(_, faults), Some(inner)) => {
                    Ty::Optional(Box::new(inner.clone()), faults.clone())
                }
                _ => layer,
            };
            let wrapped = self.fresh();
            self.lay(Instr::Set {
                dest: wrapped,
                op: Op::WrapMaybe { value: reg },
                span,
            });
            self.set_reg_ty(wrapped, wrapped_ty.clone());
            current = Some(wrapped_ty);
            reg = wrapped;
        }
        reg
    }

    pub(super) fn wrap_for_binding(
        &mut self,
        value: Reg,
        binding: BindingId,
        span: Span,
    ) -> Reg {
        let Some(typed) = self.typed else {
            return value;
        };
        let target_ty = self.binding_types.get(&binding).cloned()
            .or_else(|| self.effective_at(span).map(|t| t.erased_effects()));
        let Some(target_ty) = target_ty else {
            return value;
        };
        if !matches!(target_ty, Ty::Optional(..)) {
            return value;
        }
        if let Some(fitted) = self.fit(value, &target_ty, span) {
            return fitted;
        }
        let Ty::Optional(inner, _) = &target_ty else {
            unreachable!("checked optional just above")
        };
        let def_is_wrap = matches!(self.def_op(value), Some(Op::WrapMaybe { .. }));
        let field_depth = if let Some(program) = typed.program
            && let Some(Op::Field { base, name }) = self.def_op(value)
            && let Some(bt) = self.reg_types.get(base.0 as usize).and_then(Option::as_ref)
        {
            field_opt_depth(program, bt, name, self.active_bound().unwrap_or(typed.bound))
        } else {
            None
        };
        let cur = self.reg_types.get(value.0 as usize).and_then(Option::as_ref).cloned();
        if cur.as_ref().is_some_and(|c| fits_shape(c, inner)) {
            return self.wrap_n(value, 1, span, &target_ty);
        }
        // Handle multi-layer wrapping (e.g. `i64` -> `~(~i64)` or `~i64` -> `~(~i64)`).
        if let Some(cur_ty) = cur {
            let mut need = 0usize;
            let mut cur_opt = &target_ty;
            while let Ty::Optional(next, _) = cur_opt {
                need += 1;
                if fits_shape(&cur_ty, next.as_ref()) {
                    return self.wrap_n(
                        value,
                        need,
                        span,
                        &target_ty,
                    );
                }
                cur_opt = next;
            }
            if !def_is_wrap
                && !matches!(cur_ty, Ty::Ref(_) | Ty::MutRef(_))
            {
                let td = opt_depth(&target_ty);
                let vd = field_depth.unwrap_or_else(|| opt_depth(&cur_ty));
                if td > vd {
                    return self.wrap_n(
                        value,
                        td - vd,
                        span,
                        &target_ty,
                    );
                }
            }
        }
        value
    }

    fn record_instr_meta(&mut self, block_idx: u32, instr_idx: usize, instr: &Instr) {
        let Some(bound) = self.active_bound() else {
            return;
        };
        match instr {
            Instr::Set { dest, op, span } => {
                let ty = self.infer_op_ty(op, *span, bound).map(|t| t.erased_effects());
                if let Some(site) = self.meta.sites.first_at(*span) {
                    self.site_ids.insert((block_idx, instr_idx), site);
                }
                let slot = dest.0 as usize;
                if self.reg_types.len() <= slot {
                    self.reg_types.resize(slot + 1, None);
                }
                self.reg_types[slot] = ty;
            }
            Instr::Store {
                binding,
                value,
                span,
                ..
            } => {
                if !self.binding_types.contains_key(binding) {
                    let ty = self
                        .reg_types
                        .get(value.0 as usize)
                        .and_then(Option::as_ref)
                        .cloned();
                    // A variable of function type owns what its declared type may
                    // hold, which can be more than its first value holds.
                    let written = self.effective_at(*span).map(|ty| ty.erased_effects());
                    let ty = match (ty, written) {
                        (Some(ty @ Ty::Fn(_)), Some(wider)) if recontracts(&ty, &wider) => Some(wider),
                        (ty, written) => ty.or(written),
                    };
                    if let Some(ty) = ty {
                        self.binding_types.insert(*binding, ty.erased_effects());
                    }
                }
            }
            Instr::Drop { .. } => {}
        }
    }

    fn infer_op_ty(
        &self,
        op: &Op,
        span: Span,
        bound: &HashMap<String, Ty>,
    ) -> Option<Ty> {
        let at_ty = || self.ty_at(span);
        let reg_ty = |r: Reg| {
            self.reg_types.get(r.0 as usize).and_then(Option::as_ref).cloned()
        };
        match op {
            Op::Present(_)
            | Op::IsFault { .. }
            | Op::Is { .. }
            | Op::More { .. }
            | Op::Within { .. }
            | Op::Assert(_)
            | Op::Require(_) => Some(Ty::Bool),
            Op::Fault { .. } | Op::Widen { .. } => at_ty(),
            Op::FaultPart { value, fault } => match reg_ty(*value) {
                Some(Ty::Optional(_, faults)) => faults
                    .types()
                    .find(|t| t.key() == *fault)
                    .cloned()
                    .or_else(at_ty),
                Some(Ty::Ref(r)) => match r.as_ref() {
                    Ty::Optional(_, faults) => {
                        let atom = faults
                            .types()
                            .find(|t| t.key() == *fault)
                            .cloned();
                        match atom {
                            Some(atom) => {
                                let reffed =
                                    Ty::Ref(Box::new(atom.clone()));
                                Some(match at_ty() {
                                    Some(t)
                                        if t == atom || t == reffed =>
                                    {
                                        t
                                    }
                                    _ => reffed,
                                })
                            }
                            None => at_ty(),
                        }
                    }
                    _ => at_ty(),
                },
                Some(Ty::MutRef(r)) => match r.as_ref() {
                    Ty::Optional(_, faults) => {
                        let atom = faults
                            .types()
                            .find(|t| t.key() == *fault)
                            .cloned();
                        match atom {
                            Some(atom) => {
                                let reffed = Ty::MutRef(Box::new(
                                    atom.clone(),
                                ));
                                Some(match at_ty() {
                                    Some(t)
                                        if t == atom || t == reffed =>
                                    {
                                        t
                                    }
                                    _ => reffed,
                                })
                            }
                            None => at_ty(),
                        }
                    }
                    _ => at_ty(),
                },
                _ => at_ty(),
            },
            Op::Binary {
                op:
                    BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or,
                ..
            } => Some(Ty::Bool),
            Op::Inside(held) => match reg_ty(*held) {
                Some(Ty::Optional(inner, _)) => Some(*inner),
                Some(Ty::Ref(r)) => match *r {
                    Ty::Optional(inner, _) => {
                        let reffed = Ty::Ref(inner.clone());
                        Some(match at_ty() {
                            Some(t)
                                if t == *inner || t == reffed => t,
                            _ => reffed,
                        })
                    }
                    _ => at_ty(),
                },
                Some(Ty::MutRef(r)) => match *r {
                    Ty::Optional(inner, _) => {
                        let reffed = Ty::MutRef(inner.clone());
                        Some(match at_ty() {
                            Some(t)
                                if t == *inner || t == reffed => t,
                            _ => reffed,
                        })
                    }
                    _ => at_ty(),
                },
                _ => at_ty(),
            },
            Op::WrapMaybe { value } => {
                reg_ty(*value).map(|inner| Ty::optional(inner))
            }
            Op::EmptyMaybe { .. } => self.effective_at(span).map(|ty| {
                // A reset through a reference records the root type at this span.
                ty.behind().clone()
            }),
            Op::Load { binding, .. } => {
                self.binding_types.get(binding).cloned().or_else(|| at_ty())
            }
            Op::Const(text) => {
                let checked_ty = at_ty();
                if text == "true" || text == "false" {
                    Some(Ty::Bool)
                } else if text == "unit" {
                    Some(Ty::Unit)
                } else if text.starts_with('"') {
                    Some(Ty::Str)
                } else if text.starts_with('\'') {
                    Some(Ty::Char)
                } else if text == "empty" {
                    checked_ty.filter(|t| matches!(t, Ty::Optional(..)))
                } else if text.contains('.') {
                    checked_ty
                        .filter(|t| matches!(t, Ty::Float(_) | Ty::Decimal))
                        .or(Some(Ty::Float(64)))
                } else if text.replace('_', "").parse::<i128>().is_ok() {
                    checked_ty
                        .filter(|t| matches!(t, Ty::Int(_) | Ty::Float(_) | Ty::Decimal))
                        .or(Some(Ty::Int(IntWidth::signed(64))))
                } else {
                    checked_ty
                }
            }
            Op::Arena { .. } => Some(Ty::Arena),
            Op::Replace { base, .. } => reg_ty(*base).or_else(|| at_ty()),
            Op::WriteThrough { .. } | Op::Drain { .. } => Some(Ty::Unit),
            Op::Message {
                letter: Letter::Post | Letter::Emit,
                ..
            } => Some(Ty::Unit),
            Op::MethodCall { base, name, args }
                if name == "ref" && args.is_empty() =>
            {
                at_ty().or_else(|| reg_ty(*base).map(|t| Ty::Ref(Box::new(t))))
            }
            Op::MethodCall { name, .. } if name == "leave~" => {
                self.result.clone().or_else(|| at_ty())
            }
            Op::MethodCall { name, .. } if name == "cause~" => {
                Some(Ty::Cause)
            }
            Op::MethodCall { name, .. } if name == "len" => {
                at_ty().or(Some(Ty::Int(IntWidth::signed(64))))
            }
            Op::MethodCall { name, .. } if name == "find~" => {
                Some(Ty::Int(IntWidth::signed(64)))
            }
            Op::Index { base, .. } => at_ty().or_else(|| {
                let bt = reg_ty(*base)?;
                match bt.behind() {
                    Ty::List(item) => Some((**item).clone()),
                    Ty::Map(_, val, _) => Some((**val).clone()),
                    _ => None,
                }
            }),
            Op::Next { source, value, .. } => at_ty().or_else(|| {
                let bt = reg_ty(*source)?;
                match bt.behind() {
                    Ty::List(item)
                    | Ty::Span(item)
                    | Ty::MutSpan(item) => Some((**item).clone()),
                    Ty::Range(w) => Some(Ty::Int(*w)),
                    Ty::Map(key, item, _) => Some(if *value {
                        (**item).clone()
                    } else {
                        (**key).clone()
                    }),
                    _ => None,
                }
            }),
            Op::Field { base, name } => {
                let ty = at_ty().or_else(|| {
                    let typed = self.typed?;
                    let bt = reg_ty(*base)?;
                    field_ty_from_program(typed, &bt, name, bound)
                });
                if let (Some(program), Some(bt), Some(mut t)) =
                    (self.typed.and_then(|tc| tc.program), reg_ty(*base), ty.clone())
                    && !matches!(t, Ty::Ref(_) | Ty::MutRef(_))
                    && let Some(want) = field_opt_depth(program, &bt, name, bound)
                {
                    let have = opt_depth(&t);
                    if have > want {
                        for _ in 0..(have - want) {
                            if let Ty::Optional(inner, _) = t {
                                t = *inner;
                            }
                        }
                        return Some(t);
                    } else if have < want {
                        for _ in 0..(want - have) {
                            t = Ty::optional(t);
                        }
                        return Some(t);
                    }
                }
                ty
            }
            Op::Join(_) => Some(if at_ty() == Some(Ty::Text) {
                Ty::Text
            } else {
                Ty::Str
            }),
            _ => at_ty(),
        }
    }

    pub(super) fn place_use(&mut self, value: Reg, access: Access, span: Span) {
        self.use_with_type(value, access, span, None);
    }

    pub(super) fn use_with_type(
        &mut self, value: Reg, access: Access, span: Span, test: Option<Ty>,
    ) {
        if self.is_closed() || !self.in_condition.is_empty() {
            return;
        }
        let at = (self.at as u32, self.blocks[self.at].instrs.len());
        if let Some(meta) = &mut self.mir_meta {
            meta.place_uses.entry(at).or_default().push(PlaceUse {
                value, access, span, rollback: self.rollback, test,
            });
            if !self.ownership_scopes.is_empty() {
                meta.scopes.insert(at, self.ownership_scopes.clone());
            }
        }
    }

    pub(super) fn edge_use(&mut self, to: BlockId, value: Reg, access: Access, span: Span, test: Option<Ty>) {
        if let Some(meta) = &mut self.mir_meta {
            meta.edge_uses.insert((self.at as u32, to.0), PlaceUse {
                value, access, span, test, rollback: self.rollback,
            });
            if !self.ownership_scopes.is_empty() {
                let at = (self.at as u32, self.blocks[self.at].instrs.len());
                meta.scopes.insert(at, self.ownership_scopes.clone());
            }
        }
    }

    pub(super) fn lay(&mut self, instr: Instr) {
        if !self.is_closed() {
            let idx = self.blocks[self.at].instrs.len();
            let block_idx = self.at as u32;
            if !self.in_condition.is_empty() {
                self.condition_calls.insert(
                    (block_idx, idx),
                    self.in_condition.clone(),
                );
            }
            if let Some(meta) = self.mir_meta.as_mut() {
                if !self.ownership_scopes.is_empty() {
                    meta.scopes.insert((block_idx, idx), self.ownership_scopes.clone());
                }
                match &instr {
                    Instr::Store { binding, .. } => {
                        let minted_from = self.resolution.bindings.len() as u32 + 1;
                        if binding.0 < minted_from
                            && let Some((target, role)) = self.store_target
                            && target == *binding
                        {
                            meta.stores.insert((block_idx, idx), role);
                        }
                    }
                    Instr::Set {
                        op: Op::CallValue { .. },
                        ..
                    } => {
                        if let Some(cv) = self.pending_call_value.take() {
                            meta.call_values.insert((block_idx, idx), cv);
                        }
                    }
                    _ => {}
                }
            }
            self.record_instr_meta(block_idx, idx, &instr);
            self.blocks[self.at].instrs.push(instr);
        }
    }

    pub(super) fn seal_with(&mut self, end: End) {
        if !self.is_closed() {
            self.blocks[self.at].end = Some(end);
        }
    }

    /// Closes the current block with a return written at `span`.
    pub(super) fn return_with(&mut self, value: Option<Reg>, span: Span) {
        if !self.is_closed()
            && let Some(meta) = &mut self.mir_meta
        {
            meta.exits.insert(BlockId(self.at as u32), span);
        }
        self.seal_with(End::Return(value));
    }

    /// Reports whether `e` is a side-effect-free place (resolved binding or field
    /// chain). Indexing is excluded because index expressions evaluate once.
    pub(super) fn is_place(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Name(_) => {
                self.resolution.use_at(e.span).is_some()
            }
            ExprKind::Member { base, .. } => self.is_place(base),
            ExprKind::Unary { op: UnOp::Deref, value } => self.is_place(value),
            _ => false,
        }
    }

    pub(super) fn into_analysis(mut self, kind: &'static str, name: &str) -> (Graph, Vec<Lifted>, MirMeta) {
        let decls = std::mem::take(&mut self.decls);
        let mut meta = self.mir_meta.take().unwrap_or_default();
        meta.requires = self.requires.take().unwrap_or_default();
        (self.into_graph(kind, name.to_string()), decls, meta)
    }

    /// Finalizes the graph by closing any unterminated blocks (reachable only at dead
    /// tails) with `End::Stop`.
    pub(super) fn into_graph(self, kind: &'static str, name: String) -> Graph {
        Graph {
            kind,
            name,
            minted_from: self.resolution.bindings.len() as u32 + 1,
            blocks: self
                .blocks
                .into_iter()
                .map(|raw| Block {
                    instrs: raw.instrs,
                    end: raw.end.unwrap_or(End::Stop),
                    region: raw.region,
                })
                .collect(),
            regions: self.regions,
            stepped: self.stepped,
            condition_calls: self.condition_calls,
            params: self.params,
            result: self.result,
            reg_types: self.reg_types,
            binding_types: self.binding_types,
            site_ids: self.site_ids,
        }
    }
}

/// Counts leading `~` optional layers on a resolved type.
pub(super) fn opt_depth(ty: &Ty) -> usize {
    let mut depth = 0;
    let mut cur = ty;
    while let Ty::Optional(inner, _) = cur {
        depth += 1;
        cur = inner;
    }
    depth
}

/// Resolves a field type and carries over the receiver's reference layer.
fn field_ty_from_program(
    typed: &TypedContext<'_>,
    base_ty: &Ty,
    name: &str,
    bound: &HashMap<String, Ty>,
) -> Option<Ty> {
    let raw = (typed.field_type)(typed.program?, base_ty.behind(), name)?;
    let ty = substituted(&raw, bound).erased_effects();
    Some(match base_ty {
        Ty::Ref(_) => Ty::Ref(Box::new(ty)),
        Ty::MutRef(_) => Ty::MutRef(Box::new(ty)),
        _ => ty,
    })
}

fn field_opt_depth(
    program: &fortis_tree::Program,
    base_ty: &Ty,
    name: &str,
    bound: &HashMap<String, Ty>,
) -> Option<usize> {
    if let Some((variant, field_name)) = name.split_once('.') {
        let enum_name = match base_ty.behind() {
            Ty::Enum(n) | Ty::Data(n, _) => n,
            _ => return None,
        };
        let decl = program.enums.iter().find(|e| e.name == *enum_name)?;
        let var = decl.variants.iter().find(|v| v.name == variant)?;
        let field = var.fields.iter().find(|f| f.name == field_name)?;
        return Some(type_expr_opt_depth_bound(&field.ty, bound));
    }
    let (owner, args) = match base_ty.behind() {
        Ty::Data(n, args) => (n, args.as_slice()),
        Ty::Cell(n) => (n, &[][..]),
        _ => return None,
    };
    let decl = program.types.iter().find(|t| t.name == *owner)?;
    let field = decl.fields.iter().find(|f| f.name == name)?;
    let mut local = bound.clone();
    for ((g, _), ty) in decl.generics.iter().zip(args.iter()) {
        local.insert(g.clone(), ty.clone());
    }
    Some(type_expr_opt_depth_bound(&field.ty, &local))
}

fn type_expr_opt_depth_bound(
    ty: &fortis_tree::TypeExpr,
    bound: &HashMap<String, Ty>,
) -> usize {
    let mut depth = 0;
    let mut cur = ty;
    while let Some(inner) = cur.optional_inner() {
        depth += 1;
        cur = inner;
    }
    if let Some(name) = cur.plain_name()
        && let Some(sub) = bound.get(name)
    {
        depth += opt_depth(sub);
    }
    depth
}

/// Checks structural type equality while ignoring erased function contract/effect specs.
pub(super) fn fits_shape(actual: &Ty, expected: &Ty) -> bool {
    match (actual, expected) {
        (Ty::Fn(a), Ty::Fn(b)) => {
            a.params.len() == b.params.len()
                && a.params.iter().zip(&b.params).all(|(x, y)| fits_shape(x, y))
                && match (&a.result, &b.result) {
                    (Some(x), Some(y)) => fits_shape(x, y),
                    (None, None) => true,
                    _ => false,
                }
        }
        (Ty::Optional(a, got), Ty::Optional(b, want)) => {
            got == want && fits_shape(a, b)
        }
        _ => actual == expected,
    }
}
