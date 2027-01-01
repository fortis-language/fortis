use super::*;

impl<'a> Lower<'a> {
    /// Emits armed rollbacks in reverse registration order inside a reason frame so
    /// `{~}` sees the emptiness being returned. Only actions from `from` onward
    /// belong to the frames being left.
    pub(super) fn run_armed_range(
        &mut self,
        from: usize,
        leaving: Option<(BindingId, Span)>,
    ) -> Result<(), Untranslated> {
        let inside = self.region;
        let actions: Vec<Armed> =
            self.armed[from..self.armed.len()].to_vec();
        for (offset, undo) in actions.iter().enumerate().rev() {
            let index = from + offset;
            if self.executing.contains(&index) {
                continue;
            }
            match undo {
                Armed::Undo { block, span } => {
                    let Some(&region) = self.active_undo.get(&index) else {
                        continue;
                    };
                    if region != self.region {
                        // The exit leaves the arena; the block runs outside it.
                        self.region = region;
                        let outside = self.opened();
                        self.seal_with(End::Goto(outside));
                        self.switch_to(outside);
                    }
                    let _ = span;
                    let opened = match leaving {
                        Some((id, at)) => {
                            let held = self.read_minted(id, "held", at);
                            self.open_reason(held, block.id, block.span)
                        }
                        None => false,
                    };
                    let outer = self.rollback.replace(block.span);
                    self.in_compensation += 1;
                    self.executing.push(index);
                    let lowered = self.lower_block(block);
                    self.executing.pop();
                    self.in_compensation -= 1;
                    self.rollback = outer;
                    lowered?;
                    if opened {
                        self.reasons.pop();
                    }
                }
                Armed::Cut {
                    base,
                    saved,
                    flag,
                    len,
                    mark,
                    at,
                    whole,
                } => {
                    let (run, after) = self.undo_branches(
                        *flag,
                        Some(*mark),
                        *at,
                    );
                    self.switch_to(run);
                    let mut saved = saved.clone();
                    let list = self.lower_place_prepared(
                        base,
                        &mut saved,
                        true,
                        Access::Rollback,
                    )?;
                    let n = self.read_minted(*len, "len", *at);
                    // Rollback analysis depends on the name `cut~` and the arming span.
                    self.method_op(list, "cut~", vec![n], *whole);
                    self.seal_with(End::Goto(after));
                    self.switch_to(after);
                }
                Armed::Back {
                    base,
                    saved,
                    flag,
                    index,
                    old,
                    at,
                    whole,
                    ..
                } => {
                    let (run, after) =
                        self.undo_branches(*flag, None, *at);
                    self.switch_to(run);
                    let mut saved = saved.clone();
                    let map = self.lower_place_prepared(
                        base,
                        &mut saved,
                        true,
                        Access::Rollback,
                    )?;
                    let i = self.read_minted(*index, "index", *at);
                    let o = self.read_minted(*old, "old", *at);
                    // Rollback analysis depends on the name `back~` and the arming span.
                    self.method_op(map, "back~", vec![i, o], *whole);
                    self.seal_with(End::Goto(after));
                    self.switch_to(after);
                }
            }
        }
        self.region = inside;
        Ok(())
    }

    /// Emits rollback branches; without an index checks registration, with one checks
    /// its slot. Returns `(taken, other)` where `taken` is selected when the
    /// action is active.
    pub(super) fn undo_branches(
        &mut self,
        flag: BindingId,
        mark: Option<usize>,
        at: Span,
    ) -> (BlockId, BlockId) {
        let loaded = self.read_minted(flag, ARMED, at);
        let expected = self.fresh();
        self.lay(Instr::Set {
            dest: expected,
            op: Op::Const(mark.unwrap_or(0).to_string()),
            span: at,
        });
        let cond = self.fresh();
        self.lay(Instr::Set {
            dest: cond,
            op: Op::Binary {
                op: if mark.is_some() { BinOp::Eq } else { BinOp::Ne },
                left: loaded,
                right: expected,
            },
            span: at,
        });
        let then = self.opened();
        let other = self.opened();
        self.seal_with(End::Branch { cond, then, other });
        (then, other)
    }

    pub(super) fn write_constant(
        &mut self,
        block: BlockId,
        binding: BindingId,
        name: &str,
        text: &str,
        span: Span,
    ) {
        self.write_constant_typed(block, binding, name, text, span, None);
    }

    pub(super) fn write_constant_typed(
        &mut self,
        block: BlockId,
        binding: BindingId,
        name: &str,
        text: &str,
        span: Span,
        ty_override: Option<&Ty>,
    ) {
        let value = self.fresh();
        let op = if text == "empty" {
            self.empty_op(span)
        } else {
            Op::Const(text.to_string())
        };
        self.push_meta(
            block,
            Instr::Set {
                dest: value,
                op,
                span,
            },
        );
        if let Some(ty) = ty_override {
            self.set_reg_ty(value, ty.clone());
        }
        self.push_meta(
            block,
            Instr::Store {
                binding,
                name: name.to_string(),
                value,
                span,
            },
        );
    }

    pub(super) fn method_op(
        &mut self,
        base: Reg,
        name: &str,
        args: Vec<Reg>,
        at: Span,
    ) -> Reg {
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::MethodCall {
                base,
                name: name.to_string(),
                args,
            },
            span: at,
        });
        dest
    }

    pub(super) fn record_arming(
        &mut self,
        block: BlockId,
        frame: NodeId,
        span: Span,
    ) {
        if let Some(meta) = &mut self.mir_meta {
            meta.arming.push(crate::lower::meta::ArmPoint {
                block,
                frame,
                span,
            });
        }
    }

    fn cut_base(
        &self,
        index: usize,
        at: Span,
    ) -> Result<(Expr, HashMap<u32, BindingId>), Untranslated> {
        match self.armed.get(index) {
            Some(Armed::Cut { base, saved, .. }) => {
                Ok((base.clone(), saved.clone()))
            }
            _ => Err(Untranslated(at)),
        }
    }

    fn back_base(
        &self,
        index: usize,
        at: Span,
    ) -> Result<(Expr, HashMap<u32, BindingId>), Untranslated> {
        match self.armed.get(index) {
            Some(Armed::Back { base, saved, .. }) => {
                Ok((base.clone(), saved.clone()))
            }
            _ => Err(Untranslated(at)),
        }
    }

    fn store_action_saved(
        &mut self,
        index: usize,
        saved: HashMap<u32, BindingId>,
    ) {
        match self.armed.get_mut(index) {
            Some(Armed::Cut { saved: slot, .. })
            | Some(Armed::Back { saved: slot, .. }) => {
                *slot = saved;
            }
            _ => {}
        }
    }

    fn slot_armed_flag(&mut self, slot: &CutSlot, at: Span) -> Reg {
        let loaded = self.read_minted(slot.flag, ARMED, at);
        let expected = self.lay_i64(&slot.mark.to_string(), at);
        let cond = self.fresh();
        self.lay(Instr::Set {
            dest: cond,
            op: Op::Binary {
                op: BinOp::Eq,
                left: loaded,
                right: expected,
            },
            span: at,
        });
        cond
    }

    /// Lowers undoable mutations: `xs.push~(a)` and `m.put~(k, v)`.
    ///
    /// `push~` saves the list length before the first undoable push and truncates on
    /// rollback. `put~` saves the entry slot and swaps out the previous value rather
    /// than copying it, restoring or removing it on rollback in reverse order.
    pub(super) fn undoable_change(
        &mut self,
        e: &Expr,
        at: Span,
        base: &Expr,
        name: &str,
        args: &[Expr],
    ) -> Result<Reg, Untranslated> {
        if name == "push~" {
            let slot = self
                .push_plan
                .get(&e.id)
                .cloned()
                .ok_or(Untranslated(at))?;
            if let Some(frame) = self.frames.last_mut() {
                frame.segment = slot.segment;
            }
            let (_, mut saved) =
                self.cut_base(slot.action_index, at)?;
            if !saved.is_empty() {
                let (already, first) = self.undo_branches(
                    slot.flag,
                    Some(slot.mark),
                    at,
                );
                self.switch_to(first);
                self.lower_place_prepared(
                    base,
                    &mut saved,
                    false,
                    Access::Project,
                )?;
                self.store_action_saved(slot.action_index, saved);
                self.seal_with(End::Goto(already));
                self.switch_to(already);
            }
            let (_, mut replay_saved) =
                self.cut_base(slot.action_index, at)?;
            let list = self.lower_place_prepared(
                base,
                &mut replay_saved,
                true,
                Access::Project,
            )?;
            return self.push_prepared(base, list, args, e.span, |low| {
                low.arm_cut(e, at, base, &slot)
            });
        }
        let slot = self
            .put_plan
            .get(&e.id)
            .cloned()
            .ok_or(Untranslated(at))?;
        let [key, value] = args else {
            return Err(Untranslated(at));
        };
        let (_, mut saved) =
            self.back_base(slot.action_index, at)?;
        let old_ty = slot.old_ty.clone();
        // Capture receiver index values before evaluating key and value,
        // matching `put` and Law 1 left-to-right evaluation.
        self.lower_place_prepared(
            base,
            &mut saved,
            false,
            Access::Project,
        )?;
        let k = self.lowered_as(key, Access::Give)?;
        let v = self.lowered_as(value, Access::Give)?;
        let map = self.lower_place_prepared(
            base,
            &mut saved,
            true,
            Access::Read,
        )?;
        let i = self.method_op(map, "find~", vec![k], at);
        self.lay(Instr::Store {
            binding: slot.index,
            name: "index".to_string(),
            value: i,
            span: at,
        });
        let map = self.lower_place_prepared(
            base,
            &mut saved,
            true,
            Access::Update,
        )?;
        let o = self.method_op(map, "swap~", vec![k, v], at);
        if let Some(ty) = old_ty {
            self.set_reg_ty(o, ty);
        }
        self.lay(Instr::Store {
            binding: slot.old,
            name: "old".to_string(),
            value: o,
            span: at,
        });
        let one = self.lay_i64("1", at);
        self.lay(Instr::Store {
            binding: slot.flag,
            name: ARMED.to_string(),
            value: one,
            span: at,
        });
        if let Some(frame) = self.frames.last()
            && frame.local
            && let Some(key) = frame.key
        {
            let here = self.here();
            self.record_arming(here, key, e.span);
        }
        if let Some(frame) = self.frames.last_mut() {
            frame.segment = slot.segment + 1;
        }
        self.store_action_saved(slot.action_index, saved);
        Ok(i)
    }

    /// Saves the list length and arms the rollback of `push~`, unless an
    /// earlier push of the same slot already did.
    ///
    /// Runs after the arguments are evaluated: what they commit to the list
    /// is not part of this push.
    fn arm_cut(
        &mut self,
        e: &Expr,
        at: Span,
        base: &Expr,
        slot: &CutSlot,
    ) -> Result<(), Untranslated> {
        let (_, mut saved) =
            self.cut_base(slot.action_index, at)?;
        let (already, save) = self.undo_branches(
            slot.flag,
            Some(slot.mark),
            at,
        );
        self.switch_to(save);
        let list = self.lower_place_prepared(
            base,
            &mut saved,
            true,
            Access::Read,
        )?;
        let n = self.method_op(list, "len", vec![], at);
        self.lay(Instr::Store {
            binding: slot.len,
            name: "len".to_string(),
            value: n,
            span: at,
        });
        let mark = self.lay_i64(&slot.mark.to_string(), at);
        self.lay(Instr::Store {
            binding: slot.flag,
            name: ARMED.to_string(),
            value: mark,
            span: at,
        });
        if let Some(frame) = self.frames.last()
            && frame.local
            && let Some(key) = frame.key
        {
            let here = self.here();
            self.record_arming(here, key, e.span);
        }
        let place = self.meta.place_at(e.id).cloned();
        let mut outer = Vec::new();
        if let Some(place) = place {
            let current = self.frames.len().saturating_sub(1);
            for frame in self.frames.iter().take(current) {
                for (ep, seg, tracked, slot) in &frame.slots {
                    if *ep != frame.epoch
                        || *seg != frame.segment
                        || !tracked.overlaps(&place)
                    {
                        continue;
                    }
                    let mut earlier: Vec<(usize, usize, CutSlot)> =
                        frame
                            .slots
                            .iter()
                            .filter(|(other_ep, _, p, _)| {
                                *p == *tracked
                                    && *other_ep < frame.epoch
                            })
                            .map(
                                |(other_ep, other_seg, _, s)| {
                                    (
                                        *other_ep,
                                        *other_seg,
                                        s.clone(),
                                    )
                                },
                            )
                            .collect();
                    earlier.sort_by_key(|(ep, seg, _)| (*ep, *seg));
                    let earlier: Vec<CutSlot> = earlier
                        .into_iter()
                        .map(|(_, _, s)| s)
                        .collect();
                    outer.push((
                        frame.key,
                        frame.local,
                        slot.clone(),
                        earlier,
                    ));
                }
            }
        }
        for (key, local, slot, earlier) in outer {
            if earlier.is_empty() {
                continue;
            }
            let current_armed = self.slot_armed_flag(&slot, at);
            let skip = self.opened();
            let first_check = self.opened();
            self.seal_with(End::Branch {
                cond: current_armed,
                then: skip,
                other: first_check,
            });
            self.switch_to(first_check);
            for prev in earlier.iter().rev() {
                let arm = self.opened();
                let next = self.opened();
                let cond = self.slot_armed_flag(prev, at);
                self.seal_with(End::Branch {
                    cond,
                    then: arm,
                    other: next,
                });
                self.switch_to(arm);
                let (base_outer, saved_prev) =
                    self.cut_base(prev.action_index, at)?;
                let (_, mut cur_saved) =
                    self.cut_base(slot.action_index, at)?;
                for (node, cur_binding) in &cur_saved {
                    if let Some(prev_binding) =
                        saved_prev.get(node)
                    {
                        let v = self.read_minted(
                            *prev_binding,
                            "index",
                            at,
                        );
                        self.lay(Instr::Store {
                            binding: *cur_binding,
                            name: "index".to_string(),
                            value: v,
                            span: at,
                        });
                    }
                }
                let list_outer = self.lower_place_prepared(
                    &base_outer,
                    &mut cur_saved,
                    true,
                    Access::Rollback,
                )?;
                let outer_len = self.method_op(
                    list_outer,
                    "len",
                    Vec::new(),
                    at,
                );
                self.lay(Instr::Store {
                    binding: slot.len,
                    name: "len".to_string(),
                    value: outer_len,
                    span: at,
                });
                let mark = self
                    .lay_i64(&slot.mark.to_string(), at);
                self.lay(Instr::Store {
                    binding: slot.flag,
                    name: ARMED.to_string(),
                    value: mark,
                    span: at,
                });
                if local && let Some(key) = key {
                    let here = self.here();
                    self.record_arming(here, key, e.span);
                }
                self.seal_with(End::Goto(skip));
                self.switch_to(next);
            }
            self.seal_with(End::Goto(skip));
            self.switch_to(skip);
        }
        self.seal_with(End::Goto(already));
        self.switch_to(already);
        Ok(())
    }
}
