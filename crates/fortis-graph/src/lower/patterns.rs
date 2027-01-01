use super::*;

impl<'a> Lower<'a> {
    /// Lowers `match subject { pattern => value, ... }`.
    ///
    /// Arms are tested in order, each in its own block. Place subjects are re-read per
    /// check while computed subjects are parked once. The final arm needs no test
    /// because exhaustiveness was verified by type checking. Pattern bindings receive
    /// variant fields at the start of each arm.
    pub(super) fn match_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        m: &MatchExpr,
    ) -> Result<(), Untranslated> {
        let subject = &m.scrutinee;
        let moved = self.moved_cell_source(subject).filter(|src| {
            self.resolution.is_optional_cell_owner(*src)
        });
        if let Some(src) = moved {
            self.drop_cell_anywhere(src);
        }
        let held = if self.is_place(subject) {
            None
        } else {
            let access = if super::flow::finds(subject) {
                Access::Give
            } else {
                Access::Read
            };
            let value = self.lowered_as(subject, access)?;
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: "match".to_string(),
                value,
                span: subject.span,
            });
            Some(id)
        };
        let saved = self.cell_frames.clone();
        let mut live = Vec::new();
        let after = self.opened();
        let subject_named = self.subject_has_named_faults(subject);
        for (i, arm) in m.arms.iter().enumerate() {
            let run = self.opened();
            let last = i + 1 == m.arms.len();
            let peel = self.layer_test(&arm.pattern);
            let wild = matches!(arm.pattern, Pattern::Wildcard)
                || peel == Some(0);
            let next = if last || wild {
                self.seal_with(End::Goto(run));
                None
            } else if let Some(peel) = peel {
                let next = self.opened();
                if matches!(arm.pattern, Pattern::Absent(_)) {
                    let here = self.again(subject, held, "match")?;
                    if subject_named {
                        let found = self.fresh();
                        self.lay(Instr::Set {
                            dest: found,
                            op: Op::IsFault {
                                value: here,
                                fault: None,
                            },
                            span: arm.span,
                        });
                        self.seal_with(End::Branch {
                            cond: found,
                            then: run,
                            other: next,
                        });
                    } else {
                        let has = self.has_value(here, arm.span);
                        self.seal_with(End::Branch {
                            cond: has,
                            then: next,
                            other: run,
                        });
                    }
                } else {
                    for layer in 0..peel {
                        let here = self.again(subject, held, "match")?;
                        let deep = self.inside_n(here, layer,
                        arm.span);
                        let has = self.has_value(deep, arm.span);
                        let then = if layer + 1 == peel {
                            run
                        } else {
                            self.opened()
                        };
                        self.seal_with(End::Branch {
                            cond: has,
                            then,
                            other: next,
                        });
                        if layer + 1 < peel {
                            self.switch_to(then);
                        }
                    }
                }
                Some(next)
            } else if matches!(arm.pattern, Pattern::Unit(_)) {
                let next = self.opened();
                let here = self.again(subject, held, "match")?;
                let has = self.has_value(here, arm.span);
                self.seal_with(End::Branch {
                    cond: has,
                    then: run,
                    other: next,
                });
                Some(next)
            } else if let Pattern::Fault { id, inner, .. } =
                &arm.pattern
            {
                let next = self.opened();
                let here = self.again(subject, held, "match")?;
                if matches!(**inner, Pattern::Wildcard) {
                    let has = self.has_value(here, arm.span);
                    self.seal_with(End::Branch {
                        cond: has,
                        then: next,
                        other: run,
                    });
                } else {
                    let key = self
                        .fault_key(*id)
                        .ok_or(Untranslated(arm.span))?;
                    let found = self.fresh();
                    self.lay(Instr::Set {
                        dest: found,
                        op: Op::IsFault {
                            value: here,
                            fault: Some(key.clone()),
                        },
                        span: arm.span,
                    });
                    if matches!(**inner, Pattern::Typed { .. }) {
                        self.seal_with(End::Branch {
                            cond: found,
                            then: run,
                            other: next,
                        });
                    } else {
                        let payload_blk = self.opened();
                        self.seal_with(End::Branch {
                            cond: found,
                            then: payload_blk,
                            other: next,
                        });
                        self.switch_to(payload_blk);
                        let here =
                            self.again(subject, held, "match")?;
                        let payload = self.fresh();
                        self.lay(Instr::Set {
                            dest: payload,
                            op: Op::FaultPart {
                                value: here,
                                fault: key,
                            },
                            span: arm.span,
                        });
                        self.test_pattern(
                            payload,
                            inner,
                            run,
                            next,
                            arm.span,
                        )?;
                    }
                }
                Some(next)
            } else {
                let here = self.again(subject, held, "match")?;
                let next = self.opened();
                self.test_pattern(here, &arm.pattern, run, next,
                arm.span)?;
                Some(next)
            };
            self.switch_to(run);
            if self.mir_meta.is_some() {
                let value = self.again(subject, held, "match")?;
                self.place_use(value, Access::Give, subject.span);
            }
            self.cell_frames = saved.clone();
            self.cell_frames.push(Vec::new());
            if moved.is_some()
                && matches!(arm.pattern, Pattern::Wildcard)
            {
                let id = self.minted();
                let here = self.again(subject, held, "match")?;
                self.lay(Instr::Store {
                    binding: id,
                    name: "match".to_string(),
                    value: here,
                    span: subject.span,
                });
                let decl = self.here();
                if let Some(frame) = self.cell_frames.last_mut() {
                    frame.push(CellOwner {
                        binding: id,
                        name: "match".to_string(),
                        span: subject.span,
                        optional: true,
                        decl,
                        alive: None,
                    });
                }
            }
            let shown = self.meta.shows_reason(arm.id);
            if shown {
                let here = self.again(subject, held, "match")?;
                let peel = match &arm.pattern {
                    Pattern::Typed { .. } => {
                        self.layer_test(&arm.pattern).unwrap_or(0)
                    }
                    _ => 0,
                };
                let deep = self.inside_n(here, peel, subject.span);
                if self.open_reason(deep, arm.id, arm.span)
                    && let Some(&id) = self.reasons.last()
                {
                    self.arm_reasons.insert(arm.id, id);
                }
            }
            let scrut_borrowed = self.mir_meta.is_some() && self.is_expr_borrowed_mut(subject);
            if let Pattern::Typed {
                name, name_span, ..
            } = &arm.pattern
            {
                let id = self
                    .resolution
                    .declared_at(*name_span, name)
                    .ok_or(Untranslated(*name_span))?;
                let peel = self.layer_test(&arm.pattern).unwrap_or(0);
                let here = self.again(subject, held, "match")?;
                let deep = self.inside_n(here, peel, *name_span);
                self.lay_store_as(
                    StoreRole::Bind { inherits: scrut_borrowed },
                    Instr::Store {
                        binding: id,
                        name: name.clone(),
                        value: deep,
                        span: *name_span,
                    },
                );
                self.register_cell(id, name, *name_span, None);
            }
            if let Pattern::Fault { id: pid, inner, .. } =
                &arm.pattern
            {
                match &**inner {
                    Pattern::Typed {
                        name, name_span, ..
                    } => {
                        let key = self
                            .fault_key(*pid)
                            .ok_or(Untranslated(arm.span))?;
                        let here = self.again(
                            subject,
                            held,
                            "match",
                        )?;
                        let part = self.fresh();
                        self.lay(Instr::Set {
                            dest: part,
                            op: Op::FaultPart {
                                value: here,
                                fault: key,
                            },
                            span: *name_span,
                        });
                        let id = self
                            .resolution
                            .declared_at(*name_span, name)
                            .ok_or(Untranslated(*name_span))?;
                        self.lay_store_as(
                            StoreRole::Bind {
                                inherits: scrut_borrowed,
                            },
                            Instr::Store {
                                binding: id,
                                name: name.clone(),
                                value: part,
                                span: *name_span,
                            },
                        );
                        self.register_cell(
                            id,
                            name,
                            *name_span,
                            None,
                        );
                    }
                    Pattern::Wildcard => {}
                    _ => {
                        let key = self
                            .fault_key(*pid)
                            .ok_or(Untranslated(arm.span))?;
                        let here = self.again(
                            subject,
                            held,
                            "match",
                        )?;
                        let part = self.fresh();
                        self.lay(Instr::Set {
                            dest: part,
                            op: Op::FaultPart {
                                value: here,
                                fault: key,
                            },
                            span: arm.span,
                        });
                        if !inner.bindings().is_empty() {
                            self.bind_pattern_with(
                                part,
                                inner,
                                scrut_borrowed,
                            )?;
                        }
                    }
                }
            }
            if !matches!(
                arm.pattern,
                Pattern::Typed { .. } | Pattern::Fault { .. }
            ) && !arm.pattern.bindings().is_empty()
            {
                let here = self.again(subject, held, "match")?;
                self.bind_pattern_with(here, &arm.pattern, scrut_borrowed)?;
            }
            match (target, &arm.value.kind) {
                (Some((id, name, span)), _) => {
                    self.lower_into(id, name, span, &arm.value)?
                }
                (None, ExprKind::Block(b)) => self.block_into(None,
                b)?,
                (None, _) => {
                    self.lowered_as(&arm.value, Access::Give)?;
                }
            }
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            self.cell_frames.pop();
            if !self.is_closed() {
                live.push((self.here(), self.cell_frames.clone()));
            }
            if shown {
                self.reasons.pop();
            }
            self.seal_with(End::Goto(after));
            match next {
                Some(next) => self.switch_to(next),
                None => break,
            }
        }
        self.cell_frames = self.merge_cell_frames(&live, &saved);
        self.switch_to(after);
        Ok(())
    }

    /// Lowers a transactional `match { b } { ... }`.
    ///
    /// The first block runs in its own rollback frame with a dynamic entry
    /// block; success and failure enter arm dispatch through separate blocks.
    pub(super) fn match_block_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        whole: &Expr,
        m: &MatchExpr,
        b: &TreeBlock,
    ) -> Result<(), Untranslated> {
        let subject_expr = &m.scrutinee;
        let subject_ty = self
            .expr_type(subject_expr)
            .ok_or(Untranslated(whole.span))?;
        let never = self.meta.never_succeeds(b.id);
        let ok_entry = if never { None } else { Some(self.opened()) };
        let fail_entry = self.opened();
        let entry = self.opened();
        let body_entry = self.opened();
        self.seal_with(End::Goto(entry));
        self.switch_to(entry);
        self.seal_with(End::Goto(body_entry));
        self.switch_to(body_entry);
        let armed_from = self.armed.len();
        let parent_bases = self
            .frames
            .last()
            .map(|f| f.bases.clone())
            .unwrap_or_default();
        let plan = self.plan_frame(
            &b.statements,
            &parent_bases,
            Some(b.span),
        );
        let armed_end = self.armed.len();
        let subject = self.minted();
        self.set_binding_ty(subject, subject_ty.clone());
        let saved_cells = self.cell_frames.clone();
        let walks = self.walks.len();
        let cells = self.cell_frames.len();
        self.frames.push(Frame {
            key: Some(b.id),
            local: true,
            armed_from,
            armed_end,
            subject: Some(subject),
            subject_ty: Some(subject_ty.clone()),
            walks,
            cells,
            epoch: 0,
            segment: 0,
            slots: plan.slots,
            bases: plan.bases,
            live: Vec::new(),
            ok: ok_entry,
            fail: Some(fail_entry),
        });
        if let Some(meta) = &mut self.mir_meta {
            meta.frame_entries.insert(b.id, entry);
        }
        self.cell_frames.push(Vec::new());
        let saved_compensation = self.in_compensation;
        self.in_compensation = 0;
        let res = (|| -> Result<(), Untranslated> {
            let (rest, tail) = match b.statements.split_last() {
                Some((Stmt::Expr(e), rest)) if b.tail => {
                    (rest, Some(e))
                }
                _ => (&b.statements[..], None),
            };
            for st in rest {
                self.lower_stmt(st)?;
            }
            if self.is_closed() {
                // Every path has left: neither the tail nor success is reached.
            } else if let Some(tail) = tail {
                let tail_ty = self.expr_type(tail);
                if never {
                    self.lowered_as(tail, Access::Give)?;
                } else if let Some(Ty::Optional(inner, _)) = tail_ty {
                    let temp = self.minted();
                    self.set_binding_ty(temp, (*inner).clone());
                    self.try_into(
                        (temp, "value", tail.span),
                        tail.span,
                        tail,
                        None,
                    )?;
                    let got =
                        self.read_minted(temp, "value", tail.span);
                    self.local_success_edge(got, tail.span)?;
                } else {
                    let value =
                        self.lowered_as(tail, Access::Give)?;
                    self.local_success_edge(value, tail.span)?;
                }
            } else if !never {
                let unit = self.fresh();
                self.lay(Instr::Set {
                    dest: unit,
                    op: Op::Const("unit".to_string()),
                    span: b.span,
                });
                self.set_reg_ty(unit, Ty::Unit);
                self.local_success_edge(unit, b.span)?;
            }
            Ok(())
        })();
        self.in_compensation = saved_compensation;
        self.emit_frame_init(entry, armed_from, armed_end);
        self.cell_frames.pop();
        let frame = self
            .frames
            .pop()
            .expect("frame pushed above");
        self.armed.truncate(armed_from);
        self.active_undo.retain(|i, _| *i < armed_from);
        self.cell_frames = self.merge_cell_frames(
            &frame.live,
            &saved_cells,
        );
        res?;
        self.match_block_arms(
            target,
            m,
            subject_expr,
            Some(subject),
            ok_entry,
            Some(fail_entry),
        )
    }

    /// Tests and lowers the arms of a transactional match from separate
    /// success and failure entry blocks.
    fn match_block_arms(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        m: &MatchExpr,
        subject: &Expr,
        held: Option<BindingId>,
        start_ok: Option<BlockId>,
        start_fail: Option<BlockId>,
    ) -> Result<(), Untranslated> {
        let saved = self.cell_frames.clone();
        let mut live = Vec::new();
        let after = self.opened();
        let subject_named = self.subject_has_named_faults(subject);
        let mut cur_ok = start_ok;
        let mut cur_fail = start_fail;
        for (i, arm) in m.arms.iter().enumerate() {
            let run = self.opened();
            let last = i + 1 == m.arms.len();
            let mut next_ok = cur_ok;
            let mut next_fail = cur_fail;
            if let Some(block) = cur_ok {
                self.switch_to(block);
                match &arm.pattern {
                    Pattern::Wildcard | Pattern::Bind { .. } => {
                        self.seal_with(End::Goto(run));
                        next_ok = None;
                    }
                    Pattern::Typed { .. } => {
                        let peel =
                            self.layer_test(&arm.pattern).unwrap_or(1);
                        if last || peel <= 1 {
                            self.seal_with(End::Goto(run));
                            next_ok = None;
                        } else {
                            let next = self.opened();
                            for layer in 1..peel {
                                let here = self.again(
                                    subject,
                                    held,
                                    "match",
                                )?;
                                let deep = self.inside_n(
                                    here,
                                    layer,
                                    arm.span,
                                );
                                let has =
                                    self.has_value(deep, arm.span);
                                let then = if layer + 1 == peel {
                                    run
                                } else {
                                    self.opened()
                                };
                                self.seal_with(End::Branch {
                                    cond: has,
                                    then,
                                    other: next,
                                });
                                if layer + 1 < peel {
                                    self.switch_to(then);
                                }
                            }
                            next_ok = Some(next);
                        }
                    }
                    Pattern::Unit(_) => {
                        self.seal_with(End::Goto(run));
                        next_ok = None;
                    }
                    Pattern::Absent(_) | Pattern::Fault { .. } => {}
                    _ => {}
                }
            }
            if let Some(block) = cur_fail {
                self.switch_to(block);
                match &arm.pattern {
                    Pattern::Wildcard | Pattern::Bind { .. } => {
                        self.seal_with(End::Goto(run));
                        next_fail = None;
                    }
                    Pattern::Typed { .. } | Pattern::Unit(_) => {}
                    Pattern::Absent(_) => {
                        if last || !subject_named {
                            self.seal_with(End::Goto(run));
                            next_fail = None;
                        } else {
                            let next = self.opened();
                            let here =
                                self.again(subject, held, "match")?;
                            let found = self.fresh();
                            self.lay(Instr::Set {
                                dest: found,
                                op: Op::IsFault {
                                    value: here,
                                    fault: None,
                                },
                                span: arm.span,
                            });
                            self.seal_with(End::Branch {
                                cond: found,
                                then: run,
                                other: next,
                            });
                            next_fail = Some(next);
                        }
                    }
                    Pattern::Fault { id, inner, .. } => {
                        if last
                            || matches!(**inner, Pattern::Wildcard)
                        {
                            self.seal_with(End::Goto(run));
                            next_fail = None;
                        } else {
                            let key = self
                                .fault_key(*id)
                                .ok_or(Untranslated(arm.span))?;
                            let next = self.opened();
                            let here =
                                self.again(subject, held, "match")?;
                            let found = self.fresh();
                            self.lay(Instr::Set {
                                dest: found,
                                op: Op::IsFault {
                                    value: here,
                                    fault: Some(key.clone()),
                                },
                                span: arm.span,
                            });
                            if matches!(
                                **inner,
                                Pattern::Typed { .. }
                            ) {
                                self.seal_with(End::Branch {
                                    cond: found,
                                    then: run,
                                    other: next,
                                });
                            } else {
                                let payload = self.opened();
                                self.seal_with(End::Branch {
                                    cond: found,
                                    then: payload,
                                    other: next,
                                });
                                self.switch_to(payload);
                                let here = self.again(
                                    subject,
                                    held,
                                    "match",
                                )?;
                                let part = self.fresh();
                                self.lay(Instr::Set {
                                    dest: part,
                                    op: Op::FaultPart {
                                        value: here,
                                        fault: key,
                                    },
                                    span: arm.span,
                                });
                                self.test_pattern(
                                    part,
                                    inner,
                                    run,
                                    next,
                                    arm.span,
                                )?;
                            }
                            next_fail = Some(next);
                        }
                    }
                    _ => {}
                }
            }
            cur_ok = next_ok;
            cur_fail = next_fail;
            self.switch_to(run);
            // The transactional block already gave or took its tail
            // value when producing the subject; giving it again would
            // move the source place twice.
            self.cell_frames = saved.clone();
            self.cell_frames.push(Vec::new());
            let shown = self.meta.shows_reason(arm.id);
            if shown {
                let here = self.again(subject, held, "match")?;
                let peel = match &arm.pattern {
                    Pattern::Typed { .. } => {
                        self.layer_test(&arm.pattern).unwrap_or(0)
                    }
                    _ => 0,
                };
                let deep = self.inside_n(here, peel, subject.span);
                if self.open_reason(deep, arm.id, arm.span)
                    && let Some(&id) = self.reasons.last()
                {
                    self.arm_reasons.insert(arm.id, id);
                }
            }
            let scrut_borrowed = self.mir_meta.is_some()
                && self.is_expr_borrowed_mut(subject);
            if let Pattern::Typed {
                name, name_span, ..
            } = &arm.pattern
            {
                let id = self
                    .resolution
                    .declared_at(*name_span, name)
                    .ok_or(Untranslated(*name_span))?;
                let peel = self.layer_test(&arm.pattern).unwrap_or(0);
                let here = self.again(subject, held, "match")?;
                let deep = self.inside_n(here, peel, *name_span);
                self.lay_store_as(
                    StoreRole::Bind { inherits: scrut_borrowed },
                    Instr::Store {
                        binding: id,
                        name: name.clone(),
                        value: deep,
                        span: *name_span,
                    },
                );
                self.register_cell(id, name, *name_span, None);
            }
            if let Pattern::Fault { id: pid, inner, .. } =
                &arm.pattern
            {
                match &**inner {
                    Pattern::Typed {
                        name, name_span, ..
                    } => {
                        let key = self
                            .fault_key(*pid)
                            .ok_or(Untranslated(arm.span))?;
                        let here = self.again(
                            subject,
                            held,
                            "match",
                        )?;
                        let part = self.fresh();
                        self.lay(Instr::Set {
                            dest: part,
                            op: Op::FaultPart {
                                value: here,
                                fault: key,
                            },
                            span: *name_span,
                        });
                        let id = self
                            .resolution
                            .declared_at(*name_span, name)
                            .ok_or(Untranslated(*name_span))?;
                        self.lay_store_as(
                            StoreRole::Bind {
                                inherits: scrut_borrowed,
                            },
                            Instr::Store {
                                binding: id,
                                name: name.clone(),
                                value: part,
                                span: *name_span,
                            },
                        );
                        self.register_cell(
                            id,
                            name,
                            *name_span,
                            None,
                        );
                    }
                    Pattern::Wildcard => {}
                    _ => {
                        let key = self
                            .fault_key(*pid)
                            .ok_or(Untranslated(arm.span))?;
                        let here = self.again(
                            subject,
                            held,
                            "match",
                        )?;
                        let part = self.fresh();
                        self.lay(Instr::Set {
                            dest: part,
                            op: Op::FaultPart {
                                value: here,
                                fault: key,
                            },
                            span: arm.span,
                        });
                        if !inner.bindings().is_empty() {
                            self.bind_pattern_with(
                                part,
                                inner,
                                scrut_borrowed,
                            )?;
                        }
                    }
                }
            }
            if !matches!(
                arm.pattern,
                Pattern::Typed { .. } | Pattern::Fault { .. }
            ) && !arm.pattern.bindings().is_empty()
            {
                let here = self.again(subject, held, "match")?;
                self.bind_pattern_with(here, &arm.pattern, scrut_borrowed)?;
            }
            match (target, &arm.value.kind) {
                (Some((id, name, span)), _) => {
                    self.lower_into(id, name, span, &arm.value)?
                }
                (None, ExprKind::Block(b)) => self.block_into(None, b)?,
                (None, _) => {
                    self.lowered_as(&arm.value, Access::Give)?;
                }
            }
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            self.cell_frames.pop();
            if !self.is_closed() {
                live.push((self.here(), self.cell_frames.clone()));
            }
            if shown {
                self.reasons.pop();
            }
            self.seal_with(End::Goto(after));
        }
        for leftover in [cur_ok, cur_fail].into_iter().flatten() {
            self.switch_to(leftover);
            self.seal_with(End::Goto(after));
        }
        self.cell_frames = self.merge_cell_frames(&live, &saved);
        self.switch_to(after);
        Ok(())
    }

    /// Opens a reason frame when `frame` references `{~}`, parking the empty value in
    /// a non-owning synthetic binding whose span encodes the reason type. Returns
    /// whether a frame was opened.
    pub(super) fn open_reason(
        &mut self,
        held: Reg,
        frame_id: fortis_tree::NodeId,
        frame: Span,
    ) -> bool {
        if !self.meta.shows_reason(frame_id) {
            return false;
        }
        let id = self.minted();
        self.lay(Instr::Store {
            binding: id,
            name: PARKED.to_string(),
            value: held,
            span: Span::new(frame.file, frame.start, frame.start),
        });
        self.reasons.push(id);
        true
    }

    /// Lowers `x.or_stop(message)` with a dynamically built message.
    ///
    /// If present, stores the value without building the message. If empty, opens a
    /// reason frame so `{~}` can read the emptiness, builds the message, and traps.
    pub(super) fn stop_into(
        &mut self,
        (binding, name, span): (BindingId, &str, Span),
        whole: &Expr,
        base: &Expr,
        args: &[Expr],
        test: Option<Ty>,
    ) -> Result<(), Untranslated> {
        let [message] = args else {
            return Err(Untranslated(whole.span));
        };
        let held = self.lower_query_base(base, test)?;
        let frame = self.open_reason(held, message.id, message.span);
        let parked = self.minted();
        self.lay(Instr::Store {
            binding: parked,
            name: PARKED.to_string(),
            value: held,
            span: base.span,
        });
        let inside = self.fresh();
        self.lay(Instr::Set {
            dest: inside,
            op: Op::Inside(held),
            span,
        });
        let got = self.wrap_for_binding(inside, binding, span);
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: got,
            span,
        });
        self.stepped(binding, got, Layer::Produced, whole.span);
        let has = self.has_value(held, base.span);
        let stop = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: after,
            other: stop,
        });
        self.switch_to(stop);
        let said = self.lowered(message)?;
        let again = self.read_minted(parked, PARKED, base.span);
        let stopped = self.fresh();
        self.lay(Instr::Set {
            dest: stopped,
            op: Op::MethodCall {
                base: again,
                name: "or_stop".to_string(),
                args: vec![said],
            },
            span: whole.span,
        });
        let stored = self.wrap_for_binding(stopped, binding, span);
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: stored,
            span,
        });
        if frame {
            self.reasons.pop();
        }
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    /// Lowers a call to a function with `requires` preconditions.
    ///
    /// Arguments are evaluated in order into temporary bindings, each clause
    /// becomes an `Op::Require` check at the call site, and the callee is
    /// invoked only after all clauses pass.
    pub(super) fn guarded_into(
        &mut self,
        (binding, name, span): (BindingId, &str, Span),
        call: &Expr,
        callee: &str,
        args: &[Expr],
    ) -> Result<(), Untranslated> {
        let at = call.span;
        let entry = self
            .resolution
            .entry(callee)
            .ok_or(Untranslated(at))?
            .clone();
        let held = if self.mir_meta.is_some() {
            self.call_args(args, callee)?
        } else {
            let mut held = Vec::new();
            for a in args {
                held.push(self.lowered(a)?);
            }
            held
        };
        let mut places = Vec::new();
        let mut map = HashMap::new();
        let given = entry.params.iter().zip(held.iter().zip(args));
        for ((param, param_span), (value, arg)) in given {
            let id = self.minted();
            let quiet = Span::new(arg.span.file, arg.span.start,
            arg.span.start);
            self.lay(Instr::Store {
                binding: id,
                name: param.clone(),
                value: *value,
                span: quiet,
            });
            let declared = self
                .resolution
                .declared_at(*param_span, param)
                .ok_or(Untranslated(*param_span))?;
            map.insert(declared, id);
            places.push((id, param.clone(), quiet));
        }
        let outer = std::mem::replace(&mut self.params_at_call, map);
        let local = self.active_bound().and_then(|bound| self.meta.call_bound(call.id, bound));
        let outer_bound = local.map(|bound| self.condition_bound.replace(bound));
        self.in_condition.push(call.id);
        for c in &entry.conditions {
            let start = (self.here(), self.blocks[self.at].instrs.len());
            let ok = self.lowered(c);
            let ok = match ok {
                Ok(r) => r,
                Err(e) => {
                    self.in_condition.pop();
                    if let Some(outer_bound) = outer_bound {
                        self.condition_bound = outer_bound;
                    }
                    self.params_at_call = outer;
                    return Err(e);
                }
            };
            let end = (self.here(), self.blocks[self.at].instrs.len());
            if let Some(requires) = &mut self.requires {
                requires.push(RequiresClause {
                    start,
                    end,
                    calls: self.in_condition.clone(),
                });
            }
            let checked = self.fresh();
            self.lay(Instr::Set {
                dest: checked,
                op: Op::Require(ok),
                span: at,
            });
        }
        self.in_condition.pop();
        if let Some(outer_bound) = outer_bound {
            self.condition_bound = outer_bound;
        }
        self.params_at_call = outer;
        let mut passed = Vec::new();
        for (id, param, quiet) in &places {
            passed.push(self.read_minted(*id, param, *quiet));
        }
        let answer = self.fresh();
        self.lay(Instr::Set {
            dest: answer,
            op: Op::Call {
                callee: callee.to_string(),
                args: passed,
            },
            span: at,
        });
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: answer,
            span,
        });
        Ok(())
    }

    /// Reports whether the typed subject of a match carries named faults.
    fn subject_has_named_faults(&self, subject: &Expr) -> bool {
        let ty = self
            .meta
            .types
            .get(subject.id)
            .cloned()
            .or_else(|| self.ty_at(subject.span));
        let Some(ty) = ty else {
            return false;
        };
        let ty = match self.active_bound() {
            Some(bound) => substituted(&ty, bound),
            None => ty,
        };
        matches!(ty.behind(), Ty::Optional(_, faults) if faults.has_named())
    }

    /// Returns the type key of the fault atom a `Pattern::Fault` matches.
    fn fault_key(&self, id: fortis_tree::NodeId) -> Option<String> {
        let atom = self.meta.fault_atom(id)?;
        let atom = match self.active_bound() {
            Some(bound) => substituted(atom, bound),
            None => atom.clone(),
        };
        Some(atom.key())
    }

    /// Returns how many outer `~` layers a layered pattern peels (`~` or `v as T`).
    ///
    /// The type checker records the layer delta; returns `None` for non-layered
    /// patterns.
    pub(super) fn layer_test(&self, pattern: &Pattern) -> Option<usize> {
        match pattern {
            Pattern::Absent(_) => Some(1),
            Pattern::Typed { id, .. } => self.meta.peel_at(*id),
            _ => None,
        }
    }

    /// Unwraps `n` nested `~` layers by emitting `n` `Op::Inside` instructions.
    pub(super) fn inside_n(&mut self, from: Reg, n: usize, at: Span) -> Reg {
        let mut here = from;
        for _ in 0..n {
            let inside = self.fresh();
            self.lay(Instr::Set {
                dest: inside,
                op: Op::Inside(here),
                span: at,
            });
            here = inside;
        }
        here
    }

    /// Tests whether a value matches a pattern in a `match` arm or search rule.
    pub(super) fn test_pattern(
        &mut self,
        subject: Reg,
        pattern: &Pattern,
        hit: BlockId,
        miss: BlockId,
        at: Span,
    ) -> Result<(), Untranslated> {
        match pattern {
            Pattern::Wildcard | Pattern::Bind { .. } => {
                self.seal_with(End::Goto(hit));
                Ok(())
            }
            Pattern::Range { start, end, span, .. } => {
                let end = end.as_deref();
                let kept = (forks(start, &self.meta)
                    || end.is_some_and(|e| forks(e, &self.meta)))
                    .then(|| {
                        let id = self.minted();
                        self.lay(Instr::Store {
                            binding: id,
                            name: PARKED.to_string(),
                            value: subject,
                            span: start.span,
                        });
                        id
                    });
                let (s, e) = if let Some(end) = end {
                    let bounds = self.operands(&[start, end])?;
                    (bounds[0], Some(bounds[1]))
                } else {
                    (self.lowered(start)?, None)
                };
                let subject = match kept {
                    Some(id) => self.read_minted(id, PARKED,
                    start.span),
                    None => subject,
                };
                let ge = self.fresh();
                self.lay(Instr::Set {
                    dest: ge,
                    op: Op::Binary {
                        op: BinOp::Ge,
                        left: subject,
                        right: s,
                    },
                    span: *span,
                });
                let cond = if let Some(e) = e {
                    let upper = self.opened();
                    self.seal_with(End::Branch {
                        cond: ge,
                        then: upper,
                        other: miss,
                    });
                    self.switch_to(upper);
                    let lt = self.fresh();
                    self.lay(Instr::Set {
                        dest: lt,
                        op: Op::Binary {
                            op: BinOp::Lt,
                            left: subject,
                            right: e,
                        },
                        span: *span,
                    });
                    lt
                } else {
                    ge
                };
                self.seal_with(End::Branch {
                    cond,
                    then: hit,
                    other: miss,
                });
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                let checks: Vec<_> = fields
                    .iter()
                    .filter(|f| !deep_irrefutable(&f.pattern))
                    .collect();
                if checks.is_empty() {
                    self.seal_with(End::Goto(hit));
                    return Ok(());
                }
                for (i, f) in checks.iter().enumerate() {
                    let part = self.fresh();
                    self.lay(Instr::Set {
                        dest: part,
                        op: Op::Field {
                            base: subject,
                            name: f.name.clone(),
                        },
                        span: f.name_span,
                    });
                    let last = i + 1 == checks.len();
                    let next_hit = if last { hit } else {
                    self.opened() };
                    self.test_pattern(
                        part,
                        &f.pattern,
                        next_hit,
                        miss,
                        f.name_span,
                    )?;
                    if !last {
                        self.switch_to(next_hit);
                    }
                }
                Ok(())
            }
            Pattern::VariantWith {
                id,
                base,
                variant,
                variant_span,
                args,
            } => {
                let variant_name = self.variant_name(base, variant)?;
                let is_var = self.fresh();
                self.lay(Instr::Set {
                    dest: is_var,
                    op: Op::Is {
                        value: subject,
                        variant: variant_name,
                    },
                    span: at,
                });
                let checks: Vec<(usize, &Pattern)> = args
                    .iter()
                    .enumerate()
                    .filter(|(_, a)| !deep_irrefutable(a))
                    .collect();
                if checks.is_empty() {
                    self.seal_with(End::Branch {
                        cond: is_var,
                        then: hit,
                        other: miss,
                    });
                    return Ok(());
                }
                let field_names = self
                    .meta
                    .variant_fields(*id)
                    .ok_or(Untranslated(*variant_span))?
                    .to_vec();
                let payload_blk = self.opened();
                self.seal_with(End::Branch {
                    cond: is_var,
                    then: payload_blk,
                    other: miss,
                });
                self.switch_to(payload_blk);
                for (k, (idx, arg)) in checks.iter().enumerate() {
                    let fname = field_names
                        .get(*idx)
                        .ok_or(Untranslated(*variant_span))?;
                    let part = self.fresh();
                    let fspan =
                    pattern_span(arg).unwrap_or(*variant_span);
                    self.lay(Instr::Set {
                        dest: part,
                        op: Op::Field {
                            base: subject,
                            name: format!("{variant}.{fname}"),
                        },
                        span: fspan,
                    });
                    let last = k + 1 == checks.len();
                    let next_hit = if last { hit } else {
                    self.opened() };
                    self.test_pattern(part, arg, next_hit, miss,
                    fspan)?;
                    if !last {
                        self.switch_to(next_hit);
                    }
                }
                Ok(())
            }
            Pattern::Literal(v) => {
                let op = match &v.kind {
                    ExprKind::Member { base, name, .. }
                        if self.resolution.use_at(base.span).is_none()
                        =>
                    {
                        Op::Is {
                            value: subject,
                            variant: self.variant_name(base, name)?,
                        }
                    }
                    _ => Op::Binary {
                        op: BinOp::Eq,
                        left: subject,
                        right: self.lowered(v)?,
                    },
                };
                let cond = self.fresh();
                self.lay(Instr::Set {
                    dest: cond,
                    op,
                    span: at,
                });
                self.seal_with(End::Branch {
                    cond,
                    then: hit,
                    other: miss,
                });
                Ok(())
            }
            Pattern::Absent(_)
            | Pattern::Typed { .. }
            | Pattern::Unit(_)
            | Pattern::Fault { .. } => Err(Untranslated(at)),
        }
    }

    pub(super) fn bind_pattern(
        &mut self,
        subject: Reg,
        pattern: &Pattern,
    ) -> Result<(), Untranslated> {
        self.bind_pattern_with(subject, pattern, false)
    }

    pub(super) fn bind_pattern_with(
        &mut self,
        subject: Reg,
        pattern: &Pattern,
        inherits: bool,
    ) -> Result<(), Untranslated> {
        match pattern {
            Pattern::Bind { name, span, .. } => {
                let id = self
                    .resolution
                    .declared_at(*span, name)
                    .ok_or(Untranslated(*span))?;
                self.lay_store_as(
                    StoreRole::Bind { inherits },
                    Instr::Store {
                        binding: id,
                        name: name.clone(),
                        value: subject,
                        span: *span,
                    },
                );
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    if f.pattern.bindings().is_empty() {
                        continue;
                    }
                    let part = self.fresh();
                    let fspan = pattern_span(&f.pattern)
                        .unwrap_or(f.name_span);
                    self.lay(Instr::Set {
                        dest: part,
                        op: Op::Field {
                            base: subject,
                            name: f.name.clone(),
                        },
                        span: fspan,
                    });
                    self.bind_pattern_with(part, &f.pattern, inherits)?;
                }
                Ok(())
            }
            Pattern::VariantWith {
                id,
                variant,
                variant_span,
                args,
                ..
            } => {
                let field_names = self
                    .meta
                    .variant_fields(*id)
                    .ok_or(Untranslated(*variant_span))?
                    .to_vec();
                for (arg, fname) in
                args.iter().zip(field_names.iter()) {
                    if arg.bindings().is_empty() {
                        continue;
                    }
                    let part = self.fresh();
                    let fspan =
                        pattern_span(arg).unwrap_or(*variant_span);
                    self.lay(Instr::Set {
                        dest: part,
                        op: Op::Field {
                            base: subject,
                            name: format!("{variant}.{fname}"),
                        },
                        span: fspan,
                    });
                    self.bind_pattern_with(part, arg, inherits)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}
