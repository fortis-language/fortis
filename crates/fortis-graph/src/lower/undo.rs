use super::*;

impl<'a> Lower<'a> {
    /// Emits armed rollbacks in reverse registration order inside a reason frame so
    /// `{~}` sees the emptiness being returned.
    pub(super) fn run_armed(
        &mut self,
        leaving: Option<(BindingId, Span)>,
    ) -> Result<(), Untranslated> {
        let armed = std::mem::take(&mut self.armed);
        let res = (|| {
            for undo in armed.iter().rev() {
                match undo {
                    Armed::Undo(b) => {
                        let opened = match leaving {
                            Some((id, at)) => {
                                let held = self.read_minted(id,
                                "held", at);
                                self.open_reason(held, b.id, b.span)
                            }
                            None => false,
                        };
                        let outer = self.rollback.replace(b.span);
                        let lowered = self.lower_block(b);
                        self.rollback = outer;
                        lowered?;
                        if opened {
                            self.reasons.pop();
                        }
                    }
                    Armed::Cut { base, flag, len, mark, at, whole } => {
                        let (run, after) = self.undo_branches(
                            *flag, Some(*mark), *at,
                        );
                        self.switch_to(run);
                        let list = self.lowered(base)?;
                        let n = self.read_minted(*len, "len", *at);
                        self.method_op(list, "cut~", vec![n], *whole);
                        self.seal_with(End::Goto(after));
                        self.switch_to(after);
                    }
                    Armed::Back {
                        base,
                        flag,
                        index,
                        old,
                        at,
                        whole,
                    } => {
                        let (run, after) =
                            self.undo_branches(*flag, None, *at);
                        self.switch_to(run);
                        let map = self.lowered(base)?;
                        let i = self.read_minted(*index, "index", *at);
                        let o = self.read_minted(*old, "old", *at);
                        self.method_op(map, "back~", vec![i, o], *whole);
                        self.seal_with(End::Goto(after));
                        self.switch_to(after);
                    }
                }
            }
            Ok(())
        })();
        self.armed = armed;
        res
    }

    /// Emits rollback branches; without an index checks registration, with one checks
    /// its slot.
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

    pub(super) fn undo_slot(&mut self, name: &str, text: &str, at: Span) ->
    BindingId {
        let id = self.minted();
        self.write_constant(BlockId(0), id, name, text, at);
        id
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

    pub(super) fn cut_slots(
        &mut self,
        base: &Expr,
        at: Span,
        whole: Span,
    ) -> (BindingId, BindingId, usize) {
        let mut earlier = None;
        let mut across_undo = false;
        for undo in self.armed.iter().rev() {
            match undo {
                Armed::Undo(_) => across_undo = true,
                Armed::Cut { base: other, flag, len, mark, whole:
                site, .. }
                    if *site == whole
                        || same_place(self.resolution, other, base) =>
                {
                    if *site == whole || !across_undo {
                        return (*flag, *len, *mark);
                    }
                    earlier = Some((*flag, *len));
                    break;
                }
                _ => {}
            }
        }
        let (flag, len) = earlier.unwrap_or_else(|| {
            let flag = self.undo_slot(ARMED, "0", at);
            let len = self.undo_slot("len", "0", at);
            (flag, len)
        });
        let mark = self.armed.len() + 1;
        self.armed.push(Armed::Cut {
            base: base.clone(),
            flag,
            len,
            mark,
            at,
            whole,
        });
        (flag, len, mark)
    }

    /// Prepares loop rollbacks for exits that precede an undoable mutation in text
    /// order but may execute after it on a subsequent iteration.
    pub(super) fn prepare_loop_cuts(&mut self, cond: Option<&Expr>, body:
    &TreeBlock) {
        let mut prepare = |e: &Expr| {
            if let ExprKind::MethodCall { base, name, name_span, .. }
            = &e.kind
                && name == "push~"
            {
                self.cut_slots(base, *name_span, e.span);
            }
        };
        if let Some(cond) = cond {
            loop_walk::expression(cond, &mut prepare);
        }
        loop_walk::statements(&body.statements, &mut prepare);
    }

    pub(super) fn method_op(&mut self, base: Reg, name: &str, args: Vec<Reg>, at:
    Span) -> Reg {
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
            let (flag, len, mark) = self.cut_slots(base, at, e.span);
            let (push, save) = self.undo_branches(flag, None, at);
            self.switch_to(save);
            let list = self.lowered(base)?;
            let n = self.method_op(list, "len", vec![], at);
            self.lay(Instr::Store {
                binding: len,
                name: "len".to_string(),
                value: n,
                span: at,
            });
            self.write_constant(
                self.here(), flag, ARMED, &mark.to_string(), at,
            );
            self.seal_with(End::Goto(push));
            self.switch_to(push);
            let plain = Expr::new(
                ExprKind::MethodCall {
                    base: Box::new(base.clone()),
                    name: "push".to_string(),
                    name_span: at,
                    args: args.to_vec(),
                },
                e.span,
            );
            return self.lowered(&plain);
        }
        let [key, value] = args else {
            return Err(Untranslated(at));
        };
        let old_ty = self.typed.and_then(|tc| {
            tc.meta
                .undo_old
                .get(e.id)
                .map(|t| substituted(t, self.active_bound().unwrap_or(tc.bound)).erased_effects())
        });
        let flag = self.undo_slot(ARMED, "0", at);
        let index = self.undo_slot("index", "0", at);
        let old = self.minted();
        if let Some(ty) = old_ty.clone() {
            self.set_binding_ty(old, ty);
        }
        self.write_constant_typed(
            BlockId(0),
            old,
            "old",
            "empty",
            at,
            old_ty.as_ref(),
        );
        let k = self.lowered_as(key, Access::Give)?;
        let map = self.lowered(base)?;
        let i = self.method_op(map, "find~", vec![k], at);
        self.lay(Instr::Store {
            binding: index,
            name: "index".to_string(),
            value: i,
            span: at,
        });
        let v = self.lowered_as(value, Access::Give)?;
        let map = self.lowered_as(base, Access::Update)?;
        let o = self.method_op(map, "swap~", vec![k, v], at);
        if let Some(ty) = old_ty {
            self.set_reg_ty(o, ty);
        }
        self.lay(Instr::Store {
            binding: old,
            name: "old".to_string(),
            value: o,
            span: at,
        });
        self.write_constant(self.here(), flag, ARMED, "1", at);
        self.armed.push(Armed::Back {
            base: base.clone(),
            flag,
            index,
            old,
            at,
            whole: e.span,
        });
        Ok(i)
    }
}
