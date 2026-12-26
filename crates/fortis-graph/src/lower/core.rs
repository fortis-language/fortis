use super::*;

impl<'a> Lower<'a> {
    pub(super) fn new(
        resolution: &'a Resolution,
        mut_ref: &'a dyn Fn(Span) -> bool,
        base: &str,
        binding: Option<BindingId>,
    ) -> Lower<'a> {
        let mut lifted = HashMap::new();
        if let Some(binding) = binding {
            lifted.insert(binding, base.to_string());
        }
        Lower {
            resolution,
            mut_ref,
            typed: None,
            site_by_span: HashMap::new(),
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
        }
    }

    pub(super) fn create_expr_span(e: &Expr) -> Option<Span> {
        match &e.kind {
            ExprKind::Create { .. } => Some(e.span),
            ExprKind::MethodCall { base, name, .. } if name == "or_stop" => {
                Self::create_expr_span(base)
            }
            ExprKind::OrReturn { base } => Self::create_expr_span(base),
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
            ExprKind::OrReturn { base } => self.moved_cell_source(base),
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
        self.decls.push((name.clone(), f.clone(), captures));
        name
    }

    pub(super) fn call_value(
        &mut self,
        callee: &Expr,
        args: &[Expr],
    ) -> Result<Op, Untranslated> {
        let mut all = vec![callee];
        all.extend(args);
        let mut values = self.operands(&all)?.into_iter();
        Ok(Op::CallValue {
            callee: values.next().expect("callee operand"),
            args: values.collect(),
        })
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
                let ty = fortis_check::substituted(ty, typed.bound).erased_effects();
                self.binding_types.insert(*id, ty.clone());
                (*id, name.clone(), ty)
            })
            .collect();
        self.result = typed
            .result
            .map(|ty| fortis_check::substituted(ty, typed.bound).erased_effects());
        self.site_by_span.clear();
        for (idx, site) in typed.checked.sites.entries().iter().enumerate() {
            self.site_by_span.entry(site.at).or_insert(idx as u32);
        }
    }

    pub(super) fn set_reg_ty(&mut self, reg: Reg, ty: fortis_check::Ty) {
        if self.typed.is_none() {
            return;
        }
        let slot = reg.0 as usize;
        if self.reg_types.len() <= slot {
            self.reg_types.resize(slot + 1, None);
        }
        self.reg_types[slot] = Some(ty.erased_effects());
    }

    pub(super) fn set_binding_ty(&mut self, binding: BindingId, ty: fortis_check::Ty) {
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
        self.set_reg_ty(dest, fortis_check::Ty::Int(fortis_check::IntWidth::signed(64)));
        dest
    }

    pub(super) fn carry_empty_for_binding(
        &mut self,
        held: Reg,
        binding: BindingId,
        span: Span,
    ) -> Reg {
        let Some(target_ty) = self.binding_types.get(&binding).cloned() else {
            return held;
        };
        let cur = self.reg_types.get(held.0 as usize).and_then(Option::as_ref);
        if cur == Some(&target_ty) {
            return held;
        }
        let carried = self.method_op(held, "leave~", vec![], span);
        self.set_reg_ty(carried, target_ty);
        carried
    }

    pub(super) fn site_at(&self, span: Span) -> u32 {
        self.site_by_span
            .get(&(span.file, span.start, span.end))
            .copied()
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
        if let Some(typed) = self.typed {
            let slot = dest.0 as usize;
            let from_type_span = type_span.and_then(|ts| {
                let key = (ts.file, ts.start, ts.end);
                typed
                    .checked
                    .injections
                    .get(&key)
                    .or_else(|| typed.checked.types.get(&key))
                    .map(|t| fortis_check::substituted(t, typed.bound))
            });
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
        let Some(typed) = self.typed else {
            return dest;
        };
        let key = (span.file, span.start, span.end);
        let Some(target) = typed.checked.injections.get(&key) else {
            return dest;
        };
        let target = fortis_check::substituted(target, typed.bound).erased_effects();
        let fortis_check::Ty::Optional(inner) = &target else {
            return dest;
        };
        let cur = self.reg_types.get(dest.0 as usize).and_then(Option::as_ref);
        if cur.is_some_and(|c| fits_shape(c, inner)) {
            let wrapped = self.fresh();
            self.lay(Instr::Set {
                dest: wrapped,
                op: Op::WrapMaybe { value: dest },
                span,
            });
            return wrapped;
        }
        dest
    }

    pub(super) fn wrap_for_binding(
        &mut self,
        value: Reg,
        binding: BindingId,
        span: Span,
    ) -> Reg {
        if self.typed.is_none() {
            return value;
        }
        let Some(fortis_check::Ty::Optional(inner)) =
            self.binding_types.get(&binding).cloned()
        else {
            return value;
        };
        let cur = self.reg_types.get(value.0 as usize).and_then(Option::as_ref);
        if cur.is_some_and(|c| fits_shape(c, &inner)) {
            let wrapped = self.fresh();
            self.lay(Instr::Set {
                dest: wrapped,
                op: Op::WrapMaybe { value },
                span,
            });
            return wrapped;
        }
        // Handle multi-layer wrapping (e.g. `i64` -> `~(~i64)` or `~i64` -> `~(~i64)`).
        if let Some(cur_ty) = cur.cloned() {
            let mut need = 0usize;
            let target_ty = fortis_check::Ty::Optional(inner.clone());
            let mut cur_opt = &target_ty;
            while let fortis_check::Ty::Optional(next) = cur_opt {
                need += 1;
                if fits_shape(&cur_ty, next.as_ref()) {
                    let mut reg = value;
                    for _ in 0..need {
                        let wrapped = self.fresh();
                        self.lay(Instr::Set {
                            dest: wrapped,
                            op: Op::WrapMaybe { value: reg },
                            span,
                        });
                        reg = wrapped;
                    }
                    return reg;
                }
                cur_opt = next;
            }
        }
        value
    }

    fn record_instr_meta(&mut self, block_idx: u32, instr_idx: usize, instr: &Instr) {
        let Some(typed) = self.typed else {
            return;
        };
        let checked = typed.checked;
        let bound = typed.bound;
        match instr {
            Instr::Set { dest, op, span } => {
                let key = (span.file, span.start, span.end);
                if let Some(&site) = self.site_by_span.get(&key) {
                    self.site_ids.insert((block_idx, instr_idx), site);
                }
                let ty = self.infer_op_ty(op, *span, checked, bound).map(|t| t.erased_effects());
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
                    let key = (span.file, span.start, span.end);
                    let ty = self
                        .reg_types
                        .get(value.0 as usize)
                        .and_then(Option::as_ref)
                        .cloned()
                        .or_else(|| {
                            checked
                                .injections
                                .get(&key)
                                .or_else(|| checked.types.get(&key))
                                .map(|t| fortis_check::substituted(t, bound))
                        });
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
        checked: &fortis_check::CheckArtifact,
        bound: &HashMap<String, fortis_check::Ty>,
    ) -> Option<fortis_check::Ty> {
        use fortis_check::Ty;
        let key = (span.file, span.start, span.end);
        let at_ty = |k: (u32, u32, u32)| {
            checked.types.get(&k).map(|t| fortis_check::substituted(t, bound))
        };
        let inj_ty = |k: (u32, u32, u32)| {
            checked
                .injections
                .get(&k)
                .map(|t| fortis_check::substituted(t, bound))
        };
        let reg_ty = |r: Reg| {
            self.reg_types.get(r.0 as usize).and_then(Option::as_ref).cloned()
        };
        match op {
            Op::Present(_)
            | Op::Is { .. }
            | Op::More { .. }
            | Op::Within { .. }
            | Op::Assert(_) => Some(Ty::Bool),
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
                Some(Ty::Optional(inner)) => Some(*inner),
                Some(Ty::Ref(r)) => match *r {
                    Ty::Optional(inner) => Some(Ty::Ref(inner)),
                    _ => at_ty(key),
                },
                Some(Ty::MutRef(r)) => match *r {
                    Ty::Optional(inner) => Some(Ty::MutRef(inner)),
                    _ => at_ty(key),
                },
                _ => at_ty(key),
            },
            Op::WrapMaybe { value } => {
                reg_ty(*value).map(|inner| Ty::Optional(Box::new(inner)))
            }
            Op::EmptyMaybe { .. } => inj_ty(key).or_else(|| at_ty(key)),
            Op::Load { binding, .. } => {
                self.binding_types.get(binding).cloned().or_else(|| at_ty(key))
            }
            Op::Const(text) => {
                let checked_ty = at_ty(key);
                if text == "true" || text == "false" {
                    Some(Ty::Bool)
                } else if text == "unit" {
                    Some(Ty::Unit)
                } else if text.starts_with('"') {
                    Some(Ty::Str)
                } else if text.starts_with('\'') {
                    Some(Ty::Char)
                } else if text == "empty" {
                    checked_ty.filter(|t| matches!(t, Ty::Optional(_)))
                } else if text.contains('.') {
                    checked_ty
                        .filter(|t| matches!(t, Ty::Float(_) | Ty::Decimal))
                        .or(Some(Ty::Float(64)))
                } else if text.replace('_', "").parse::<i128>().is_ok() {
                    checked_ty
                        .filter(|t| matches!(t, Ty::Int(_) | Ty::Float(_) | Ty::Decimal))
                        .or(Some(Ty::Int(fortis_check::IntWidth::signed(64))))
                } else {
                    checked_ty
                }
            }
            Op::Arena { .. } => Some(Ty::Arena),
            Op::Replace { base, .. } => reg_ty(*base).or_else(|| at_ty(key)),
            Op::WriteThrough { .. } | Op::Drain { .. } => Some(Ty::Unit),
            Op::Message {
                letter: Letter::Post | Letter::Emit,
                ..
            } => Some(Ty::Unit),
            Op::MethodCall { name, .. } if name == "leave~" => {
                self.result.clone().or_else(|| at_ty(key))
            }
            Op::MethodCall { name, .. } if name == "len" => {
                at_ty(key).or(Some(Ty::Int(fortis_check::IntWidth::signed(64))))
            }
            Op::Join(_) => Some(Ty::Str),
            _ => at_ty(key),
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
            self.record_instr_meta(block_idx, idx, &instr);
            self.blocks[self.at].instrs.push(instr);
        }
    }

    pub(super) fn seal_with(&mut self, end: End) {
        if !self.is_closed() {
            self.blocks[self.at].end = Some(end);
        }
    }

    /// Reports whether `e` is a side-effect-free place (resolved binding or field
    /// chain). Indexing is excluded because index expressions evaluate once.
    pub(super) fn is_place(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Name(_) => {
                self.resolution.use_at(e.span).is_some()
            }
            ExprKind::Member { base, .. } => self.is_place(base),
            _ => false,
        }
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

/// Checks structural type equality while ignoring erased function contract/effect specs.
fn fits_shape(actual: &fortis_check::Ty, expected: &fortis_check::Ty) -> bool {
    match (actual, expected) {
        (fortis_check::Ty::Fn(a), fortis_check::Ty::Fn(b)) => {
            a.params.len() == b.params.len()
                && a.params.iter().zip(&b.params).all(|(x, y)| fits_shape(x, y))
                && match (&a.result, &b.result) {
                    (Some(x), Some(y)) => fits_shape(x, y),
                    (None, None) => true,
                    _ => false,
                }
        }
        (fortis_check::Ty::Optional(a), fortis_check::Ty::Optional(b)) => fits_shape(a, b),
        _ => actual == expected,
    }
}
