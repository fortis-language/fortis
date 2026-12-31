use super::*;

impl<'a> Checker<'a> {
    pub(crate) fn match_arm_type(&mut self, result: &mut Option<Ty>, arm: Ty, at: Span) {
        let Some(first) = result else {
            *result = Some(arm);
            return;
        };
        if *first == arm {
            return;
        }
        if let (Ty::Fn(first), Ty::Fn(other)) = (&*first, &arm)
            && let Some(shared) = first.common_type(other)
        {
            *result = Some(Ty::Fn(shared));
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E7008,
                format!(
                    "arms give different types: `{}` and `{}`",
                    first.name(),
                    arm.name()
                ),
                at,
            )
            .with_note("every arm of a match must give one type"),
        );
    }

    /// Checks a layered `match` over `~T`.
    ///
    /// A type with `k` outer `~` layers has `k + 1` cases: empty at layer 1, ..., empty
    /// at layer `k`, or present at all layers. `~` matches the outermost empty layer;
    /// `v as T` matches cases with the remaining outer layers present; `_` matches all.
    pub(crate) fn optional_match(
        &mut self,
        m: &MatchExpr,
        subject: Ty,
        through: Option<&Ty>,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let mut layers = 0usize;
        let mut core = &subject;
        while let Ty::Optional(inner, _) = core {
            layers += 1;
            core = inner;
        }
        let mut covered = vec![false; layers + 1];
        let mut result: Option<Ty> = None;
        let subject_place = self.place_key_expr(&m.scrutinee);
        for arm in &m.arms {
            let (cases, bound): (Vec<usize>, Option<(String, Ty, Span)>) =
                match &arm.pattern {
                    Pattern::Wildcard => ((0..=layers).collect(), None),
                    Pattern::Absent(_) => (vec![0], None),
                    Pattern::Typed {
                        id,
                        name,
                        name_span,
                        ty,
                    } => {
                        let ty_span = ty.span;
                        let Some(want) = resolve_in(
                            ty,
                            self.enums,
                            self.types,
                            &self.generics,
                            &self.effect_scope,
                        ) else {
                            self.sink.error(
                                codes::E4002,
                                format!("unknown type `{ty}`"),
                                ty_span,
                            );
                            continue;
                        };
                        let mut peel = 0usize;
                        let mut here = &subject;
                        while *here != want {
                            match here {
                                Ty::Optional(inner, _) => {
                                    peel += 1;
                                    here = inner;
                                }
                                _ => break,
                            }
                        }
                        if *here != want {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4035,
                                    format!(
                                        "pattern of type `{}`, but the \
                                         subject is `{}`",
                                        want.name(),
                                        subject.name()
                                    ),
                                    ty_span,
                                )
                                .with_note(
                                    "a pattern names the subject or what \
                                     lies under its outer `~` layers",
                                ),
                            );
                            continue;
                        }
                        self.notes.peels.insert(*id, peel);
                        let bound = match through {
                            Some(src) => self.through(src, want.clone()),
                            None => want.clone(),
                        };
                        self.typed.insert(*id, bound.clone());
                        ((peel..=layers).collect(), Some((name.clone(), bound, *name_span)))
                    }
                    Pattern::Literal(_)
                    | Pattern::Range { .. }
                    | Pattern::Bind { .. }
                    | Pattern::Record { .. }
                    | Pattern::VariantWith { .. }
                    | Pattern::Unit(_)
                    | Pattern::Fault { .. } => {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4035,
                                format!(
                                    "`{}` is matched by layers",
                                    subject.name()
                                ),
                                arm.span,
                            )
                            .with_note(
                                "write `v as T` for a value, `~` for \
                                 an \
                                 absence, or `_`",
                            ),
                        );
                        continue;
                    }
                };
            if cases.iter().all(|c| covered[*c]) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E7002,
                        "this arm never runs",
                        arm.span,
                    )
                    .with_note("the arms above take every such case"),
                );
            }
            let empty_here = match &arm.pattern {
                Pattern::Absent(_) => true,
                Pattern::Typed { .. } => {
                    let first = cases.first().copied().unwrap_or(layers);
                    first < layers
                        && covered[first + 1..].iter().all(|c| *c)
                }
                _ => false,
            };
            for c in cases {
                covered[c] = true;
            }
            let want = result.clone().or_else(|| expected.cloned());
            self.scopes.push(HashMap::new());
            if let Some((name, ty, at)) = bound {
                if self.takes_return_name(&name, at) {
                    self.bind_here(&name, ty, BindKind::Other);
                } else {
                    self.bind_pattern_scope(
                        vec![(name, ty, at)], BindKind::Other,
                    );
                }
            }
            self.frames.push(if empty_here {
                Ok((arm.id, arm.span))
            } else {
                Err("here the value may be present")
            });
            self.register_pattern_aliases(
                &arm.pattern,
                &subject_place,
                &m.scrutinee,
            );
            let arm_ty = self.expr(&arm.value, want.as_ref());
            self.frames.pop();
            self.scopes.pop();
            if let Some(t) = arm_ty {
                self.ref_left(&t, arm.value.span);
                self.match_arm_type(&mut result, t, arm.value.span);
            }
        }
        if covered.iter().any(|c| !c) {
            let note = if !covered[0] {
                "add the arm `~ => ...`: the value may be absent"
                    .to_string()
            } else if !covered[layers] {
                format!("add the arm `v as {} => ...`", core.name())
            } else {
                "an inner layer may be absent: add `v as ~… => ...` \
                 or `_ => ...`"
                    .to_string()
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E7001,
                    format!(
                        "the match is incomplete: `{}` has {} cases",
                        subject.name(),
                        layers + 1
                    ),
                    span,
                )
                .with_note(note),
            );
        }
        result
    }

    /// Returns whether `samples` cover every value of the fault `atom`.
    fn fault_atom_covered(
        &self,
        atom: &FaultAtom,
        samples: &[&Pattern],
    ) -> bool {
        match atom {
            FaultAtom::Type(ty) => {
                !self.pattern_useful(
                    ty,
                    &Pattern::Wildcard,
                    samples,
                )
            }
            FaultAtom::Unnamed | FaultAtom::Var(_) => samples
                .iter()
                .any(|p| matches!(p, Pattern::Wildcard)),
        }
    }

    /// Checks a match whose subject carries named faults.
    ///
    /// The success layers keep the `covered` array of `optional_match`; faults
    /// of the outer layer are checked per atom with the coverage matrix.
    pub(crate) fn named_optional_match(
        &mut self,
        m: &MatchExpr,
        subject: Ty,
        through: Option<&Ty>,
        span: Span,
        expected: Option<&Ty>,
        never: bool,
    ) -> Option<Ty> {
        let Ty::Optional(success, outer_faults) = &subject else {
            unreachable!("named_optional_match needs an optional")
        };
        let success = (**success).clone();
        let atoms: Vec<FaultAtom> =
            outer_faults.iter().cloned().collect();
        let mut layers = 0usize;
        let mut core = &subject;
        while let Ty::Optional(inner, _) = core {
            layers += 1;
            core = inner;
        }
        let mut covered = vec![false; layers + 1];
        if never {
            for c in covered.iter_mut().skip(1) {
                *c = true;
            }
        }
        let mut samples: Vec<Vec<&Pattern>> =
            vec![Vec::new(); atoms.len()];
        let wild = Pattern::Wildcard;
        let mut result: Option<Ty> = None;
        let subject_place = self.place_key_expr(&m.scrutinee);
        for arm in &m.arms {
            let mut arm_scope: Option<Vec<(String, Ty, Span)>> = None;
            let mut caught: Option<(String, Span, Ty)> = None;
            let mut frame_ok = false;
            let mut dead = false;
            let mut checked = true;
            match &arm.pattern {
                Pattern::Wildcard => {
                    let all_closed = (0..atoms.len()).all(|i| {
                        self.fault_atom_covered(
                            &atoms[i],
                            &samples[i],
                        )
                    });
                    let success_closed =
                        covered[1..=layers].iter().all(|c| *c);
                    dead = all_closed && success_closed;
                    for list in &mut samples {
                        list.push(&wild);
                    }
                    for c in 1..=layers {
                        covered[c] = true;
                    }
                    frame_ok = success_closed;
                }
                Pattern::Unit(_) => {
                    if never {
                        dead = true;
                    } else if success != Ty::Unit {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4035,
                                format!(
                                    "`()` is the success of \
                                     `() ~ Δ`, but `{}` yields \
                                     `{}`",
                                    subject.name(),
                                    success.name()
                                ),
                                arm.span,
                            )
                            .with_note(
                                "write `v as T` for the success \
                                 value, or `~` for a fault",
                            ),
                        );
                        checked = false;
                    } else {
                        if covered[1..=layers]
                            .iter()
                            .all(|c| *c)
                        {
                            dead = true;
                        }
                        for c in 1..=layers {
                            covered[c] = true;
                        }
                        frame_ok = false;
                    }
                }
                Pattern::Absent(at) => {
                    if let Some(idx) = atoms.iter().position(|a| {
                        matches!(a, FaultAtom::Unnamed)
                    }) {
                        if self.fault_atom_covered(
                            &atoms[idx],
                            &samples[idx],
                        ) {
                            dead = true;
                        }
                        samples[idx].push(&wild);
                        frame_ok = true;
                    } else {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4035,
                                format!(
                                    "`{}` has no unnamed fault \
                                     to match with `~`",
                                    subject.name()
                                ),
                                *at,
                            )
                            .with_note(
                                "name a fault: `~Card { ... }`, \
                                 `~c as Card` or `~_`",
                            ),
                        );
                        checked = false;
                    }
                }
                Pattern::Fault { id, inner, .. } => {
                    match &**inner {
                        Pattern::Wildcard => {
                            let all_closed = (0..atoms.len())
                                .all(|i| {
                                    self.fault_atom_covered(
                                        &atoms[i],
                                        &samples[i],
                                    )
                                });
                            dead = all_closed;
                            for list in &mut samples {
                                list.push(&wild);
                            }
                            frame_ok = true;
                        }
                        Pattern::Typed {
                            id: typed_id,
                            name,
                            name_span,
                            ty,
                        } => {
                            let ty_span = ty.span;
                            let Some(want) = resolve_in(
                                ty,
                                self.enums,
                                self.types,
                                &self.generics,
                                &self.effect_scope,
                            ) else {
                                self.sink.error(
                                    codes::E4002,
                                    format!("unknown type `{ty}`"),
                                    ty_span,
                                );
                                let _ = (
                                    id,
                                    typed_id,
                                    name,
                                    name_span,
                                );
                                if let Some(t) = result.clone()
                                {
                                    let _ = t;
                                }
                                continue;
                            };
                            let Some(idx) = atoms.iter().position(
                                |a| {
                                    matches!(a, FaultAtom::Type(t)
                                        if *t == want)
                                },
                            ) else {
                                self.sink.push(
                                    Diagnostic::error(
                                        codes::E4035,
                                        format!(
                                            "`{}` has no fault \
                                             `{}`",
                                            subject.name(),
                                            want.name()
                                        ),
                                        ty_span,
                                    )
                                    .with_note(
                                        "`~c as A` handles the \
                                         fault `A`",
                                    ),
                                );
                                let _ = (
                                    id,
                                    typed_id,
                                    name,
                                    name_span,
                                );
                                continue;
                            };
                            if self.fault_atom_covered(
                                &atoms[idx],
                                &samples[idx],
                            ) {
                                dead = true;
                            }
                            samples[idx].push(&wild);
                            self.notes
                                .fault_atoms
                                .insert(*id, want.clone());
                            self.typed.insert(*id, want.clone());
                            let bound = match through {
                                Some(src) => {
                                    self.through(src, want.clone())
                                }
                                None => want,
                            };
                            self.typed.insert(*typed_id, bound.clone());
                            caught = Some((
                                name.clone(),
                                *name_span,
                                bound,
                            ));
                            frame_ok = true;
                        }
                        Pattern::Record { .. }
                        | Pattern::VariantWith { .. }
                        | Pattern::Literal(_) => {
                            let Some(wanted) =
                                fault_pattern_nominal(inner)
                            else {
                                self.sink.push(
                                    Diagnostic::error(
                                        codes::E4035,
                                        format!(
                                            "this fault pattern \
                                             does not name a fault \
                                             of `{}`",
                                            subject.name()
                                        ),
                                        arm.span,
                                    ),
                                );
                                continue;
                            };
                            let candidates: Vec<usize> =
                                atoms
                                    .iter()
                                    .enumerate()
                                    .filter_map(|(i, a)| {
                                        match a {
                                            FaultAtom::Type(
                                                Ty::Data(n, _)
                                                | Ty::Enum(n),
                                            ) if n == wanted => {
                                                Some(i)
                                            }
                                            _ => None,
                                        }
                                    })
                                    .collect();
                            if candidates.is_empty() {
                                self.sink.push(
                                    Diagnostic::error(
                                        codes::E4035,
                                        format!(
                                            "`{}` has no fault \
                                             `{wanted}`",
                                            subject.name()
                                        ),
                                        arm.span,
                                    )
                                    .with_note(
                                        "the pattern names a \
                                         fault type this value \
                                         cannot carry",
                                    ),
                                );
                                continue;
                            }
                            let chosen = candidates
                                .iter()
                                .copied()
                                .find(|&i| {
                                    let Some(t) =
                                        atom_type(&atoms[i])
                                    else {
                                        return false;
                                    };
                                    self.pattern_useful(
                                        &t,
                                        inner,
                                        &samples[i],
                                    )
                                })
                                .unwrap_or(candidates[0]);
                            let Some(atom_ty) =
                                atom_type(&atoms[chosen])
                            else {
                                continue;
                            };
                            let useful = self.pattern_useful(
                                &atom_ty,
                                inner,
                                &samples[chosen],
                            );
                            if !useful {
                                dead = true;
                            }
                            self.notes
                                .fault_atoms
                                .insert(*id, atom_ty.clone());
                            let bound = self.check_pattern(
                                inner,
                                Some(&atom_ty),
                                through,
                                true,
                            );
                            samples[chosen].push(inner);
                            arm_scope = Some(bound);
                            frame_ok = true;
                        }
                        _ => {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::
                                    E4035,
                                    format!(
                                        "this pattern cannot \
                                         match a fault of `{}`",
                                        subject.name()
                                    ),
                                    arm.span,
                                ),
                            );
                            checked = false;
                        }
                    }
                }
                Pattern::Typed {
                    id,
                    name,
                    name_span,
                    ty,
                } => {
                    let ty_span = ty.span;
                    let Some(want) = resolve_in(
                        ty,
                        self.enums,
                        self.types,
                        &self.generics,
                        &self.effect_scope,
                    ) else {
                        self.sink.error(
                            codes::E4002,
                            format!("unknown type `{ty}`"),
                            ty_span,
                        );
                        continue;
                    };
                    let mut peel = 0usize;
                    let mut here = &subject;
                    while *here != want {
                        match here {
                            Ty::Optional(inner, _) => {
                                peel += 1;
                                here = inner;
                            }
                            _ => break,
                        }
                    }
                    if never {
                        peel = 1;
                        dead = true;
                    } else if *here != want {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4035,
                                format!(
                                    "pattern of type `{}`, but the \
                                     subject is `{}`",
                                    want.name(),
                                    subject.name()
                                ),
                                ty_span,
                            )
                            .with_note(
                                "a pattern names the subject or \
                                 what lies under its outer `~` \
                                 layers",
                            ),
                        );
                        continue;
                    }
                    self.notes.peels.insert(*id, peel);
                    let bound = match through {
                        Some(src) => self.through(src, want.clone()),
                        None => want.clone(),
                    };
                    self.typed.insert(*id, bound.clone());
                    let cases: Vec<usize> =
                        if never { Vec::new() } else { (peel..=layers).collect() };
                    if cases.iter().all(|c| covered[*c]) {
                        dead = true;
                    }
                    let first =
                        cases.first().copied().unwrap_or(layers);
                    let empty_here = first < layers
                        && covered[first + 1..].iter().all(|c| *c);
                    for c in cases {
                        covered[c] = true;
                    }
                    arm_scope =
                        Some(vec![(name.clone(), bound, *name_span)]);
                    frame_ok = empty_here;
                }
                Pattern::Literal(_)
                | Pattern::Range { .. }
                | Pattern::Bind { .. }
                | Pattern::Record { .. }
                | Pattern::VariantWith { .. } => {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4035,
                            format!(
                                "`{}` is matched by layers",
                                subject.name()
                            ),
                            arm.span,
                        )
                        .with_note(
                            "write `v as T` for a value, `~` for \
                             a fault, `~_` for any fault, or `_`",
                        ),
                    );
                    continue;
                }
            }
            if !checked {
                continue;
            }
            if dead {
                self.sink.push(
                    Diagnostic::error(
                        codes::E7002,
                        "this arm never runs",
                        arm.span,
                    )
                    .with_note("the arms above take every such case"),
                );
            }
            let want =
                result.clone().or_else(|| expected.cloned());
            self.scopes.push(HashMap::new());
            if let Some((name, at, ty)) = caught {
                if self.takes_return_name(&name, at) {
                    self.bind_here(&name, ty, BindKind::Other);
                } else {
                    self.bind_pattern_scope(
                        vec![(name.clone(), ty, at)], BindKind::Other,
                    );
                }
                if let Some(binding) = self
                    .scopes
                    .last_mut()
                    .and_then(|scope| scope.get_mut(&name))
                {
                    binding.fault_arm = Some(arm.id);
                }
            } else if let Some(bound) = arm_scope.take() {
                self.bind_pattern_scope(bound, BindKind::Other);
            }
            self.frames.push(if frame_ok {
                Ok((arm.id, arm.span))
            } else {
                Err("here the value may be present")
            });
            self.register_pattern_aliases(
                &arm.pattern,
                &subject_place,
                &m.scrutinee,
            );
            let arm_ty = self.expr(&arm.value, want.as_ref());
            self.frames.pop();
            self.scopes.pop();
            if let Some(t) = arm_ty {
                self.ref_left(&t, arm.value.span);
                self.match_arm_type(
                    &mut result,
                    t,
                    arm.value.span,
                );
            }
        }
        let mut missing: Vec<String> = Vec::new();
        for (i, atom) in atoms.iter().enumerate() {
            if self
                .fault_atom_covered(atom, &samples[i])
            {
                continue;
            }
            let detailed = match atom {
                FaultAtom::Type(Ty::Enum(en)) => {
                    let uncovered: Vec<String> = self
                        .enums
                        .get(en)
                        .map(|vs| {
                            vs.iter()
                                .filter(|v| {
                                    !self.variant_covered(
                                        en,
                                        v,
                                        &samples[i],
                                    )
                                })
                                .map(|v| {
                                    format!("{en}::{v}")
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    if uncovered.is_empty() {
                        vec![en.clone()]
                    } else {
                        uncovered
                    }
                }
                other => vec![fault_atom_label(other)],
            };
            missing.extend(detailed);
        }
        for (idx, covered_here) in
            covered.iter().enumerate().skip(1)
        {
            if !*covered_here {
                if idx == layers {
                    missing.push(success.name());
                } else {
                    missing.push("an inner value".to_string());
                }
            }
        }
        if !missing.is_empty() {
            let list: Vec<String> = missing
                .iter()
                .map(|m| format!("`{m}`"))
                .collect();
            self.sink.push(
                Diagnostic::error(
                    codes::E7001,
                    format!(
                        "the match is incomplete: {} are not \
                         covered",
                        list.join(", ")
                    ),
                    span,
                )
                .with_note(
                    "add the missing arm, or cover the rest \
                     with `_ => ...`",
                ),
            );
        }
        result
    }

    /// Checks a transactional `match { b } { ... }`.
    ///
    /// The first block is typed in its own frame and its tail and `?` exits
    /// form the subject `T ~ Δ'`. Arms are checked outside the frame, so any
    /// exit in an arm targets the enclosing body.
    pub(crate) fn match_block_expr(
        &mut self,
        m: &MatchExpr,
        b: &Block,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let saved_undos = std::mem::replace(
            &mut self.top_undos,
            Self::top_level_undos(&b.statements),
        );
        let undoable_len = self.undoable.len();
        let loops = self.loops;
        self.undo_frames.push(UndoFrame {
            faults: Faults::empty(),
            saved_undos,
            undoable_len,
            loops,
            loop_scopes_len: self.loop_scopes.len(),
            fault_exprs: Vec::new(),
            arenas: self.in_arena,
        });
        self.scopes.push(HashMap::new());
        let (rest, tail) = match b.statements.split_last() {
            Some((Stmt::Expr(e), rest)) if b.tail => {
                (rest, Some(e))
            }
            _ => (&b.statements[..], None),
        };
        let leaves_before = always_leaves(rest);
        for st in rest {
            self.statement(st);
        }
        let mut success: Option<Ty> = None;
        let mut tail_faults = Faults::empty();
        let mut diverges = leaves_before;
        if let Some(e) = tail {
            let ty = self.expr(e, None);
            if diverges || expr_always_leaves(e) {
                diverges = true;
            } else {
                match ty {
                    Some(Ty::Optional(inner, faults)) => {
                        success = Some(*inner);
                        tail_faults = faults;
                    }
                    Some(t) => success = Some(t),
                    None => {
                        self.scopes.pop();
                        let frame = self.undo_frames.pop()
                            .expect("frame exists");
                        self.top_undos = frame.saved_undos;
                        self.undoable.truncate(frame.undoable_len);
                        return None;
                    }
                }
            }
        } else if always_leaves(&b.statements) {
            diverges = true;
        } else {
            success = Some(Ty::Unit);
        }
        self.scopes.pop();
        let frame = self.undo_frames.pop().expect("frame exists");
        self.top_undos = frame.saved_undos;
        self.undoable.truncate(frame.undoable_len);
        let combined = frame.faults.union(&tail_faults);
        if combined.is_empty() {
            self.sink.push(
                Diagnostic::error(
                    codes::E4007,
                    "this `match { ... }` has no faults to handle",
                    span,
                )
                .with_label("the block cannot leave with a fault")
                .with_note(
                    "a transactional match needs a block that may fail",
                ),
            );
            return None;
        }
        let never = diverges && success.is_none();
        let success_ty = success.unwrap_or(Ty::Unit);
        let subject_ty =
            Ty::Optional(Box::new(success_ty), combined.clone());
        for id in frame.fault_exprs {
            self.typed.insert(id, subject_ty.clone());
        }
        self.typed.insert(m.scrutinee.id, subject_ty.clone());
        if never {
            self.notes.never_success.insert(b.id, ());
        }
        self.named_optional_match(
            m,
            subject_ty,
            None,
            span,
            expected,
            never,
        )
    }

    pub(crate) fn match_expr(
        &mut self,
        m: &MatchExpr,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        if let ExprKind::Block(b) = &m.scrutinee.kind {
            return self.match_block_expr(m, b, span, expected);
        }
        let subject = self.expr(&m.scrutinee, None);
        let subject_place = self.place_key_expr(&m.scrutinee);
        let through = subject
            .clone()
            .filter(|t| matches!(t, Ty::Ref(_) | Ty::MutRef(_)));
        let subject = subject.map(|t| t.behind().clone());
        if m.arms.is_empty() {
            self.sink.error(codes::E7006, "match has no arms", span);
            return None;
        }
        if let Some(t @ Ty::Optional(_, faults)) = &subject {
            let fresh = m.arms.iter().any(|a| {
                matches!(
                    a.pattern,
                    Pattern::Fault { .. } | Pattern::Unit(_)
                )
            });
            if faults.has_named() || fresh {
                return self.named_optional_match(
                    m,
                    t.clone(),
                    through.as_ref(),
                    span,
                    expected,
                    false,
                );
            }
            return self.optional_match(
                m,
                t.clone(),
                through.as_ref(),
                span,
                expected,
            );
        }

        let mut result: Option<Ty> = None;
        let mut wildcard_at: Option<usize> = None;
        let mut seen: Vec<String> = Vec::new();
        let mut covered: Vec<String> = Vec::new();
        let mut arm_scope: Option<Vec<(String, Ty, Span)>> = None;
        let mut arms_so_far: Vec<&Pattern> = Vec::new();

        for (i, arm) in m.arms.iter().enumerate() {
            let dead = wildcard_at.is_some();
            if dead {
                self.sink.push(
                    Diagnostic::error(
                        codes::E7002,
                        "this arm never runs",
                        arm.span,
                    )
                    .with_note("wildcard above accepts everything"),
                );
            }
            let both = matches!(subject, Some(Ty::Bool))
                && ["true", "false"]
                    .iter()
                    .all(|v| covered.iter().any(|c| c == v));
            if both && !dead {
                self.sink.push(
                    Diagnostic::error(
                        codes::E7002,
                        "this arm never runs",
                        arm.span,
                    )
                    .with_note(
                        "`true` and `false` above cover every \
                             value",
                    ),
                );
            }
            let every = match &subject {
                Some(Ty::Enum(name)) => {
                    self.enums.get(name).is_some_and(|all| {
                        all.iter().all(|v| covered.contains(v))
                    })
                }
                _ => false,
            };
            let dead = dead || both;
            if every && !dead {
                self.sink.push(
                    Diagnostic::error(
                        codes::E7002,
                        "this arm never runs",
                        arm.span,
                    )
                    .with_note("the variants above cover every value"),
                );
            }
            let dead = dead || every;
            let numeric = match subject.as_ref() {
                Some(Ty::Int(width)) => {
                    int_interval(pat_cell(&arm.pattern), *width).is_some()
                }
                _ => false,
            };
            if numeric && !dead && let Some(ty) = &subject
                && !self.pattern_useful(ty, &arm.pattern, &arms_so_far)
            {
                self.sink.push(
                    Diagnostic::error(codes::E7002, "this arm never runs", arm.span)
                        .with_note("the arms above take every such case"),
                );
            }
            match &arm.pattern {
                Pattern::Wildcard => wildcard_at = Some(i),
                Pattern::Absent(_)
                | Pattern::Typed { .. }
                | Pattern::Unit(_)
                | Pattern::Fault { .. } => {
                    let at = match &arm.pattern {
                        Pattern::Absent(at) | Pattern::Unit(at) => *at,
                        Pattern::Typed { ty, .. } => ty.span,
                        Pattern::Fault { span, .. } => *span,
                        _ => unreachable!(),
                    };
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4035,
                            format!(
                                "`{}` has no `~` layers to match",
                                subject
                                    .as_ref()
                                    .map(|t| t.name())
                                    .unwrap_or_default()
                            ),
                            at,
                        )
                        .with_note("`v as T` and `~` match a `~T` \
                                    value"),
                    );
                }
                Pattern::VariantWith { .. } => {
                    let bound = self.check_pattern(
                        &arm.pattern,
                        subject.as_ref(),
                        through.as_ref(),
                        true,
                    );
                    arm_scope = Some(bound);
                    if !dead
                        && let Some(ty) = &subject
                        && !self.pattern_useful(
                            ty,
                            &arm.pattern,
                            &arms_so_far,
                        )
                    {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E7002,
                                "this arm never runs",
                                arm.span,
                            )
                            .with_note(
                                "this variant already appeared \
                                 above",
                            ),
                        );
                    }
                }
                Pattern::Record { .. } => {
                    let bound = self.check_pattern(
                        &arm.pattern,
                        subject.as_ref(),
                        through.as_ref(),
                        true,
                    );
                    arm_scope = Some(bound);
                    if !dead
                        && let Some(ty) = &subject
                        && !self.pattern_useful(
                            ty,
                            &arm.pattern,
                            &arms_so_far,
                        )
                    {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E7002,
                                "this arm never runs",
                                arm.span,
                            )
                            .with_note(
                                "this pattern already appeared above",
                            ),
                        );
                    }
                }
                Pattern::Range { start, end, .. } => {
                    if !numeric {
                        let text = format!(
                            "{}..{}",
                            pattern_text(start),
                            end.as_deref().map_or(String::new(), pattern_text)
                        );
                        if seen.contains(&text) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E7002,
                                    "this arm never runs",
                                    arm.span,
                                )
                                .with_note(
                                    "this pattern already appeared above",
                                ),
                            );
                        } else {
                            seen.push(text);
                        }
                    }
                    self.check_pattern(
                        &arm.pattern,
                        subject.as_ref(),
                        through.as_ref(),
                        false,
                    );
                }
                Pattern::Bind { .. } => {}
                Pattern::Literal(v) => {
                    if let ExprKind::Bool(yes) = v.kind {
                        covered.push(yes.to_string());
                    }
                    let mut enum_variant = false;
                    if let ExprKind::Member { base, name, .. } =
                        &v.kind
                    {
                        if let ExprKind::Name(head) = &base.kind {
                            if self.enums.contains_key(head) {
                                enum_variant = true;
                                if covered.contains(name) && !dead {
                                    self.sink.push(
                                        Diagnostic::error(
                                            codes::E7002,
                                            "this arm never runs",
                                            arm.span,
                                        )
                                        .with_note(
                                            "this variant already \
                                             appeared above",
                                        ),
                                    );
                                }
                                covered.push(name.clone());
                            }
                        }
                    }
                    if !enum_variant && !numeric {
                        let text = pattern_text(v);
                        if seen.contains(&text) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E7002,
                                    "this arm never runs",
                                    arm.span,
                                )
                                .with_note(
                                    "this pattern already \
                                    appeared above",
                                ),
                            );
                        } else {
                            seen.push(text);
                        }
                    }
                    self.check_pattern(
                        &arm.pattern,
                        subject.as_ref(),
                        through.as_ref(),
                        false,
                    );
                }
            }
            arms_so_far.push(&arm.pattern);
            if let Some(Ty::Enum(name)) = &subject {
                let variants =
                    self.enums.get(name).cloned().unwrap_or_default();
                covered = variants
                    .iter()
                    .filter(|v| {
                        self.variant_covered(name, v, &arms_so_far)
                    })
                    .cloned()
                    .collect();
            }
            let want = result.clone().or_else(|| expected.cloned());
            self.scopes.push(HashMap::new());
            if let Some(bound) = arm_scope.take() {
                self.bind_pattern_scope(bound, BindKind::Other);
            }
            self.register_pattern_aliases(
                &arm.pattern,
                &subject_place,
                &m.scrutinee,
            );
            let arm_ty = self.expr(&arm.value, want.as_ref());
            self.scopes.pop();
            if let Some(t) = arm_ty {
                self.ref_left(&t, arm.value.span);
                self.match_arm_type(&mut result, t, arm.value.span);
            }
        }

        if matches!(subject, Some(Ty::Enum(_))) {
            self.enum_exhaustive(
                subject.as_ref(),
                &covered,
                wildcard_at.is_some(),
                span,
            );
        } else if matches!(subject, Some(Ty::Bool)) {
            let missed = ["true", "false"]
                .into_iter()
                .find(|v| !covered.iter().any(|c| c == v));
            if let (Some(missed), None) = (missed, wildcard_at) {
                let says = format!(
                    "the match is incomplete: not covered `{missed}`"
                );
                self.sink.push(
                    Diagnostic::error(codes::E7001, says, span)
                        .with_note(format!(
                            "add the arm `{missed} => ...`"
                        )),
                );
            }
        } else if wildcard_at.is_none()
            && !subject.as_ref().is_some_and(|ty| {
                matches!(ty, Ty::Data(..))
                    && !self.pattern_useful(ty, &Pattern::Wildcard, &arms_so_far)
            })
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E7001,
                    "the match is incomplete: not every value is \
                        covered",
                    span,
                )
                .with_note("add the arm `_ => ...`"),
            );
        }
        result
    }
}

/// Returns the type of a named fault atom.
fn atom_type(atom: &FaultAtom) -> Option<Ty> {
    match atom {
        FaultAtom::Type(ty) => Some(ty.clone()),
        _ => None,
    }
}

/// Prints a fault atom for an incompleteness diagnostic.
fn fault_atom_label(atom: &FaultAtom) -> String {
    match atom {
        FaultAtom::Type(ty) => ty.name(),
        FaultAtom::Var(name) => name.clone(),
        FaultAtom::Unnamed => "~".to_string(),
    }
}

/// Returns the nominal type named by the inner pattern of a fault pattern.
fn fault_pattern_nominal(pattern: &Pattern) -> Option<&str> {
    match pattern {
        Pattern::Record { name, .. } => Some(name.as_str()),
        Pattern::VariantWith { base, .. } => match &base.kind {
            ExprKind::Name(name) => Some(name.as_str()),
            _ => None,
        },
        Pattern::Literal(e) => match &e.kind {
            ExprKind::Member {
                base,
                path: true,
                ..
            } => match &base.kind {
                ExprKind::Name(name) => Some(name.as_str()),
                _ => None,
            },
            ExprKind::VariantLit { base, .. } => match &base.kind {
                ExprKind::Name(name) => Some(name.as_str()),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// Produces a textual key for a pattern expression to detect duplicate arms.
///
/// Exact evaluation does not happen during checking. Literals use their text
/// (static strings prefixed with `str:` so `"1"` does not collide with `1`),
/// while interpolated strings use their source span.
pub(crate) fn pattern_text(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Int(v) => format!("int:{v}"),
        ExprKind::Dec(v) => format!("dec:{v}"),
        ExprKind::Float(v) => format!("float:{v}"),
        ExprKind::Bool(v) => format!("bool:{v}"),
        ExprKind::Char(v) => format!("char:{v}"),
        ExprKind::Name(v) => format!("name:{v}"),
        ExprKind::Member { base, name, .. } => {
            format!("member:{}::{name}", pattern_text(base))
        }
        ExprKind::Empty => "empty".to_string(),
        ExprKind::Unary {
            op: UnOp::Neg,
            value,
        } if matches!(
            &value.kind,
            ExprKind::Int(_)
                | ExprKind::Dec(_)
                | ExprKind::Float(_)
                | ExprKind::Name(_)
                | ExprKind::Member { .. }
        ) =>
        {
            format!("-{}", pattern_text(value))
        }
        ExprKind::Str(parts) => {
            let whole: Option<String> = parts
                .iter()
                .map(|part| match part {
                    StrPart::Text(s) => Some(s.clone()),
                    _ => None,
                })
                .collect();
            match whole {
                Some(text) => format!("str:{text:?}"),
                None => format!("site:{:?}", e.span),
            }
        }
        _ => format!("site:{:?}", e.span),
    }
}

/// Pattern cell used during exhaustiveness checking: `_` and bindings cover all values.
#[derive(Clone, Copy)]
pub(crate) enum PatCell<'a> {
    Wild,
    Pat(&'a Pattern),
}

pub(crate) fn pat_cell(p: &Pattern) -> PatCell<'_> {
    match p {
        Pattern::Wildcard | Pattern::Bind { .. } => PatCell::Wild,
        other => PatCell::Pat(other),
    }
}

pub(crate) fn member_variant(e: &Expr) -> Option<(&str, &str)> {
    if let ExprKind::Member { base, name, .. } = &e.kind
        && let ExprKind::Name(head) = &base.kind
    {
        return Some((head, name));
    }
    None
}

pub(crate) fn cell_text(p: &Pattern) -> String {
    match p {
        Pattern::Literal(e) => pattern_text(e),
        Pattern::Range { start, end, .. } => format!(
            "{}..{}",
            pattern_text(start),
            end.as_deref().map_or(String::new(), pattern_text)
        ),
        _ => format!("{:?}", pattern_span(p)),
    }
}

fn literal_int(e: &Expr) -> Option<i128> {
    match &e.kind {
        ExprKind::Int(text) => text.parse().ok(),
        ExprKind::Unary { op: UnOp::Neg, value } => {
            let ExprKind::Int(text) = &value.kind else { return None };
            format!("-{text}").parse().ok()
        }
        _ => None,
    }
}

fn int_interval(cell: PatCell<'_>, width: IntWidth) -> Option<(i128, i128)> {
    match cell {
        PatCell::Pat(Pattern::Literal(e)) => {
            let n = literal_int(e)?;
            width.holds(n).then_some((n, n))
        }
        PatCell::Pat(Pattern::Range { start, end, .. }) => {
            let first = literal_int(start)?;
            let last = match end {
                None => width.max(),
                Some(end) => {
                    let end = literal_int(end)?;
                    if !width.holds(end) {
                        return None;
                    }
                    end.checked_sub(1)?
                }
            };
            (width.holds(first) && first <= last).then_some((first, last))
        }
        _ => None,
    }
}

pub(crate) fn variant_arg_cells<'p>(
    args: &'p [Pattern],
    count: usize,
) -> Vec<PatCell<'p>> {
    let mut out: Vec<PatCell<'p>> =
        args.iter().take(count).map(pat_cell).collect();
    out.resize(count, PatCell::Wild);
    out
}

pub(crate) fn record_pattern_cells<'p>(
    fields: &'p [FieldPattern],
    declared: &[(String, Ty)],
) -> Vec<PatCell<'p>> {
    declared
        .iter()
        .map(|(name, _)| {
            fields
                .iter()
                .find(|f| f.name == *name)
                .map_or(PatCell::Wild, |f| pat_cell(&f.pattern))
        })
        .collect()
}

impl<'a> Checker<'a> {
    /// Returns whether the union of `prev` pattern rows covers every tuple value
    /// matched by `candidate`. Unifies exhaustiveness and reachability checks.
    pub(crate) fn cells_cover<'p>(
        &self,
        types: &[Ty],
        candidate: &[PatCell<'p>],
        prev: &[Vec<PatCell<'p>>],
    ) -> bool {
        if types.is_empty() {
            return !prev.is_empty();
        }
        if prev.is_empty() {
            return false;
        }
        if prev
            .iter()
            .any(|row| row.iter().all(|c| matches!(c, PatCell::Wild)))
        {
            return true;
        }
        let ty = &types[0];
        let c0 = candidate[0];
        let rest_types = &types[1..];
        let c_rest = &candidate[1..];
        match ty {
            Ty::Int(width) if let Some((first, last)) = int_interval(c0, *width) => {
                // The set of matching rows changes only at interval boundaries.
                let mut boundaries = vec![first];
                let rows: Vec<_> = prev.iter().filter_map(|row| {
                    let (lo, hi) = match row[0] {
                        PatCell::Wild => (first, last),
                        cell => int_interval(cell, *width)?,
                    };
                    if first < lo && lo <= last {
                        boundaries.push(lo);
                    }
                    if first <= hi && hi < last {
                        boundaries.push(hi + 1);
                    }
                    Some((lo, hi, &row[1..]))
                }).collect();
                boundaries.sort_unstable();
                boundaries.dedup();
                boundaries.into_iter().all(|at| {
                    let here: Vec<_> = rows.iter()
                        .filter(|&&(lo, hi, _)| lo <= at && at <= hi)
                        .map(|&(_, _, tail)| tail.to_vec())
                        .collect();
                    self.cells_cover(rest_types, c_rest, &here)
                })
            }
            Ty::Bool => {
                let branches: Vec<bool> = match c0 {
                    PatCell::Wild => vec![true, false],
                    PatCell::Pat(Pattern::Literal(e)) => match &e.kind {
                        ExprKind::Bool(v) => vec![*v],
                        _ => vec![true, false],
                    },
                    _ => vec![true, false],
                };
                for branch in branches {
                    let nprev: Vec<Vec<PatCell<'p>>> = prev
                        .iter()
                        .filter_map(|row| match &row[0] {
                            PatCell::Wild => Some(row[1..].to_vec()),
                            PatCell::Pat(Pattern::Literal(e)) => {
                                let exact = matches!(
                                    &e.kind,
                                    ExprKind::Bool(v) if *v == branch
                                );
                                let same = match c0 {
                                    PatCell::Pat(
                                        Pattern::Literal(c),
                                    ) if !matches!(
                                        c.kind,
                                        ExprKind::Bool(_)
                                    ) =>
                                    {
                                        pattern_text(c)
                                            == pattern_text(e)
                                    }
                                    _ => false,
                                };
                                (exact || same)
                                    .then(|| row[1..].to_vec())
                            }
                            _ => None,
                        })
                        .collect();
                    if !self.cells_cover(
                        rest_types,
                        c_rest,
                        &nprev,
                    ) {
                        return false;
                    }
                }
                true
            }
            Ty::Enum(enum_name) => {
                let Some(variants) = self.enums.get(enum_name) else {
                    return false;
                };
                let allowed: Vec<String> = match c0 {
                    PatCell::Wild => variants.clone(),
                    PatCell::Pat(Pattern::Literal(e)) => {
                        match member_variant(e) {
                            Some((en, vn))
                                if en == enum_name
                                    && variants.iter().any(|v| {
                                        v.as_str() == vn
                                    }) =>
                            {
                                vec![vn.to_string()]
                            }
                            _ => variants.clone(),
                        }
                    }
                    PatCell::Pat(Pattern::VariantWith {
                        base,
                        variant,
                        ..
                    }) if matches!(
                        &base.kind,
                        ExprKind::Name(en) if en == enum_name
                    ) && variants
                        .iter()
                        .any(|v| v == variant) =>
                    {
                        vec![variant.clone()]
                    }
                    _ => variants.clone(),
                };
                for v in allowed {
                    let fields: Vec<Ty> = self
                        .payload(enum_name, &v)
                        .map(|fs| {
                            fs.iter().map(|(_, t)| t.clone()).collect()
                        })
                        .unwrap_or_default();
                    let c_fields: Vec<PatCell<'p>> = match c0 {
                        PatCell::Pat(Pattern::VariantWith {
                            base,
                            variant: vn,
                            args,
                            ..
                        }) if vn.as_str() == v.as_str()
                            && matches!(
                                &base.kind,
                                ExprKind::Name(en) if en == enum_name
                            ) =>
                        {
                            variant_arg_cells(args, fields.len())
                        }
                        _ => vec![PatCell::Wild; fields.len()],
                    };
                    let nprev: Vec<Vec<PatCell<'p>>> = prev
                        .iter()
                        .filter_map(|row| {
                            let matched = match &row[0] {
                                PatCell::Wild => {
                                    Some(vec![
                                        PatCell::Wild;
                                        fields.len()
                                    ])
                                }
                                PatCell::Pat(Pattern::Literal(e)) => {
                                    let exact = fields.is_empty()
                                        && matches!(
                                            member_variant(e),
                                            Some((en, vn))
                                                if en == enum_name
                                                    && vn
                                                        == v.as_str()
                                        );
                                    let same = match c0 {
                                        PatCell::Pat(
                                            Pattern::Literal(c),
                                        ) if member_variant(c)
                                            .is_none()
                                            && member_variant(e)
                                                .is_none() =>
                                        {
                                            pattern_text(c)
                                                == pattern_text(e)
                                        }
                                        _ => false,
                                    };
                                    if exact || same {
                                        Some(vec![
                                            PatCell::Wild;
                                            fields.len()
                                        ])
                                    } else {
                                        None
                                    }
                                }
                                PatCell::Pat(Pattern::VariantWith {
                                    base,
                                    variant: vn,
                                    args,
                                    ..
                                }) => {
                                    if vn.as_str() == v.as_str()
                                        && matches!(
                                            &base.kind,
                                            ExprKind::Name(en)
                                                if en == enum_name
                                        )
                                    {
                                        Some(variant_arg_cells(
                                            args,
                                            fields.len(),
                                        ))
                                    } else {
                                        None
                                    }
                                }
                                PatCell::Pat(_) => None,
                            }?;
                            let mut out = matched;
                            out.extend_from_slice(&row[1..]);
                            Some(out)
                        })
                        .collect();
                    let mut cand = c_fields;
                    cand.extend_from_slice(c_rest);
                    let mut ntypes = fields;
                    ntypes.extend_from_slice(rest_types);
                    if !self.cells_cover(&ntypes, &cand, &nprev) {
                        return false;
                    }
                }
                true
            }
            Ty::Data(name, args) => {
                let Some(info) = self.types.get(name) else {
                    return false;
                };
                let subst: HashMap<String, Ty> = info
                    .generics
                    .iter()
                    .cloned()
                    .zip(args.iter().cloned())
                    .collect();
                let fields: Vec<(String, Ty)> = info
                    .fields
                    .iter()
                    .map(|(n, t, _)| {
                        (n.clone(), Self::substitute(t, &subst))
                    })
                    .collect();
                let c_fields: Vec<PatCell<'p>> = match c0 {
                    PatCell::Pat(Pattern::Record {
                        name: pname,
                        fields: pfields,
                        ..
                    }) if pname == name => {
                        record_pattern_cells(pfields, &fields)
                    }
                    _ => vec![PatCell::Wild; fields.len()],
                };
                let nprev: Vec<Vec<PatCell<'p>>> = prev
                    .iter()
                    .filter_map(|row| {
                        let cells = match &row[0] {
                            PatCell::Wild => {
                                Some(vec![
                                    PatCell::Wild;
                                    fields.len()
                                ])
                            }
                            PatCell::Pat(Pattern::Record {
                                name: pname,
                                fields: pfields,
                                ..
                            }) if pname == name => Some(
                                record_pattern_cells(pfields, &fields),
                            ),
                            PatCell::Pat(Pattern::Literal(e)) => {
                                match c0 {
                                    PatCell::Pat(
                                        Pattern::Literal(c),
                                    ) if pattern_text(c)
                                        == pattern_text(e) =>
                                    {
                                        Some(vec![
                                            PatCell::Wild;
                                            fields.len()
                                        ])
                                    }
                                    _ => None,
                                }
                            }
                            _ => None,
                        }?;
                        let mut out = cells;
                        out.extend_from_slice(&row[1..]);
                        Some(out)
                    })
                    .collect();
                let mut cand = c_fields;
                cand.extend_from_slice(c_rest);
                let mut ntypes: Vec<Ty> = fields
                    .iter()
                    .map(|(_, t)| t.clone())
                    .collect();
                ntypes.extend_from_slice(rest_types);
                self.cells_cover(&ntypes, &cand, &nprev)
            }
            _ => {
                if matches!(c0, PatCell::Wild) {
                    let nprev: Vec<Vec<PatCell<'p>>> = prev
                        .iter()
                        .filter(|row| {
                            matches!(row[0], PatCell::Wild)
                        })
                        .map(|row| row[1..].to_vec())
                        .collect();
                    if nprev.is_empty() {
                        return false;
                    }
                    self.cells_cover(rest_types, c_rest, &nprev)
                } else {
                    let PatCell::Pat(cp) = c0 else {
                        unreachable!()
                    };
                    let ctext = cell_text(cp);
                    let nprev: Vec<Vec<PatCell<'p>>> = prev
                        .iter()
                        .filter_map(|row| match &row[0] {
                            PatCell::Wild => {
                                Some(row[1..].to_vec())
                            }
                            PatCell::Pat(pp) => (cell_text(pp)
                                == ctext)
                                .then(|| row[1..].to_vec()),
                        })
                        .collect();
                    if nprev.is_empty() {
                        return false;
                    }
                    self.cells_cover(rest_types, c_rest, &nprev)
                }
            }
        }
    }

    pub(crate) fn variant_row<'p>(
        &self,
        pattern: &'p Pattern,
        enum_name: &str,
        variant: &str,
        fields: usize,
    ) -> Option<Vec<PatCell<'p>>> {
        match pattern {
            Pattern::Wildcard | Pattern::Bind { .. } => {
                Some(vec![PatCell::Wild; fields])
            }
            Pattern::Literal(e) => {
                let (en, vn) = member_variant(e)?;
                (en == enum_name
                    && vn == variant
                    && fields == 0)
                    .then(Vec::new)
            }
            Pattern::VariantWith {
                base,
                variant: vn,
                args,
                ..
            } => {
                if vn.as_str() == variant
                    && matches!(
                        &base.kind,
                        ExprKind::Name(en) if en == enum_name
                    )
                {
                    Some(variant_arg_cells(args, fields))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(crate) fn variant_covered(
        &self,
        enum_name: &str,
        variant: &str,
        arms: &[&Pattern],
    ) -> bool {
        let fields: Vec<Ty> = self
            .payload(enum_name, variant)
            .map(|fs| fs.iter().map(|(_, t)| t.clone()).collect())
            .unwrap_or_default();
        let candidate = vec![PatCell::Wild; fields.len()];
        let prev: Vec<Vec<PatCell<'_>>> = arms
            .iter()
            .filter_map(|p| {
                self.variant_row(p, enum_name, variant, fields.len())
            })
            .collect();
        self.cells_cover(&fields, &candidate, &prev)
    }

    pub(crate) fn pattern_useful(
        &self,
        ty: &Ty,
        pattern: &Pattern,
        prev: &[&Pattern],
    ) -> bool {
        let candidate = [pat_cell(pattern)];
        let rows: Vec<Vec<PatCell<'_>>> =
            prev.iter().map(|p| vec![pat_cell(p)]).collect();
        !self.cells_cover(
            std::slice::from_ref(ty),
            &candidate,
            &rows,
        )
    }
}

/// Suggests using the `~` suffix shorthand for missing optional struct-literal fields.
pub(crate) fn absent_help(declared: &[(String, Ty)], missing: &[&str]) -> Option<String> {
    let absent: Vec<String> = missing
        .iter()
        .filter(|m| {
            declared
                .iter()
                .any(|(n, t)| n == *m && matches!(t, Ty::Optional(..)))
        })
        .map(|m| format!("`{m}~`"))
        .collect();
    (!absent.is_empty()).then(|| {
        format!("a field left empty is named so: \
                 {}", absent.join(", "))
    })
}

impl<'a> Checker<'a> {
    /// Returns the declared payload fields of an enum variant, if any.
    pub(crate) fn payload(
        &self,
        enum_name: &str,
        variant: &str,
    ) -> Option<&Vec<(String, Ty)>> {
        self.payloads.get(&format!("{enum_name}.{variant}"))
    }

    /// Checks construction of a payload variant such as `Answer::Later { days = 3 }`.
    pub(crate) fn variant_lit(
        &mut self,
        base: &Expr,
        variant: &str,
        span: Span,
        written: &[(String, Span, Expr)],
    ) -> Option<Ty> {
        let owner = match &base.kind {
            ExprKind::Name(e) => format!("{e}.{variant}"),
            _ => variant.to_string(),
        };
        self.note_unset(written, &owner);
        let ExprKind::Name(enum_name) = &base.kind else {
            self.sink.error(
                codes::E4011,
                "an enum is expected left of `::`",
                base.span,
            );
            return None;
        };
        let Some(variants) = self.enums.get(enum_name) else {
            self.sink.error(
                codes::E4011,
                format!("`{enum_name}` is not an enum"),
                base.span,
            );
            return None;
        };
        if !variants.iter().any(|v| v == variant) {
            let mut said = Diagnostic::error(
                codes::E4011,
                format!("`{enum_name}` has no variant `{variant}`"),
                span,
            )
            .with_note(format!("one of: {}", variants.join(", ")));
            let fixed = crate::names::lower_name(variant);
            if variants.iter().any(|v| v == &fixed) {
                said = said.with_help(format!(
                    "write `{enum_name}::{fixed}`"
                ));
            }
            self.sink.push(said);
            return None;
        }
        let Some(declared) = self.payload(enum_name, variant).cloned()
        else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4011,
                    format!("variant `{variant}` carries no data"),
                    span,
                )
                .with_note("it is written by name: `Enum::Variant`"),
            );
            return None;
        };
        self.named_fields(&declared, written, span, variant);
        Some(Ty::Enum(enum_name.clone()))
    }

    /// Checks named fields against declared fields using the same rules as struct
    /// literals: all required fields present, no duplicates, no unknown fields.
    /// Variant payloads do not have default values.
    pub(crate) fn named_fields(
        &mut self,
        declared: &[(String, Ty)],
        written: &[(String, Span, Expr)],
        span: Span,
        what: &str,
    ) {
        let mut seen: Vec<&str> = Vec::new();
        for (field, field_span, value) in written {
            match declared.iter().find(|(n, _)| n == field) {
                Some((_, want)) => {
                    if seen.contains(&field.as_str()) {
                        self.sink.error(
                            codes::E4014,
                            format!("field `{field}` is named twice"),
                            *field_span,
                        );
                    }
                    seen.push(field);
                    if let Some(actual) =
                        self.expr(value, Some(want))
                    {
                        if !self.takes(&actual, want, value.id, value.span) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4001,
                                    format!(
                                        "field `{field}` of type \
                                             `{}` is assigned `{}`",
                                        want.name(),
                                        actual.name()
                                    ),
                                    value.span,
                                )
                                .with_note(
                                    "the language has no implicit \
                                            conversions",
                                ),
                            );
                        }
                    }
                }
                None => {
                    self.sink.error(
                        codes::E4010,
                        format!("`{what}` has no field `{field}`"),
                        *field_span,
                    );
                    self.expr(value, None);
                }
            }
        }
        let missing: Vec<&str> = declared
            .iter()
            .map(|(n, _)| n.as_str())
            .filter(|n| !seen.contains(n))
            .collect();
        if !missing.is_empty() {
            let mut said = Diagnostic::error(
                codes::E4013,
                format!("fields not named: {}", missing.join(", ")),
                span,
            )
            .with_note(
                "a variant is built whole: everything must be named",
            );
            if let Some(help) = absent_help(declared, &missing) {
                said = said.with_help(help);
            }
            self.sink.push(said);
        }
    }

    /// Checks a destructuring variant pattern such as `Answer::Later(days)` and
    /// returns the bound names and types for the enclosing `match` arm.
    pub(crate) fn bind_pattern_scope(
        &mut self,
        bound: Vec<(String, Ty, Span)>,
        kind: BindKind,
    ) {
        let mut seen: Vec<String> = Vec::new();
        for (name, ty, at) in bound {
            if seen.contains(&name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!("name `{name}` is bound twice in \
                                 pattern"),
                        at,
                    )
                    .with_note(
                        "every bound name in a pattern must be \
                         distinct",
                    ),
                );
                continue;
            }
            seen.push(name.clone());
            if self.lookup(&name).is_some() {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3004,
                        format!("name `{name}` shadows an outer one"),
                        at,
                    )
                    .with_label("this name hides an outer one")
                    .with_note(
                        "choose another name: a pattern binding cannot \
                         use `shadow`",
                    ),
                );
            }
            self.bind_here(&name, ty, kind);
        }
    }

    /// Checks a data pattern, binding new variables only in contexts that allow
    /// pattern bindings (`match` and `[...]` slots).
    pub(crate) fn check_pattern(
        &mut self,
        pattern: &Pattern,
        subject: Option<&Ty>,
        through: Option<&Ty>,
        bind_allowed: bool,
    ) -> Vec<(String, Ty, Span)> {
        match pattern {
            Pattern::Wildcard
            | Pattern::Absent(_)
            | Pattern::Typed { .. }
            | Pattern::Unit(_)
            | Pattern::Fault { .. } => Vec::new(),
            Pattern::Bind { id, name, span } => {
                if !bind_allowed {
                    return Vec::new();
                }
                let Some(subj) = subject else {
                    return Vec::new();
                };
                let ty = match through {
                    Some(src) => {
                        if self.layout.is_boxed_field(src.behind(), subj) {
                            let at = *span;
                            self.boxed_field_refused(name, at);
                            return Vec::new();
                        }
                        let t = self.through(src, subj.clone());
                        self.name_ref(&t, *id);
                        t
                    }
                    None => subj.clone(),
                };
                self.typed.insert(*id, ty.clone());
                vec![(name.clone(), ty, *span)]
            }
            Pattern::Range { id, start, end, span } => {
                let place = match subject {
                    Some(Ty::Int(w)) => Some(Ty::Range(*w)),
                    _ => None,
                };
                let r = self.range_value(
                    start,
                    end.as_deref(),
                    place.as_ref(),
                    *span,
                );
                if let Some(Ty::Range(w)) = r {
                    self.typed.insert(*id, Ty::Range(w));
                    if let Some(want) = subject
                        && *want != Ty::Int(w)
                    {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4035,
                                format!(
                                    "pattern of type `{}`, but the \
                                     subject is `{}`",
                                    Ty::Int(w).name(),
                                    want.name()
                                ),
                                *span,
                            )
                            .with_note(
                                "the language has no implicit \
                                 conversions",
                            ),
                        );
                    }
                }
                Vec::new()
            }
            Pattern::Record {
                id,
                name,
                name_span,
                fields,
                rest,
                span,
            } => self.record_pattern(
                *id,
                name,
                *name_span,
                fields,
                *rest,
                *span,
                subject,
                through,
                bind_allowed,
            ),
            Pattern::VariantWith {
                id,
                base,
                variant,
                variant_span,
                args,
            } => self.variant_pattern_with(
                *id,
                base,
                variant,
                *variant_span,
                args,
                subject,
                through,
                bind_allowed,
            ),
            Pattern::Literal(v) => {
                if !pattern_atom_ok(v) {
                    let diag = if matches!(
                        v.kind,
                        ExprKind::Binary {
                            op: BinOp::BitOr,
                            ..
                        }
                    ) {
                        Diagnostic::error(
                            codes::E7011,
                            "operator `|` is not allowed in a `match` \
                             pattern",
                            v.span,
                        )
                        .with_note("patterns are not joined with `|`")
                        .with_help(
                            "write a separate branch for each value",
                        )
                    } else {
                        Diagnostic::error(
                            codes::E7011,
                            "operators are not allowed in a `match` \
                             pattern",
                            v.span,
                        )
                        .with_note(
                            "a pattern matches a literal, constant, \
                             variant, range, binding, or `_`",
                        )
                    };
                    self.sink.push(diag);
                } else if let Some(t) = self.expr(v, subject)
                    && let Some(want) = subject
                {
                    if t != *want {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4035,
                                format!(
                                    "pattern of type `{}`, but the \
                                     subject is `{}`",
                                    t.name(),
                                    want.name()
                                ),
                                v.span,
                            )
                            .with_note(
                                "the language has no implicit conversions",
                            ),
                        );
                    } else if !matches!(&v.kind, ExprKind::Member { base, .. }
                        if matches!(t, Ty::Enum(_)) && self.resolution.use_at(base.span).is_none())
                    {
                        self.require_equatable(&t, v.span);
                    }
                }
                Vec::new()
            }
        }
    }
}

/// Returns whether an expression is a valid pattern atom: literal (including
/// negated numbers), constant name, `Enum::Variant` / `mod::CONST`, or `empty`.
pub(crate) fn pattern_atom_ok(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Empty
        | ExprKind::Name(_)
        | ExprKind::Str(_)
        | ExprKind::VariantLit { .. } => true,
        ExprKind::Member { base, .. } => {
            matches!(
                base.kind,
                ExprKind::Name(_) | ExprKind::Member { .. }
            )
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            value,
        } => matches!(
            value.kind,
            ExprKind::Int(_)
                | ExprKind::Dec(_)
                | ExprKind::Float(_)
                | ExprKind::Name(_)
                | ExprKind::Member { .. }
        ),
        _ => false,
    }
}

impl<'a> Checker<'a> {
    pub(crate) fn record_pattern(
        &mut self,
        id: NodeId,
        name: &str,
        name_span: Span,
        fields: &[FieldPattern],
        rest: bool,
        span: Span,
        subject: Option<&Ty>,
        through: Option<&Ty>,
        bind_allowed: bool,
    ) -> Vec<(String, Ty, Span)> {
        let Some(info) = self.types.get(name) else {
            self.sink.error(
                codes::E4002,
                format!("unknown type `{name}`"),
                name_span,
            );
            return Vec::new();
        };
        let mut type_args = Vec::new();
        if let Some(want) = subject {
            let ok = match want {
                Ty::Data(w, args) if w == name => {
                    type_args = args.clone();
                    true
                }
                Ty::Cell(w) if w == name => true,
                _ => false,
            };
            if !ok {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4035,
                        format!(
                            "pattern about `{name}`, but the subject \
                             is `{}`",
                            want.name()
                        ),
                        name_span,
                    )
                    .with_note(
                        "the language has no implicit conversions",
                    ),
                );
                return Vec::new();
            }
        }
        let owner_ty = subject.cloned().unwrap_or_else(|| {
            Ty::Data(name.to_string(), type_args.clone())
        });
        let owner_through = through.map(|src| match src {
            Ty::MutRef(_) => Ty::MutRef(Box::new(owner_ty.clone())),
            _ => Ty::Ref(Box::new(owner_ty.clone())),
        });
        if let Some(want) = subject {
            let pattern_ty =
                owner_through.as_ref().unwrap_or(want).clone();
            self.typed.insert(id, pattern_ty);
        }
        let subst: HashMap<String, Ty> = info
            .generics
            .iter()
            .cloned()
            .zip(type_args)
            .collect();
        let declared: Vec<(String, Ty)> = info
            .fields
            .iter()
            .map(|(n, t, _)| (n.clone(), Self::substitute(t, &subst)))
            .collect();
        let mut seen_fields: Vec<String> = Vec::new();
        let mut bound = Vec::new();
        for f in fields {
            if seen_fields.contains(&f.name) {
                self.sink.error(
                    codes::E3003,
                    format!(
                        "field `{}` appears twice in pattern",
                        f.name
                    ),
                    f.name_span,
                );
                continue;
            }
            seen_fields.push(f.name.clone());
            let Some((_, field_ty)) =
                declared.iter().find(|(n, _)| *n == f.name)
            else {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4010,
                        format!("`{name}` has no field `{}`", f.name),
                        f.name_span,
                    )
                    .with_note(
                        "check the field name in the type declaration",
                    ),
                );
                continue;
            };
            let field_pat_ty = match owner_through.as_ref() {
                Some(src) => self.through(src, field_ty.clone()),
                None => field_ty.clone(),
            };
            self.typed.insert(f.id, field_pat_ty);
            let mut sub = self.check_pattern(
                &f.pattern,
                Some(field_ty),
                owner_through.as_ref(),
                bind_allowed,
            );
            bound.append(&mut sub);
        }
        if !rest && seen_fields.len() < declared.len() {
            self.sink.push(
                Diagnostic::error(
                    codes::E4016,
                    format!(
                        "`{name}` has {} fields, but {} named",
                        declared.len(),
                        seen_fields.len()
                    ),
                    span,
                )
                .with_note(
                    "list every field or add `, ..` to ignore the \
                     rest",
                ),
            );
        }
        bound
    }

    pub(crate) fn variant_pattern_with(
        &mut self,
        id: NodeId,
        base: &Expr,
        variant: &str,
        span: Span,
        args: &[Pattern],
        subject: Option<&Ty>,
        through: Option<&Ty>,
        bind_allowed: bool,
    ) -> Vec<(String, Ty, Span)> {
        let ExprKind::Name(enum_name) = &base.kind else {
            self.sink.error(
                codes::E4011,
                "an enum is expected left of `::`",
                base.span,
            );
            return Vec::new();
        };
        if let Some(subject) = subject {
            let mismatch = match subject {
                Ty::Enum(want) => want != enum_name,
                _ => true,
            };
            if mismatch {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4035,
                        format!(
                            "pattern about `{enum_name}`, but the \
                                 subject is `{}`",
                            subject.name()
                        ),
                        base.span,
                    )
                    .with_note(
                        "the language has no implicit \
                        conversions",
                    ),
                );
                return Vec::new();
            }
        }
        let Some(declared) = self.payload(enum_name, variant).cloned()
        else {
            let mut said = Diagnostic::error(
                codes::E4011,
                format!("variant `{variant}` carries no data"),
                span,
            )
            .with_note(
                "an extracting pattern exists only for a variant \
                        with data",
            );
            if let Some(variants) = self.enums.get(enum_name) {
                let fixed = crate::names::lower_name(variant);
                if variants.iter().any(|v| v == &fixed) {
                    said = said.with_help(format!(
                        "write `{enum_name}::{fixed}`"
                    ));
                }
            }
            self.sink.push(said);
            return Vec::new();
        };
        let field_names: Vec<String> =
            declared.iter().map(|(n, _)| n.clone()).collect();
        self.notes.variant_fields.insert(id, field_names);
        if args.len() != declared.len() {
            self.sink.push(
                Diagnostic::error(
                    codes::E4016,
                    format!(
                        "`{variant}` has {} fields, but {} are named",
                        declared.len(),
                        args.len()
                    ),
                    span,
                )
                .with_note("extract everything or nothing"),
            );
            return Vec::new();
        }
        let enum_ty = Ty::Enum(enum_name.clone());
        let variant_through = through.map(|src| match src {
            Ty::MutRef(_) => Ty::MutRef(Box::new(enum_ty.clone())),
            _ => Ty::Ref(Box::new(enum_ty.clone())),
        });
        if let Some(t) = &variant_through {
            self.typed.insert(id, t.clone());
        }
        let mut bound = Vec::new();
        for (arg, (declared_name, ty)) in args.iter().zip(declared.iter()) {
            match arg {
                Pattern::Bind { id: arg_id, name, span: at } if bind_allowed => {
                    if name != declared_name {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4010,
                                format!(
                                    "`{variant}` has field \
                                     `{declared_name}` here"
                                ),
                                *at,
                            )
                            .with_note(
                                "names in a pattern are field names and \
                                 cannot be renamed",
                            ),
                        );
                        continue;
                    }
                    let final_ty = match through {
                        Some(src) => {
                            if self.layout.is_boxed_field(&enum_ty, ty) {
                                self.boxed_field_refused(name, *at);
                                continue;
                            }
                            let t = self.through(src, ty.clone());
                            self.name_ref(&t, *arg_id);
                            t
                        }
                        None => ty.clone(),
                    };
                    self.typed.insert(*arg_id, final_ty.clone());
                    bound.push((name.clone(), final_ty, *at));
                }
                _ => {
                    if let Some(arg_id) = arg_node_id(arg) {
                        self.typed.insert(arg_id, ty.clone());
                    }
                    let mut sub = self.check_pattern(
                        arg,
                        Some(ty),
                        variant_through.as_ref(),
                        bind_allowed,
                    );
                    bound.append(&mut sub);
                }
            }
        }
        bound
    }
}

pub(crate) fn arg_node_id(pattern: &Pattern) -> Option<NodeId> {
    match pattern {
        Pattern::Literal(e) => Some(e.id),
        Pattern::Range { id, .. }
        | Pattern::Fault { id, .. }
        | Pattern::Bind { id, .. }
        | Pattern::VariantWith { id, .. }
        | Pattern::Record { id, .. }
        | Pattern::Typed { id, .. } => Some(*id),
        Pattern::Absent(_) | Pattern::Unit(_) | Pattern::Wildcard => None,
    }
}

impl<'a> Checker<'a> {
    /// Checks exhaustiveness of a `match` over an enum.
    ///
    /// Because enums list a finite set of variants, exhaustiveness is achievable
    /// without a wildcard `_`. Omitting `_` ensures adding a new variant flags
    /// every `match` site that needs updating.
    pub(crate) fn enum_exhaustive(
        &mut self,
        subject: Option<&Ty>,
        covered: &[String],
        wildcard: bool,
        span: Span,
    ) {
        if wildcard {
            return;
        }
        let Some(Ty::Enum(name)) = subject else {
            return;
        };
        let Some(variants) = self.enums.get(name) else {
            return;
        };
        let missing: Vec<&str> = variants
            .iter()
            .map(|v| v.as_str())
            .filter(|v| !covered.iter().any(|c| c == v))
            .collect();
        if missing.is_empty() {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E7001,
                format!(
                    "the match is incomplete: not covered {}",
                    missing.join(", ")
                ),
                span,
            )
            .with_note(format!(
                "`{name}` has {} variants, and all must be named",
                variants.len()
            )),
        );
    }
}
