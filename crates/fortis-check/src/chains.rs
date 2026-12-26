use super::*;

impl<'a> Checker<'a> {
    /// Checks a block-bearing pipeline step.
    ///
    /// The block gets its own scope with immutable parameters typed from the receiver,
    /// and its tail expression is the block result.
    pub(crate) fn chain_call(
        &mut self,
        base: &Expr,
        op: ChainOp,
        at: Span,
        block: &InlineBlock,
    ) -> Option<Ty> {
        if op == ChainOp::Then
            && let ExprKind::MethodCall {
                base: first,
                name,
                name_span,
                args,
            } = &base.kind
            && name == "with"
        {
            let owner = self.expr(first, None)?;
            let Ty::Optional(a) = &owner else {
                let t = self.method_on(
                    &owner, first, name, *name_span, args, None,
                )?;
                return self.then_step(&t, at, block);
            };
            let b = self.with_other(args, *name_span)?;
            if block.params.len() != 2 {
                self.block_arity(
                    at,
                    "after `.with(...)`, `.then` takes two \
                     parameters: `{ |a, b| ... }`",
                );
                return None;
            }
            let params = [(**a).clone(), b];
            return self.then_result(block, &params);
        }
        let owner = self.expr(base, None)?;
        if op == ChainOp::Then
            && matches!(owner, Ty::Ref(_) | Ty::MutRef(_))
        {
            return self.then_through(&owner, at, block);
        }
        let owner = owner.behind().clone();
        match op {
            ChainOp::Then => self.then_step(&owner, at, block),
            ChainOp::When => {
                let owner = self.when_owner(owner, base);
                let Ty::Optional(inner) = &owner else {
                    unreachable!("wrapped above");
                };
                if block.params.len() != 1 {
                    self.block_arity(
                        at,
                        "`.when` takes a block with one parameter: \
                         `{ |v| ... }`",
                    );
                    return None;
                }
                let params = [(**inner).clone()];
                self.condition_block(block, &params, "when")?;
                Some(owner)
            }
            ChainOp::OrElse => {
                let Ty::Optional(inner) = &owner else {
                    return self.not_optional(&owner, "or_else", at);
                };
                if !block.params.is_empty() {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4008,
                            "`.or_else` takes a block without \
                             parameters",
                            at,
                        )
                        .with_label("this step")
                        .with_note(
                            "the block runs when there is no value: \
                             there is nothing to name",
                        )
                        .with_help(
                            "show the reason in a string: \
                             `.or_else { \"нет: {~}\" }`",
                        ),
                    );
                    return None;
                }
                self.replacement_block(block, &[], inner)?;
                Some((**inner).clone())
            }
        }
    }

    /// Checks `.then` on a single optional receiver.
    pub(crate) fn then_step(
        &mut self,
        owner: &Ty,
        at: Span,
        block: &InlineBlock,
    ) -> Option<Ty> {
        let Ty::Optional(inner) = owner else {
            return self.not_optional(owner, "then", at);
        };
        if block.params.len() != 1 {
            self.block_arity(
                at,
                if block.params.len() == 2 {
                    "`.then` with two parameters follows `.with(...)`"
                } else {
                    "`.then` takes a block with one parameter: \
                     `{ |v| ... }`"
                },
            );
            return None;
        }
        self.then_result(block, &[(**inner).clone()])
    }

    /// Computes the return type of `.then`: always exactly one `~` layer over `U`,
    /// where `U` is unwrapped from the block's result type (`X` or `~X`).
    pub(crate) fn then_result(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
    ) -> Option<Ty> {
        let r = self.step_block(block, params, None)?;
        Some(match r {
            Ty::Optional(_) => r,
            other => Ty::Optional(Box::new(other)),
        })
    }

    /// Checks the `other` argument of `.with`, which must be an optional `~B`.
    pub(crate) fn with_other(&mut self, args: &[Expr], at: Span) -> Option<Ty> {
        let [other] = args else {
            self.sink.error(
                codes::E4009,
                "`.with` takes one value".to_string(),
                at,
            );
            return None;
        };
        let t = self.expr(other, None)?;
        let Ty::Optional(b) = t else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4007,
                    format!(
                        "`.with` joins values that may be absent, but \
                         this is `{}`",
                        t.name()
                    ),
                    other.span,
                )
                .with_note(
                    "an ordinary value is passed into the block as it \
                     is",
                ),
            );
            return None;
        };
        Some(*b)
    }

    /// Checks the predicate block of `.when` or `.find`; its result must be `bool`.
    pub(crate) fn condition_block(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        step: &str,
    ) -> Option<()> {
        self.next_frame = Some(Err("the condition has not decided \
                                    yet"));
        let t = self.step_block(block, params, Some(&Ty::Bool))?;
        if t != Ty::Bool {
            self.sink.push(
                Diagnostic::error(
                    codes::E4020,
                    format!(
                        "the block of `.{step}` gives `bool`, but \
                         this is `{}`",
                        t.name()
                    ),
                    block.body.span,
                )
                .with_note(
                    "compare inside the block: `{ |v| v > 0 }`",
                ),
            );
            return None;
        }
        Some(())
    }

    /// Checks list search methods: `find`, `any`, and `count`.
    ///
    /// Accepts a value (`==`), a range (membership), or a predicate block with a
    /// block-scoped element binding. Returns `~T`, `bool`, or `int` respectively.
    pub(crate) fn search_call(
        &mut self,
        base: &Expr,
        op: SearchOp,
        at: Span,
        whole: Span,
        head: &SearchHead,
    ) -> Option<Ty> {
        let owner = self.expr(base, None)?;
        let item = match (op, &owner) {
            (_, Ty::List(item)) => item,
            (SearchOp::Any | SearchOp::Count, Ty::Ref(inner) | Ty::MutRef(inner)) => {
                if let Ty::List(item) = &**inner {
                    item
                } else {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4012,
                            format!("`{}` has no search \
                                     `{}`", owner.name(), op.name()),
                            at,
                        )
                        .with_note("a search walks a list"),
                    );
                    return None;
                }
            }
            (SearchOp::Find, Ty::Ref(inner) | Ty::MutRef(inner))
                if matches!(&**inner, Ty::List(_)) =>
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5015,
                        "what is behind a reference stays with its \
                         owner",
                        base.span,
                    )
                    .with_note("`find` moves the found element out of \
                                the list")
                    .with_help("use `any` or `count` to inspect \
                                through a reference"),
                );
                return None;
            }
            _ => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4012,
                        format!("`{}` has no search \
                                 `{}`", owner.name(), op.name()),
                        at,
                    )
                    .with_note("a search walks a list"),
                );
                return None;
            }
        };
        match head {
            SearchHead::Arg(arg) => {
                if let ExprKind::Range { start, end } = &arg.kind {
                    let r =
                        self.range_value(start, end.as_deref(), None, arg.span);
                    if let Some(Ty::Range(w)) = r {
                        self.typed.insert(
                            (arg.span.file, arg.span.start, arg.span.end),
                            Ty::Range(w),
                        );
                        self.same_type(
                            &Some((**item).clone()),
                            &Some(Ty::Int(w)),
                            arg.span,
                        );
                    }
                } else if let ExprKind::Name(name) = &arg.kind
                    && self.lookup(name).is_none()
                {
                    if let Some((refused, generics_empty, params, result)) =
                        self.functions.get(name.as_str()).map(|sig| {
                            (
                                sig.refused,
                                sig.generics.is_empty(),
                                sig.params.clone(),
                                sig.result.clone(),
                            )
                        })
                    {
                        if !refused {
                            let tables = Tables {
                                enums: self.enums,
                                types: self.types,
                                payloads: self.payloads,
                            };
                            let needs_ref = carries_owned(item, &tables);
                            let ok_sig = generics_empty
                                && params.len() == 1
                                && result.as_ref() == Some(&Ty::Bool);
                            let takes_ref = ok_sig
                                && matches!(
                                    &params[0],
                                    Ty::Ref(inner) if **inner == **item
                                );
                            let takes_val = ok_sig && params[0] == **item;
                            if takes_ref || (takes_val && !needs_ref) {
                                let arg_key = (
                                    arg.span.file,
                                    arg.span.start,
                                    arg.span.end,
                                );
                                self.typed
                                    .insert(arg_key, (**item).clone());
                                if takes_ref {
                                    let ref_key = (
                                        arg.span.file,
                                        arg.span.end,
                                        arg.span.end,
                                    );
                                    self.typed.insert(
                                        ref_key,
                                        Ty::Ref(item.clone()),
                                    );
                                }
                                self.typed.insert(
                                    (at.file, at.start, at.end),
                                    Ty::Bool,
                                );
                                self.notes
                                    .predicates
                                    .insert(arg_key, takes_ref);
                                self.notes.sites.note(
                                    at,
                                    Reason::StackLimitExceeded,
                                );
                            } else if takes_val && needs_ref {
                                self.sink.push(
                                    Diagnostic::error(
                                        codes::E4042,
                                        format!(
                                            "predicate `{name}` takes `{}` \
                                             by ownership",
                                            item.name()
                                        ),
                                        arg.span,
                                    )
                                    .with_help(format!(
                                        "use a reference parameter `Ref<{}>` \
                                         so the search does not consume \
                                         elements",
                                        item.name()
                                    )),
                                );
                            } else {
                                let want = if needs_ref {
                                    format!("(Ref<{}>) as
                                             bool", item.name())
                                } else {
                                    format!("({}) as
                                             bool", item.name())
                                };
                                let got = {
                                    let ps: Vec<String> = params
                                        .iter()
                                        .map(Ty::name)
                                        .collect();
                                    let ret = result
                                        .as_ref()
                                        .map_or("unit".to_string(), Ty::name);
                                    format!("({}) as \
                                             {ret}", ps.join(", "))
                                };
                                self.sink.push(Diagnostic::error(
                                    codes::E4042,
                                    format!(
                                        "predicate `{name}` has type \
                                         `{got}`, expected `{want}`"
                                    ),
                                    arg.span,
                                ));
                            }
                        }
                    } else {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E3001,
                                format!("name `{name}` is not \
                                         declared"),
                                arg.span,
                            )
                            .with_help(format!(
                                "to name the current element, use \
                                 `{}[{name}](...)`",
                                op.name()
                            )),
                        );
                    }
                } else {
                    let t = self.expr(arg, Some(item));
                    if let Some(ty) = &t
                        && key_may_overflow(ty, &self.types)
                    {
                        self.notes.sites.note(
                            whole,
                            Reason::ArithmeticOverflow,
                        );
                    }
                    if let Some(actual) = t
                        && !self.takes(&actual, item, arg.span)
                    {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4001,
                                format!(
                                    "the search rule has type `{}`, \
                                     but the list holds `{}`",
                                    actual.name(),
                                    item.name()
                                ),
                                arg.span,
                            )
                            .with_label(format!(
                                "this is `{}`",
                                actual.name()
                            )),
                        );
                        return None;
                    }
                }
            }
            SearchHead::Pattern { pattern, span } => {
                let key = (span.file, span.start, span.end);
                self.typed.insert(key, (**item).clone());
                self.check_pattern(pattern, Some(item), None, false);
                self.note_pattern_sites(pattern, *span, whole);
            }
            SearchHead::Bind {
                pattern,
                pattern_span,
                cond,
            } => {
                let key = (
                    pattern_span.file,
                    pattern_span.start,
                    pattern_span.end,
                );
                self.typed.insert(key, (**item).clone());
                let bound = self.check_pattern(
                    pattern,
                    Some(item),
                    None,
                    true,
                );
                self.note_pattern_sites(pattern, *pattern_span, whole);
                self.scopes.push(HashMap::new());
                self.bind_pattern_scope(bound, BindKind::StepParam);
                let t = self.expr(cond, Some(&Ty::Bool));
                self.scopes.pop();
                if let Some(t) = t
                    && t != Ty::Bool
                {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4041,
                            format!(
                                "the condition of `.{}` gives `bool`, \
                                 but this is `{}`",
                                op.name(),
                                t.name()
                            ),
                            cond.span,
                        )
                        .with_note(
                            "compare inside the condition: \
                             `find[v](v > 0)`",
                        ),
                    );
                    return None;
                }
            }
        }
        let answer = match op {
            SearchOp::Find => Ty::Optional(item.clone()),
            SearchOp::Any => Ty::Bool,
            SearchOp::Count => Ty::Int(IntWidth::signed(64)),
        };
        Some(answer)
    }

    /// Checks the `.or_else` fallback block using the same target rules as `.or(d)`.
    pub(crate) fn replacement_block(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        want: &Ty,
    ) -> Option<()> {
        self.next_frame = Some(Ok(block.body.span));
        let t = self.step_block(block, params, Some(want))?;
        let tail = match block.body.statements.last() {
            Some(Stmt::Expr(e)) if block.body.tail => Some(e),
            _ => None,
        };
        let at = tail.map_or(block.body.span, |e| e.span);
        if let Some(e) = tail
            && self.static_view(e, &t, want)
        {
            return Some(());
        }
        if !self.takes(&t, want, at) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!(
                        "the replacement has type `{}`, but `{}` is \
                         needed",
                        t.name(),
                        want.name()
                    ),
                    at,
                )
                .with_label(format!("this is `{}`", t.name())),
            );
            return None;
        }
        Some(())
    }

    /// Checks a step block inside its own scope, binding parameters and checking the body.
    pub(crate) fn step_block(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let frame = self
            .next_frame
            .take()
            .unwrap_or(Err("here the value is present"));
        self.frames.push(frame);
        let value = self.step_body(block, params, expected);
        self.frames.pop();
        value
    }

    /// Checks `{~}`, which reads the failure reason of the innermost active frame.
    /// Reports an error if no emptiness frame is active.
    pub(crate) fn reason_shown(&mut self, at: Span) {
        match self.frames.last() {
            Some(Ok(frame)) => {
                let frame = *frame;
                self.typed.insert((at.file, at.start, at.end), Ty::Cause);
                self.typed
                    .insert((frame.file, frame.start, frame.start), Ty::Cause);
                self.notes.shown.insert((frame.file, frame.start, frame.end));
            }
            inner => {
                let label = match inner {
                    Some(Err(label)) => *label,
                    _ => "nothing here handles an absence",
                };
                self.sink.push(
                    Diagnostic::error(
                        codes::E4038,
                        "`{~}` shows why a value is absent",
                        at,
                    )
                    .with_label(label)
                    .with_help(
                        "show the reason where the absence is handled: \
                         `.or_else { \"нет: {~}\" }` or the arm `~ =>
                         ...`",
                    ),
                );
            }
        }
    }

    pub(crate) fn step_body(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let mut seen: Vec<String> = Vec::new();
        for ((name, at), ty) in block.params.iter().zip(params) {
            let key = (at.file, at.start, at.end);
            self.typed.insert(key, ty.clone());
            if seen.contains(name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!("name `{name}` is already bound in \
                                 step"),
                        *at,
                    )
                    .with_note("every step parameter must be \
                                distinct"),
                );
                continue;
            }
            if self.lookup(name).is_some() {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3004,
                        format!("name `{name}` shadows an outer one"),
                        *at,
                    )
                    .with_label("this name hides an outer one")
                    .with_note(
                        "choose another name: a block parameter cannot \
                         use `shadow`",
                    ),
                );
            }
            seen.push(name.clone());
        }
        self.scopes.push(HashMap::new());
        for ((name, _), ty) in block.params.iter().zip(params) {
            self.bind_here(name, ty.clone(), BindKind::StepParam);
        }
        let (rest, tail) = match block.body.statements.split_last() {
            Some((Stmt::Expr(e), rest)) if block.body.tail => {
                (rest, Some(e))
            }
            _ => (&block.body.statements[..], None),
        };
        for st in rest {
            self.statement(st);
        }
        let value = match tail {
            Some(e) => self.expr(e, expected),
            None => Some(Ty::Unit),
        };
        self.scopes.pop();
        value
    }

    pub(crate) fn block_arity(&mut self, at: Span, why: &str) {
        self.sink.push(
            Diagnostic::error(codes::E4008, why.to_string(), at)
                .with_label("this step"),
        );
    }

    /// Wraps a non-optional `.when` receiver into `~T` by one layer; an existing
    /// `~T` receiver keeps its single layer.
    pub(crate) fn when_owner(&mut self, owner: Ty, base: &Expr) -> Ty {
        match owner {
            Ty::Optional(_) => owner,
            plain => {
                let wrapped = Ty::Optional(Box::new(plain));
                self.notes.injections.insert(
                    (base.span.file, base.span.start, base.span.end),
                    wrapped.clone(),
                );
                wrapped
            }
        }
    }

    pub(crate) fn not_optional(
        &mut self,
        owner: &Ty,
        step: &str,
        at: Span,
    ) -> Option<Ty> {
        self.sink.push(
            Diagnostic::error(
                codes::E4007,
                format!(
                    "`.{step}` handles a value that may be absent, \
                     but `{}` is always there",
                    owner.name()
                ),
                at,
            )
            .with_note("there is nothing to handle: use the value"),
        );
        None
    }
}
