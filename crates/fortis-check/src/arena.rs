use super::*;

impl<'a> Checker<'a> {
    /// Whether `ty` holds a kind of view that is made only by an arena or by hand.
    fn holds_arena_view(&self, ty: &Ty) -> bool {
        reaches(ty, self.types, self.payloads, &|t| {
            matches!(
                t,
                Ty::Span(_)
                    | Ty::MutSpan(_)
                    | Ty::Arena
                    | Ty::Ptr(_)
                    | Ty::MutPtr(_)
            )
        })
    }

    /// Views that die with the arena. A fault's `Ref` is followed to its owner instead.
    fn arena_bound(&self, ty: &Ty) -> bool {
        carried(ty, &self.tables()) == Carries::View
            && (!is_fallible_view(ty, &self.tables())
                || self.holds_arena_view(ty))
    }

    /// Name of the place that `root` leads to, if it outlives the current arena
    /// body. A reference is judged by the place it was made from; an unknown one
    /// counts as outside.
    fn outside_arena(&self, mut root: BindingId) -> Option<&str> {
        loop {
            let binding = self.resolution.binding(root)?;
            let handle = self.lookup(&binding.name).is_none_or(|b| {
                matches!(
                    b.ty,
                    Ty::Ref(_) | Ty::MutRef(_) | Ty::Ptr(_) | Ty::MutPtr(_)
                )
            });
            if !handle {
                let inside = self.arena_body.is_some_and(|body| {
                    body.file == binding.span.file
                        && body.start <= binding.span.start
                        && binding.span.end <= body.end
                });
                return (!inside).then_some(&binding.name);
            }
            match self.mut_aliases.get(&root) {
                Some(target) if target.root != root => root = target.root,
                _ => return Some(&binding.name),
            }
        }
    }

    /// Checks whether storing a view into the place rooted at `root` takes it out
    /// of the current arena. Shared by assignments and method calls; a place
    /// declared inside the arena body dies with the arena.
    pub(crate) fn escapes_arena(
        &mut self,
        value: &Ty,
        root: Option<BindingId>,
        span: Span,
    ) {
        if self.in_arena == 0 || !self.arena_bound(value) {
            return;
        }
        let Some(place) = root.map_or(Some("state"), |r| self.outside_arena(r))
        else {
            return;
        };
        self.sink.push(
            Diagnostic::error(
                codes::E5003,
                format!(
                    "`{}` does not outlive the arena: place \
                     `{place}` is declared outside",
                    value.name()
                ),
                span,
            )
            .with_note(
                "a view can only be put where it is declared inside \
                 the arena",
            ),
        );
    }

    /// Rejects `return` or `?` that takes an arena view out of the arena body.
    pub(crate) fn leaves_arena(&mut self, value: &Ty, by: &str, span: Span) {
        if self.in_arena == 0 || !self.arena_bound(value) {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E5003,
                format!(
                    "`{}` does not outlive the arena: `{by}` takes \
                     it outside",
                    value.name()
                ),
                span,
            )
            .with_note("a copy can be taken out: `a.copy_out(s)`"),
        );
    }

    /// Applies `leaves_arena` to a fault, unless a `match` block opened inside
    /// the arena receives it. A `Ref` in a fault is followed to its owner instead.
    pub(crate) fn fault_leaves_arena(&mut self, fault: &Ty, span: Span) {
        let stays = self
            .undo_frames
            .last()
            .is_some_and(|frame| frame.arenas == self.in_arena);
        if !stays && self.holds_arena_view(fault) {
            self.leaves_arena(fault, "?", span);
        }
    }

    /// Checks a block match arm in its own scope, using its trailing expression as
    /// the arm value. Arms that diverge on all paths do not constrain the joined type;
    /// a trailing `;` where a value is expected triggers `E4028`.
    pub(crate) fn block_value(
        &mut self,
        b: &Block,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        self.scopes.push(HashMap::new());
        let (rest, tail) = match b.statements.split_last() {
            Some((Stmt::Expr(e), rest)) if b.tail => (rest, Some(e)),
            _ => (&b.statements[..], None),
        };
        for st in rest {
            self.statement(st);
        }
        let value = match tail {
            Some(e) => self.expr(e, expected),
            None if always_leaves(&b.statements) => None,
            None => {
                if let Some(want) = expected {
                    if *want != Ty::Unit {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4028,
                                format!(
                                    "this arm gives no `{}`",
                                    want.name()
                                ),
                                b.span,
                            )
                            .with_note(
                                "the last line ends in `;`: remove it \
                                 to answer",
                            ),
                        );
                    }
                }
                Some(Ty::Unit)
            }
        };
        self.scopes.pop();
        value
    }

    pub(crate) fn arena(&mut self, a: &ArenaExpr) -> Option<Ty> {
        self.notes.sites.note(a.site.span, Reason::ArenaExhausted);
        let cap = self.expr(&a.cap, Some(&Ty::Resource));
        if let Some(t) = &cap {
            if *t != Ty::Resource {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "capacity has type `Resource`, not `{}`",
                            t.name()
                        ),
                        a.cap.span,
                    )
                    .with_note(
                        "the first arena argument is capacity: \
                            `bytes(4096)`",
                    ),
                );
            }
        }
        let site = self.expr(&a.site, Some(&Ty::Str));
        if let Some(t) = &site {
            if *t != Ty::Str {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "the site label is a string, but here it \
                                is `{}`",
                            t.name()
                        ),
                        a.site.span,
                    )
                    .with_note(
                        "the second arena argument is the \
                        site label",
                    ),
                );
            }
        }
        self.scopes.push(HashMap::new());
        self.bind_here(&a.binding, Ty::Arena, BindKind::Other);
        self.in_arena += 1;
        let kept_body = self.arena_body.replace(a.body.span);
        let (rest, tail) = match a.body.statements.split_last() {
            Some((Stmt::Expr(e), rest)) if a.body.tail => {
                (rest, Some(e))
            }
            _ => (&a.body.statements[..], None),
        };
        for st in rest {
            self.statement(st);
        }
        let value = match tail {
            Some(e) => self.expr(e, None).unwrap_or(Ty::Unit),
            None => Ty::Unit,
        };
        self.in_arena -= 1;
        self.arena_body = kept_body;
        self.scopes.pop();
        if self.arena_bound(&value) {
            let span = tail.map(|e| e.span).unwrap_or(a.binding_span);
            self.sink.push(
                Diagnostic::error(
                    codes::E5003,
                    format!(
                        "`{}` does not outlive the arena",
                        value.name()
                    ),
                    span,
                )
                .with_note("a copy can be taken out: `a.copy_out(s)`"),
            );
            return None;
        }
        Some(value)
    }

    /// Checks built-in methods on arenas and arena views.
    pub(crate) fn arena_method(
        &mut self,
        owner: &Ty,
        name: &str,
        span: Span,
        args: &[Expr],
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        match (owner, name) {
            (Ty::Arena, "alloc") => {
                let [value] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`alloc` takes one value".to_string(),
                        span,
                    );
                    return None;
                };
                let wanted = match expected {
                    Some(Ty::Span(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let t = self.expr(value, wanted)?;
                let tables = self.tables();
                if let Some(issue) =
                    capabilities::arena_issue(&t, &tables)
                {
                    self.sink.push(issue.diagnostic(&t, value.span));
                    return None;
                }
                Some(Ty::Span(Box::new(t)))
            }
            (Ty::Arena, "alloc_zeroed") => {
                let [count] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`alloc_zeroed` takes a number of slots"
                            .to_string(),
                        span,
                    );
                    return None;
                };
                self.expr(
                    count,
                    Some(&Ty::Int(IntWidth::signed(64))),
                );
                match expected {
                    Some(Ty::MutSpan(item)) => {
                        if !has_zero(item) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4001,
                                    format!(
                                        "`{}` has no zero",
                                        item.name()
                                    ),
                                    span,
                                )
                                .with_note(
                                    "integers, floats, decimals and \
                                     bytes have a zero; put the rest \
                                     yourself",
                                ),
                            );
                            return None;
                        }
                        Some(Ty::MutSpan(item.clone()))
                    }
                    _ => {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4024,
                                "zeros have nowhere to take their \
                                    type from",
                                span,
                            )
                            .with_note(
                                "declare the view: `as mut \
                                    MutSpan<u8>`",
                            ),
                        );
                        None
                    }
                }
            }
            (Ty::Arena, "copy_out") => {
                let [view] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`copy_out` takes one view".to_string(),
                        span,
                    );
                    return None;
                };
                match self.expr(view, None)? {
                    Ty::Span(item) | Ty::MutSpan(item) => {
                        Some(Ty::List(item))
                    }
                    other => {
                        self.sink.error(
                            codes::E5014,
                            format!(
                                "a view can be copied, but this is \
                                    `{}`",
                                other.name()
                            ),
                            view.span,
                        );
                        None
                    }
                }
            }
            (Ty::Span(item) | Ty::MutSpan(item), "get") => {
                let [at] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`get` takes one place".to_string(),
                        span,
                    );
                    return None;
                };
                self.expr(
                    at,
                    Some(&Ty::Int(IntWidth::signed(64))),
                );
                Some(Ty::optional(item.clone()))
            }
            (Ty::MutSpan(item), "set") => {
                let [at, value] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`set` takes a place and a value".to_string(),
                        span,
                    );
                    return None;
                };
                self.expr(
                    at,
                    Some(&Ty::Int(IntWidth::signed(64))),
                );
                let want = (**item).clone();
                let got = self.expr(value, Some(&want));
                self.same_type(&Some(want), &got, value.span);
                Some(Ty::optional(Ty::Unit))
            }
            (Ty::Span(_), "set") => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5012,
                        "`Span` cannot be written",
                        span,
                    )
                    .with_note("declare a `MutSpan` for writing"),
                );
                None
            }
            _ => {
                let has = match owner {
                    Ty::Arena => {
                        "there are `alloc`, `alloc_zeroed` and \
                            `copy_out`"
                    }
                    Ty::MutSpan(_) => "there are `get` and `set`",
                    _ => "there is `get`",
                };
                self.sink.push(
                    Diagnostic::error(
                        codes::E4012,
                        format!(
                            "`{}` has no method `{name}`",
                            owner.name()
                        ),
                        span,
                    )
                    .with_note(has),
                );
                None
            }
        }
    }
}
