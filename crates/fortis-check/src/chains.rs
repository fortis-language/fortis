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
            let Ty::Optional(a, faults) = &owner else {
                let t = self.method_on(
                    &owner, first, name, *name_span, args, None,
                )?;
                return self.then_step(&t, at, block);
            };
            if faults.has_named() {
                self.refuse_named_channel(&owner, "with", *name_span);
                return None;
            }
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
            return self.then_result(block, &params, at);
        }
        let owner = self.expr(base, None)?;
        if op == ChainOp::Then
            && matches!(owner, Ty::Ref(_) | Ty::MutRef(_))
        {
            return self.then_through(&owner, at, block);
        }
        let is_view = matches!(owner, Ty::Ref(_) | Ty::MutRef(_));
        let owner = owner.behind().clone();
        match op {
            ChainOp::Then => self.then_step(&owner, at, block),
            ChainOp::When => {
                if is_view && !matches!(owner, Ty::Optional(..)) {
                    let target = view_text(base);
                    let said = match &target {
                        Some(name) => format!(
                            "what is behind `{name}` stays with its owner"
                        ),
                        None => "what is behind this reference stays with \
                                 its owner"
                            .to_string(),
                    };
                    let can_copy = self.has_copy(&owner)
                        && (owner == Ty::Str || self.copyable(&owner));
                    let help = if can_copy {
                        match &target {
                            Some(name) => {
                                format!("copy it: `{name}.copy()`")
                            }
                            None => "copy it with `.copy()` before \
                                     `.when`"
                                .to_string(),
                        }
                    } else {
                        "test the condition with `match`".to_string()
                    };
                    self.sink.push(
                        Diagnostic::error(codes::E5015, said, base.span)
                            .with_help(help),
                    );
                    return None;
                }
                let owner = self.when_owner(owner, base);
                let Ty::Optional(inner, faults) = &owner else {
                    unreachable!("wrapped above");
                };
                if faults.has_named() {
                    self.refuse_named_channel(&owner, "when", at);
                    return None;
                }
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
                let Ty::Optional(inner, _) = &owner else {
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
                             `.or_else { \"none: {~}\" }`",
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
        let Ty::Optional(inner, faults) = owner else {
            return self.not_optional(owner, "then", at);
        };
        if faults.has_named() {
            self.refuse_named_channel(owner, "then", at);
            return None;
        }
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
        self.then_result(block, &[(**inner).clone()], at)
    }

    /// Computes the return type of `.then`: always exactly one `~` layer over `U`,
    /// where `U` is unwrapped from the block's result type (`X` or `~X`).
    pub(crate) fn then_result(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        at: Span,
    ) -> Option<Ty> {
        let r = self.step_block(block, params, None)?;
        if let Ty::Optional(_, faults) = &r
            && faults.has_named()
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E4006,
                    format!(
                        "the block of `.then` answers `{}`, and a \
                         named fault cannot leave a step",
                        r.name()
                    ),
                    at,
                )
                .with_label("this step keeps only an unnamed fault")
                .with_help(
                    "handle the block's fault inside the block, \
                     or return a plain value",
                ),
            );
            return None;
        }
        Some(match r {
            Ty::Optional(..) => r,
            other => Ty::optional(other),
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
        let Ty::Optional(b, faults) = &t else {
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
        if faults.has_named() {
            self.refuse_named_channel(&t, "with", other.span);
            return None;
        }
        Some((**b).clone())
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

    /// Rejects a sort key that reads the list being sorted: the key is computed
    /// again for each comparison, while the elements change places. The length
    /// stays the same and may be read.
    fn key_reads_sorted(&mut self, base: &Expr, key: &Expr, op: SearchOp) {
        let Some(sorted) = self.place_key_expr(base) else {
            return;
        };
        let mut inner = std::collections::HashSet::new();
        let found = expr_where(key, &mut |e| {
            let base = match &e.kind {
                ExprKind::MethodCall { base, name, .. } if name == "len" => {
                    inner.insert(base.id);
                    return None;
                }
                ExprKind::Member { base, .. }
                | ExprKind::Index { base, .. }
                | ExprKind::Unary { op: UnOp::Deref, value: base } => {
                    Some(base.id)
                }
                ExprKind::Name(_) => None,
                _ => return None,
            };
            let part = inner.contains(&e.id);
            inner.extend(base.filter(|_| part));
            let place = self.place_key_expr(e)?;
            inner.extend(base);
            (!part && place.overlaps(&sorted)).then_some(e.span)
        });
        if let Some(at) = found {
            self.sink.push(
                Diagnostic::error(
                    codes::E5020,
                    format!(
                        "the key of `.{}` reads the list being sorted",
                        op.name()
                    ),
                    at,
                )
                .with_place(base.span, "sorted here")
                .with_note(
                    "the elements change places while keys are compared",
                )
                .with_help("take the value into a variable before the sort"),
            );
        }
    }

    /// Checks list and map actions, including a chain of `keep`/`map`.
    pub(crate) fn search_call(
        &mut self,
        expr_id: NodeId,
        base: &Expr,
        op: SearchOp,
        at: Span,
        whole: Span,
        head: &SearchHead,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        if matches!(op, SearchOp::Sort | SearchOp::SortDescending) {
            return self.sort_call(expr_id, base, op, at, whole, head);
        }
        let mut inner: Vec<(&Expr, SearchOp, Span, &SearchHead)> = Vec::new();
        let mut source_expr = base;
        while let ExprKind::SearchCall {
            base: inner_base,
            op: inner_op,
            op_span: inner_span,
            head: inner_head,
        } = &source_expr.kind
        {
            if matches!(inner_op, SearchOp::Keep | SearchOp::Map) {
                inner.push((source_expr, *inner_op, *inner_span, inner_head));
                source_expr = inner_base;
            } else {
                break;
            }
        }
        inner.reverse();
        let source_ty = self.expr(source_expr, None);
        if inner.is_empty()
            && let SearchHead::Arg(arg) = head
            && let Some(owner) = &source_ty
            && let Ty::Data(n, _) | Ty::Cell(n) | Ty::Addr(n) = owner.behind()
            && self.types.get(n).is_some_and(|i| i.methods.contains_key(op.name()))
        {
            let got = self.method_on(
                owner, base, op.name(), at, std::slice::from_ref(arg), None,
            );
            self.method_instance(expr_id, owner, op.name());
            if let Some(ty) = &got {
                self.typed.insert(expr_id, ty.clone());
            }
            return got;
        }
        let first_op = inner.first().map(|x| x.1).unwrap_or(op);
        let first_head = inner.first().map(|x| x.3).unwrap_or(head);
        let first_pair = matches!(
            first_head,
            SearchHead::Bind { value: Some(_), .. }
        );
        let (_, item, value_ty) = self.walk_source_from(
            source_ty.clone(), source_expr, first_pair, Some(first_op),
        );
        let output_item = match expected {
            Some(Ty::List(t)) => Some(t.as_ref()),
            _ => None,
        };
        // A trailing keep preserves the item produced by the last map.
        let contextual_map = if op == SearchOp::Keep && output_item.is_some() {
            inner.iter().rposition(|(_, op, _, _)| *op == SearchOp::Map)
        } else {
            None
        };
        let mut item = item?;
        for (idx, (stage, sop, _op_span, shead)) in inner.iter().enumerate() {
            let pair = matches!(
                shead,
                SearchHead::Bind { value: Some(_), .. }
            );
            if idx > 0 && pair {
                let list_ty = Ty::List(Box::new(item.clone()));
                self.two_names_only_map(stage.span, &list_ty);
            }
            let stage_value = if idx == 0 { value_ty.as_ref() } else { None };
            let place = if contextual_map == Some(idx) { output_item } else { None };
            let out = self.search_head(
                *sop,
                shead,
                &item,
                stage_value,
                stage.span,
                stage.span,
                place,
                source_ty.as_ref(),
            )?;
            if *sop == SearchOp::Map {
                item = out;
            }
            self.typed
                .insert(stage.id, Ty::List(Box::new(item.clone())));
        }
        let has_inner = !inner.is_empty();
        let final_pair = matches!(
            head,
            SearchHead::Bind { value: Some(_), .. }
        );
        if has_inner && final_pair {
            let list_ty = Ty::List(Box::new(item.clone()));
            self.two_names_only_map(whole, &list_ty);
        }
        let final_value = if has_inner { None } else { value_ty.as_ref() };
        let place = if op == SearchOp::Map { output_item } else { None };
        let out = self.search_head(
            op,
            head,
            &item,
            final_value,
            at,
            whole,
            place,
            source_ty.as_ref(),
        )?;
        let result = match op {
            SearchOp::Find => Ty::optional(item),
            SearchOp::Any => Ty::Bool,
            SearchOp::Count => Ty::Int(IntWidth::signed(64)),
            SearchOp::Keep => {
                let ty = Ty::List(Box::new(item));
                self.refuse_list_ref(&ty, head, at);
                ty
            }
            SearchOp::Map => {
                let ty = Ty::List(Box::new(out));
                self.refuse_list_ref(&ty, head, at);
                ty
            }
            SearchOp::Sum => out,
            SearchOp::Sort | SearchOp::SortDescending => {
                return None;
            }
        };
        if op == SearchOp::Sum
            && matches!(
                result,
                Ty::Int(_) | Ty::Decimal | Ty::Float(_)
            )
        {
            self.notes.sites.note(whole, Reason::ArithmeticOverflow);
        }
        self.typed.insert(expr_id, result.clone());
        Some(result)
    }

    /// Checks `sort` and `sort_descending` on a mutable list.
    fn sort_call(
        &mut self,
        expr_id: NodeId,
        base: &Expr,
        op: SearchOp,
        at: Span,
        whole: Span,
        head: &SearchHead,
    ) -> Option<Ty> {
        let SearchHead::Bind {
            pattern,
            value,
            cond,
            ..
        } = head
        else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!("`.{}` takes `[name](key)`", op.name()),
                    at,
                ),
            );
            return None;
        };
        if value.is_some() || !matches!(pattern, Pattern::Bind { .. }) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!("`.{}` takes `[name](key)`", op.name()),
                    whole,
                ),
            );
            return None;
        }
        let owner = self.expr(base, None)?;
        let Ty::List(raw_item) = owner.behind().clone() else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!("`.{}` works only on a list", op.name()),
                    at,
                )
                .with_note("a sort changes the order of a list in place"),
            );
            return None;
        };
        if !self.writable(base) {
            let (why, note) = self.not_writable(base);
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`{}` changes the list, but it {why}",
                        op.name()
                    ),
                    base.span,
                )
                .with_note(note),
            );
            return None;
        }
        self.plain_change(
            &owner,
            base,
            if op == SearchOp::SortDescending {
                "sort_descending"
            } else {
                "sort"
            },
            at,
        );
        // A sort key reads an element through a shared view.
        let item = if matches!(owner, Ty::Ref(_) | Ty::MutRef(_))
            && moves_whole(&raw_item, self.types, self.payloads)
        {
            Ty::Ref(raw_item)
        } else {
            *raw_item
        };
        let through = matches!(item, Ty::Ref(_)).then_some(&item);
        let bound = self.check_pattern(
            pattern,
            Some(item.behind()),
            through,
            true,
        );
        self.scopes.push(HashMap::new());
        self.bind_pattern_scope(bound, BindKind::StepParam);
        let key = self.expr(cond, None);
        self.scopes.pop();
        self.key_reads_sorted(base, cond, op);
        if let Some(key) = key {
            let key = key.behind();
            if *key == Ty::Unit {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4028,
                        format!(
                            "the key of `.{}` gives no value",
                            op.name()
                        ),
                        cond.span,
                    )
                    .with_note("end the key with a value"),
                );
            } else if !(key.is_ordered()
                && !matches!(key, Ty::Float(_)))
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4012,
                        "a sort key is an integer, `decimal`, `char` or \
                         `string`"
                            .to_string(),
                        cond.span,
                    )
                    .with_note(format!(
                        "this key gives `{}`",
                        key.name()
                    )),
                );
            }
        }
        if let Some((why, at)) =
            requires_control_flow(cond, "a sort key")
        {
            self.sink.push(
                Diagnostic::error(codes::E6020, why, at)
                    .with_note(
                        "a sort key must be a single pure expression",
                    )
                    .with_help(
                        "move exits or blocks out of the key",
                    ),
            );
        }
        self.notes.sites.note(whole, Reason::IndexOutOfBounds);
        self.typed.insert(expr_id, Ty::Unit);
        Some(Ty::Unit)
    }

    /// Reports a search rule value whose type does not fit the element.
    fn rule_mismatch(
        &mut self,
        actual: &Ty,
        item: &Ty,
        at: Span,
    ) -> Option<Ty> {
        self.sink.push(
            Diagnostic::error(
                codes::E4001,
                format!(
                    "the search rule has type `{}`, but the list \
                     holds `{}`",
                    actual.name(),
                    item.name()
                ),
                at,
            )
            .with_label(format!("this is `{}`", actual.name())),
        );
        None
    }

    /// Recognizes a data pattern whose syntax is an ordinary expression.
    fn search_pattern_hint(&self, e: &Expr) -> Option<String> {
        const RECORD: &str = "bind the element and compare a field: \
                              `xs.any[p](p::age >= 18)`";
        const VARIANT: &str = "name the element in square brackets \
                               and test it: \
                               `xs.count[Shape::rect(w, h)](w < h)`";
        match &e.kind {
            ExprKind::StructLit { fields, .. } => {
                for (_, _, value) in fields {
                    if matches!(value.kind, ExprKind::Range { .. })
                        || matches!(
                            &value.kind,
                            ExprKind::Name(name) if name == "_"
                        )
                    {
                        return Some(RECORD.to_string());
                    }
                    if let Some(help) = self.search_pattern_hint(value) {
                        return Some(help);
                    }
                }
                None
            }
            ExprKind::VariantLit { fields, .. } => {
                for (_, _, value) in fields {
                    if matches!(value.kind, ExprKind::Range { .. })
                        || matches!(
                            &value.kind,
                            ExprKind::Name(name) if name == "_"
                        )
                    {
                        return Some(VARIANT.to_string());
                    }
                }
                for (_, _, value) in fields {
                    if let Some(help) = self.search_pattern_hint(value) {
                        return Some(help);
                    }
                }
                None
            }
            ExprKind::Call { callee, args, .. } => {
                let first =
                    callee.split("::").next().unwrap_or(callee);
                let variant = callee.contains("::")
                    && first
                        .chars()
                        .next()
                        .is_some_and(char::is_uppercase);
                if variant
                    && args.iter().any(|a| {
                        matches!(a.kind, ExprKind::Range { .. })
                            || matches!(
                                &a.kind,
                                ExprKind::Name(n) if n == "_"
                            )
                    })
                {
                    return Some(VARIANT.to_string());
                }
                None
            }
            _ => None,
        }
    }

    /// Reports whether a type has a zero-argument method used in a hint.
    fn hint_has_method(&self, ty: &Ty, name: &str) -> bool {
        match ty.behind() {
            Ty::List(_) | Ty::Map(..) => {
                matches!(name, "len" | "is_empty")
            }
            Ty::Str => name == "len",
            Ty::Span(_) | Ty::MutSpan(_) => name == "len",
            Ty::Data(ty, _) => self
                .types
                .get(ty)
                .and_then(|info| info.methods.get(name))
                .is_some_and(|m| m.params.is_empty()),
            _ => false,
        }
    }

    /// Checks the head of one action and gives its element type.
    fn search_head(
        &mut self,
        op: SearchOp,
        head: &SearchHead,
        item: &Ty,
        value: Option<&Ty>,
        at: Span,
        whole: Span,
        expected: Option<&Ty>,
        owner: Option<&Ty>,
    ) -> Option<Ty> {
        match head {
            SearchHead::Arg(arg) => {
                if matches!(op, SearchOp::Map | SearchOp::Sum) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            format!(
                                "`.{}` takes `[name](expression)`",
                                op.name()
                            ),
                            arg.span,
                        )
                        .with_help(format!(
                            "write `.{}[x](...)`",
                            op.name()
                        )),
                    );
                    return None;
                }
                if matches!(&arg.kind, ExprKind::Name(name) if name == "_")
                {
                    let mut said = Diagnostic::error(
                        codes::E2020,
                        "a pattern is not a search rule",
                        arg.span,
                    )
                    .with_label("`_` names no value to compare")
                    .with_note(
                        "round brackets of a search hold a value or \
                         a condition, never a pattern",
                    );
                    let has_len = owner.is_some_and(|t| {
                        self.hint_has_method(t, "len")
                    });
                    let has_empty = owner.is_some_and(|t| {
                        self.hint_has_method(t, "is_empty")
                    });
                    if has_len || has_empty {
                        let help = match (has_len, has_empty) {
                            (true, true) => {
                                "to test for elements, write \
                                 `!xs.is_empty()` or `xs.len() > 0`"
                            }
                            (true, false) => {
                                "to test for elements, write \
                                 `xs.len() > 0`"
                            }
                            _ => {
                                "to test for elements, write \
                                 `!xs.is_empty()`"
                            }
                        };
                        said = said.with_help(help);
                    }
                    self.sink.push(said);
                    return None;
                }
                if let Some(help) = self.search_pattern_hint(arg) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2020,
                            "a pattern is written in square brackets",
                            arg.span,
                        )
                        .with_label("a round search rule is a value")
                        .with_help(help),
                    );
                    return None;
                }
                let compare = item.behind().clone();
                if matches!(&arg.kind, ExprKind::Range { .. }) {
                    let ExprKind::Range { start, end } = &arg.kind
                    else {
                        unreachable!()
                    };
                    return match &compare {
                        Ty::Int(w) => {
                            let r = self.range_value(
                                start.as_deref(),
                                end.as_deref(),
                                Some(&Ty::Range(*w)),
                                arg.span,
                            );
                            if let Some(Ty::Range(w)) = r {
                                self.typed
                                    .insert(arg.id, Ty::Range(w));
                                self.same_type(
                                    &Some(compare.clone()),
                                    &Some(Ty::Int(w)),
                                    arg.span,
                                );
                                Some(Ty::Unit)
                            } else {
                                None
                            }
                        }
                        Ty::Range(_) => {
                            let actual =
                                self.expr(arg, Some(&compare))?;
                            if !self.takes(
                                &actual, &compare, arg.id, arg.span,
                            ) {
                                return self.rule_mismatch(
                                    &actual, item, arg.span,
                                );
                            }
                            self.require_equatable(&compare, arg.span)?;
                            Some(Ty::Unit)
                        }
                        _ => {
                            let actual = self.expr(arg, None)?;
                            self.rule_mismatch(&actual, item, arg.span)
                        }
                    };
                }
                if let ExprKind::Name(name) = &arg.kind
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
                                    Ty::Ref(inner) if **inner == *item
                                );
                            let takes_val = ok_sig && params[0] == *item;
                            if takes_ref || (takes_val && !needs_ref) {
                                self.typed
                                    .insert(arg.id, item.clone());
                                self.notes
                                    .predicates
                                    .insert(arg.id, takes_ref);
                                self.notes.sites.note(
                                    at,
                                    Reason::StackLimitExceeded,
                                );
                                return Some(Ty::Unit);
                            }
                            if takes_val && needs_ref {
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
                                return Some(Ty::Unit);
                            }
                            let want = if needs_ref {
                                format!("(Ref<{}>) as bool", item.name())
                            } else {
                                format!("({}) as bool", item.name())
                            };
                            let got = {
                                let ps: Vec<String> =
                                    params.iter().map(Ty::name).collect();
                                let ret = result
                                    .as_ref()
                                    .map_or("unit".to_string(), Ty::name);
                                format!("({}) as {ret}", ps.join(", "))
                            };
                            self.sink.push(Diagnostic::error(
                                codes::E4042,
                                format!(
                                    "predicate `{name}` has type \
                                     `{got}`, expected `{want}`"
                                ),
                                arg.span,
                            ));
                            return Some(Ty::Unit);
                        }
                        return Some(Ty::Unit);
                    }
                    self.sink.push(
                        Diagnostic::error(
                            codes::E3001,
                            format!("name `{name}` is not declared"),
                            arg.span,
                        )
                        .with_help(format!(
                            "to name the current element, use \
                             `{}[{name}](...)`",
                            op.name()
                        )),
                    );
                    return None;
                }
                let actual = self.expr(arg, Some(&compare))?;
                if let Ty::Fn(sig) = &actual
                    && !matches!(compare, Ty::Fn(_))
                {
                    let tables = Tables {
                        enums: self.enums,
                        types: self.types,
                        payloads: self.payloads,
                    };
                    let needs_ref = carries_owned(&compare, &tables);
                    let ok_sig = sig.params.len() == 1
                        && sig.result.as_deref() == Some(&Ty::Bool);
                    let takes_ref = ok_sig
                        && matches!(
                            &sig.params[0],
                            Ty::Ref(inner) if **inner == compare
                        );
                    let takes_val = ok_sig && sig.params[0] == compare;
                    if takes_ref || (takes_val && !needs_ref) {
                        self.notes.predicates.insert(arg.id, takes_ref);
                        self.notes.sites.note(
                            at,
                            Reason::StackLimitExceeded,
                        );
                        return Some(Ty::Unit);
                    }
                    if takes_val && needs_ref {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4042,
                                format!(
                                    "a predicate takes `{}` by ownership",
                                    compare.name()
                                ),
                                arg.span,
                            )
                            .with_help(format!(
                                "use a reference parameter `Ref<{}>` \
                                 so the search does not consume \
                                 elements",
                                compare.name()
                            )),
                        );
                        return Some(Ty::Unit);
                    }
                    let want = if needs_ref {
                        format!("(Ref<{}>) as bool", compare.name())
                    } else {
                        format!("({}) as bool", compare.name())
                    };
                    self.sink.push(Diagnostic::error(
                        codes::E4042,
                        format!(
                            "predicate has type `{}`, expected `{want}`",
                            actual.name()
                        ),
                        arg.span,
                    ));
                    return Some(Ty::Unit);
                }
                if let Ty::Range(w) = &actual
                    && let Ty::Int(iw) = &compare
                {
                    if w == iw {
                        return Some(Ty::Unit);
                    }
                    return self.rule_mismatch(&actual, item, arg.span);
                }
                if !self.takes(&actual, &compare, arg.id, arg.span) {
                    return self.rule_mismatch(&actual, item, arg.span);
                }
                self.require_equatable(&compare, arg.span)?;
                Some(Ty::Unit)
            }
            SearchHead::Pattern { pattern, .. } => {
                if matches!(op, SearchOp::Map | SearchOp::Sum) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            format!(
                                "`.{}` takes `[name](expression)`",
                                op.name()
                            ),
                            whole,
                        ),
                    );
                    return None;
                }
                let through = matches!(
                    item,
                    Ty::Ref(_) | Ty::MutRef(_)
                )
                .then_some(item);
                self.check_pattern(
                    pattern,
                    Some(item.behind()),
                    through,
                    false,
                );
                Some(Ty::Unit)
            }
            SearchHead::Bind {
                pattern,
                value: second,
                cond,
                ..
            } => {
                let through = matches!(
                    item,
                    Ty::Ref(_) | Ty::MutRef(_)
                )
                .then_some(item);
                let bound = self.check_pattern(
                    pattern,
                    Some(item.behind()),
                    through,
                    true,
                );
                self.scopes.push(HashMap::new());
                self.bind_pattern_scope(bound, BindKind::StepParam);
                if let Some(v) = second
                    && v.name != "_"
                {
                    let ty = value
                        .cloned()
                        .unwrap_or_else(|| item.clone());
                    self.typed.insert(v.id, ty.clone());
                    let exists = self
                        .scopes
                        .last()
                        .is_some_and(|s| s.contains_key(&v.name));
                    if exists {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E3003,
                                format!(
                                    "name `{}` is bound twice in the slot",
                                    v.name
                                ),
                                v.span,
                            )
                            .with_note(
                                "every name in a slot must be distinct",
                            ),
                        );
                    } else if self.lookup(&v.name).is_some() {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E3004,
                                format!(
                                    "name `{}` shadows an outer one",
                                    v.name
                                ),
                                v.span,
                            )
                            .with_note(
                                "choose another name: a slot binding \
                                 cannot use `shadow`",
                            ),
                        );
                    }
                    self.scopes
                        .last_mut()
                        .expect("scope exists")
                        .insert(
                            v.name.clone(),
                            Binding {
                                ty,
                                is_mut: false,
                                kind: BindKind::StepParam,
                                fault_arm: None,
                            },
                        );
                }
                if matches!(op, SearchOp::Sum | SearchOp::Map) {
                    let t = self.expr(cond, expected);
                    self.scopes.pop();
                    let Some(t) = t else { return None };
                    if t == Ty::Unit {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4028,
                                format!(
                                    "the expression of `.{}` gives no value",
                                    op.name()
                                ),
                                cond.span,
                            )
                            .with_note(
                                "end the expression with a value, not `;`",
                            ),
                        );
                        return None;
                    }
                    if op == SearchOp::Sum {
                        let ok = matches!(
                            t,
                            Ty::Int(_)
                                | Ty::Float(_)
                                | Ty::Decimal
                        );
                        if !ok {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4017,
                                    format!(
                                        "`sum` needs an integer, `f32`, \
                                         `f64` or `decimal`, but this is `{}`",
                                        t.name()
                                    ),
                                    cond.span,
                                ),
                            );
                            return Some(Ty::Int(
                                IntWidth::signed(64),
                            ));
                        }
                    }
                    return Some(t);
                }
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
                Some(Ty::Unit)
            }
        }
    }

    /// Reports a reference held by a list result of `keep` or `map`.
    fn refuse_list_ref(&mut self, ty: &Ty, head: &SearchHead, at: Span) {
        let Ty::List(item) = ty else { return };
        if !holds_ref(item, &self.tables()) {
            return;
        }
        let name = match head {
            SearchHead::Bind {
                pattern: Pattern::Bind { name, .. },
                ..
            } => name.clone(),
            _ => "v".to_string(),
        };
        self.sink.push(
            Diagnostic::error(
                codes::E5018,
                format!(
                    "a reference does not leave its block: `{}` \
                     would keep it",
                    ty.name()
                ),
                at,
            )
            .with_note("a list holds values, not views")
            .with_help(format!(
                "copy the value: `.map[{name}]({name}.copy())`"
            )),
        );
    }

    /// Checks the `.or_else` fallback block using the same target rules as `.or(d)`.
    pub(crate) fn replacement_block(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        want: &Ty,
    ) -> Option<()> {
        self.next_frame = Some(Ok((block.body.id, block.body.span)));
        let t = self.step_block(block, params, Some(want))?;
        let tail = match block.body.statements.last() {
            Some(Stmt::Expr(e)) if block.body.tail => Some(e),
            _ => None,
        };
        let at = tail.map_or(block.body.span, |e| e.span);
        let id = tail.map_or(block.body.id, |e| e.id);
        if let Some(e) = tail
            && self.static_view(e, &t, want)
        {
            return Some(());
        }
        if !self.takes(&t, want, id, at) {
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
            Some(Ok((frame_id, _))) => {
                self.notes.shown.insert(*frame_id, ());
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
                         `.or_else { \"none: {~}\" }` or the arm `~ =>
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
        for (idx, ((name, at), ty)) in block.params.iter().zip(params).enumerate() {
            if let Some(&pid) = block.param_ids.get(idx) {
                self.typed.insert(pid, ty.clone());
            }
            if name == "_" {
                continue;
            }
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
            if name != "_" {
                self.bind_here(name, ty.clone(), BindKind::StepParam);
            }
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
            Ty::Optional(..) => owner,
            plain => {
                let wrapped = Ty::optional(plain);
                self.notes.injections.insert(base.id, wrapped.clone());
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

fn view_text(expr: &Expr) -> Option<String> {
    match &expr.kind {
        ExprKind::Name(name) => Some(name.clone()),
        ExprKind::Member { base, name, .. } => {
            let mut text = view_text(base)?;
            text.push_str("::");
            text.push_str(name);
            Some(text)
        }
        ExprKind::Index { base, at } => {
            let mut text = view_text(base)?;
            let idx = match &at.kind {
                ExprKind::Int(n) => n.clone(),
                ExprKind::Name(n) => n.clone(),
                _ => return None,
            };
            text.push('[');
            text.push_str(&idx);
            text.push(']');
            Some(text)
        }
        _ => None,
    }
}
