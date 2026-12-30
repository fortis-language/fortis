use super::*;

impl<'a> Checker<'a> {
    /// Unifies type parameters against call arguments left-to-right and structurally.
    /// The first binding wins; a conflicting subsequent binding reports an error at
    /// the disagreeing argument.
    pub(crate) fn bind_vars(
        &mut self,
        declared: &Ty,
        actual: &Ty,
        bound: &mut HashMap<String, Ty>,
        at: Span,
    ) {
        match (declared, actual) {
            (Ty::Var(name), actual) => {
                if !self.binding_fits(Some(name), actual, at) {
                    return;
                }
                if effect_symbol(actual) {
                    self.untyped_symbol(name, at);
                    return;
                }
                match bound.get(name) {
                    None => {
                        bound.insert(name.clone(), actual.clone());
                    }
                    Some(first) if first != actual => {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4032,
                                format!(
                                    "`{name}` is already inferred as \
                                     `{}`, but here it is `{}`",
                                    first.name(),
                                    actual.name()
                                ),
                                at,
                            )
                            .with_note(
                                "one type parameter is one type for the \
                                 whole call",
                            ),
                        );
                    }
                    Some(_) => {}
                }
            }
            (Ty::Ref(a), Ty::Ref(b))
            | (Ty::MutRef(a), Ty::MutRef(b))
            | (Ty::Ptr(a), Ty::Ptr(b))
            | (Ty::MutPtr(a), Ty::MutPtr(b)) => {
                self.bind_vars(a, b, bound, at)
            }
            (Ty::List(a), Ty::List(b)) => {
                self.bind_vars(a, b, bound, at)
            }
            (Ty::Span(a), Ty::Span(b))
            | (Ty::MutSpan(a), Ty::MutSpan(b)) => {
                self.bind_vars(a, b, bound, at)
            }
            (Ty::Optional(a, want), Ty::Optional(b, got)) => {
                self.bind_vars(a, b, bound, at);
                for (want, got) in fault_pairs(want, got) {
                    self.bind_vars(want, got, bound, at);
                }
            }
            (Ty::Map(ka, va, ma), Ty::Map(kb, vb, mb)) if ma == mb => {
                self.bind_vars(ka, kb, bound, at);
                self.bind_vars(va, vb, bound, at);
            }
            (Ty::Fn(want), Ty::Fn(got)) => {
                for (a, b) in want.params.iter().zip(&got.params) {
                    self.bind_vars(a, b, bound, at);
                }
                if let (Some(a), Some(b)) = (&want.result, &got.result) {
                    self.bind_vars(a, b, bound, at);
                }
            }
            (Ty::Data(a, xs), Ty::Data(b, ys)) if a == b => {
                for (x, y) in xs.iter().zip(ys) {
                    self.bind_vars(x, y, bound, at);
                }
            }
            _ => {}
        }
    }

    /// Rejects passing an effect symbol `(E)` through a generic type parameter,
    /// because inference would erase which declaration owns the symbol. Explicit
    /// function types carrying `(E)` should be used instead.
    pub(crate) fn untyped_symbol(&mut self, name: &str, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E4002,
                format!(
                    "`{name}` cannot carry the effect parameter \
                     of this value"
                ),
                at,
            )
            .with_note("an inferred type argument forgets whose `(E)` \
                        it was")
            .with_note(
                "write the type in full with `::<...>` or take a `(F)` \
                 parameter",
            ),
        );
    }

    /// Checks whether a type may instantiate a generic parameter `T`, rejecting
    /// references, raw pointers, and `Cell<C>` owners for both inferred and explicit args.
    pub(crate) fn binding_fits(
        &mut self,
        name: Option<&str>,
        actual: &Ty,
        at: Span,
    ) -> bool {
        let into = match name {
            Some(name) => format!("`{name}`"),
            None => "a type argument".to_string(),
        };
        let said = if matches!(actual, Ty::Ref(_) | Ty::MutRef(_)) {
            Some(format!(
                "a reference does not go into {into}: through it \
                 the reference could leave"
            ))
        } else if holds_ptr(actual) {
            Some(format!(
                "a pointer `{}` does not go into {into}: through it \
                 the pointer could leave",
                actual.name()
            ))
        } else if holds_cell(actual) {
            Some(format!(
                "cell owner `{}` does not go into {into}: pass `&c` \
                 as `Addr<...>` instead",
                actual.name()
            ))
        } else {
            None
        };
        let Some(message) = said else {
            return true;
        };
        self.sink.push(Diagnostic::error(codes::E5018, message, at));
        false
    }

    /// Substitutes inferred type bindings into `ty`.
    pub(crate) fn substitute(ty: &Ty, bound: &HashMap<String, Ty>) -> Ty {
        substituted(ty, bound)
    }

    /// Binds type parameters from call arguments and returns indices of already-reported args.
    ///
    /// Arguments with concrete types bind first so they can supply context to integer
    /// literals, `empty`, and empty list literals on a second pass.
    pub(crate) fn bind_args(
        &mut self,
        args: &[Expr],
        params: &[Ty],
        bound: &mut HashMap<String, Ty>,
    ) -> Vec<usize> {
        let mut said = Vec::new();
        let mut order: Vec<usize> =
            (0..args.len().min(params.len())).collect();
        order.sort_by_key(|&i| Self::leans_on_place(&args[i]));
        for i in order {
            let (a, want) = (&args[i], &params[i]);
            let hint = Self::substitute(want, bound);
            let place = (Self::leans_on_place(a) > 0
                && !Self::holds_var(&hint))
            .then_some(&hint);
            let before = self.sink.error_count();
            if let Some(actual) = self.expr(a, place) {
                self.bind_vars(want, &actual, bound, a.span);
            }
            if self.sink.error_count() > before {
                said.push(i);
            }
        }
        said
    }

    /// Returns whether `ty` still contains an unbound type parameter.
    pub(crate) fn holds_var(ty: &Ty) -> bool {
        match ty {
            Ty::Var(_) => true,
            Ty::Optional(t, faults) => Self::holds_var(t)
                || faults.has_var()
                || faults.types().any(Self::holds_var),
            Ty::List(t) => Self::holds_var(t),
            Ty::Map(k, v, _) => Self::holds_var(k) || Self::holds_var(v),
            Ty::Data(_, args) => args.iter().any(Self::holds_var),
            Ty::Fn(sig) => sig.params.iter().any(Self::holds_var)
                || sig.result.as_deref().is_some_and(Self::holds_var),
            _ => false,
        }
    }

    /// Checks declared capability bounds against instantiated types at the call site,
    /// pointing diagnostics at the offending argument span.
    pub(crate) fn check_bounds(&mut self, wanted: &[(String, Caps, Ty, Span)]) {
        if wanted.is_empty() {
            return;
        }
        let tables = Tables {
            enums: self.enums,
            types: self.types,
            payloads: self.payloads,
        };
        for (name, want, ty, at) in wanted {
            capabilities::check_bound(
                name,
                *want,
                ty,
                &cap_env(&self.caps),
                *at,
                &tables,
                self.sink,
            );
        }
    }

    /// Classifies how strongly an argument depends on context: 0 for self-typed,
    /// 1 for integer literals needing width, 2 for `empty` and empty list literals.
    pub(crate) fn leans_on_place(e: &Expr) -> u8 {
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Float(_) => 1,
            ExprKind::Unary {
                op: UnOp::Neg,
                value,
            } if matches!(
                value.kind,
                ExprKind::Int(_) | ExprKind::Float(_)
            ) =>
            {
                1
            }
            ExprKind::Empty => 2,
            ExprKind::ListLit(items) if items.is_empty() => 2,
            _ => 0,
        }
    }
}

/// Pairs declared generic faults with the actual fault of the same name.
///
/// Two actual instances of one generic (`Bad<int> | Bad<string>`) give no pair:
/// the set does not say which argument belongs to which parameter.
pub(crate) fn fault_pairs<'t>(
    want: &'t Faults,
    got: &'t Faults,
) -> impl Iterator<Item = (&'t Ty, &'t Ty)> {
    let open = |want: &Ty| Checker::holds_var(want);
    want.types().filter(move |w| open(w)).filter_map(move |w| {
        let Ty::Data(name, _) = w else {
            return None;
        };
        let named = |t: &&'t Ty| matches!(*t, Ty::Data(n, _) if n == name);
        let mut left = got
            .types()
            .filter(named)
            .filter(|g| !want.types().any(|w| w == *g));
        let mut rivals = want.types().filter(named).filter(|w| Checker::holds_var(w));
        match (rivals.next(), rivals.next(), left.next(), left.next()) {
            (Some(_), None, Some(got), None) => Some((w, got)),
            _ => None,
        }
    })
}

/// Builds a substitution map zipping declared generic parameter names with type arguments.
/// Arities must already match.
pub(crate) fn bind_of(generics: &[String], args: &[Ty]) -> HashMap<String, Ty> {
    generics.iter().cloned().zip(args.iter().cloned()).collect()
}

/// Returns whether `ty` still contains an unsubstituted effect parameter `(E)`.
pub(crate) fn effect_symbol(ty: &Ty) -> bool {
    match ty {
        Ty::Fn(sig) => {
            sig.has_trace_vars()
                || sig.params.iter().any(effect_symbol)
                || sig.result.as_deref().is_some_and(effect_symbol)
        }
        Ty::Optional(t, faults) => {
            effect_symbol(t) || faults.types().any(effect_symbol)
        }
        Ty::List(t) | Ty::Span(t) | Ty::MutSpan(t)
        | Ty::Ref(t) | Ty::MutRef(t) | Ty::Ptr(t) | Ty::MutPtr(t) => {
            effect_symbol(t)
        }
        Ty::Map(k, v, _) => effect_symbol(k) || effect_symbol(v),
        Ty::Data(_, args) => args.iter().any(effect_symbol),
        _ => false,
    }
}

/// Rejects generic type parameters that shadow built-in or visible declared types
/// (such as `keep<Item>` when `struct Item` exists, or `keep<int>`).
pub(crate) fn check_type_params(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) {
    let params = program
        .functions
        .iter()
        .flat_map(|f| type_pairs(&f.generics))
        .chain(program.types.iter().flat_map(|d| d.generics.clone()));
    for (name, at) in params {
        let hides = types.contains_key(&name)
            || enums.contains_key(&name)
            || is_builtin_type(&name);
        if hides {
            sink.push(
                Diagnostic::error(
                    codes::E3009,
                    format!(
                        "type parameter `{name}` hides the type \
                         `{name}`"
                    ),
                    at,
                )
                .with_label("this parameter hides a type")
                .with_note("give the parameter another name"),
            );
        }
    }
}
