use super::*;

impl<'a> Checker<'a> {
    /// Checks a list literal such as `[1, 2, 3]` or `[]`.
    ///
    /// The first element fixes the element type with no implicit conversions.
    /// Empty list literals require an expected type from context instead of
    /// defaulting to `List<int>`.
    pub(crate) fn list_lit(
        &mut self,
        items: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let want_item = match expected {
            Some(Ty::List(t)) => Some((**t).clone()),
            _ => None,
        };
        let Some((first, rest)) = items.split_first() else {
            let Some(item) = want_item else {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4024,
                        "an empty list has nowhere to take its type \
                            from",
                        span,
                    )
                    .with_note("declare it: `as List<int>`"),
                );
                return None;
            };
            return Some(Ty::List(Box::new(item)));
        };
        if let Some(want) = want_item {
            for one in items {
                let Some(t) = self.expr(one, Some(&want)) else {
                    continue;
                };
                if !self.takes(&t, &want, one.id, one.span) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4023,
                            format!(
                                "list holds `{}`, but this is `{}`",
                                want.name(),
                                t.name()
                            ),
                            one.span,
                        )
                        .with_note("list elements share one type"),
                    );
                }
            }
            return Some(Ty::List(Box::new(want)));
        }
        let item = self.expr(first, None)?;
        if holds_ref(&item, &self.tables()) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "a reference does not leave its block: `{}` \
                         would keep it",
                        item.name()
                    ),
                    first.span,
                )
                .with_note("a list holds values, not views"),
            );
        }
        if holds_cell(&item) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "cell owner `{}` cannot be placed in a list",
                        item.name()
                    ),
                    first.span,
                )
                .with_note("store `Addr<...>` in lists instead"),
            );
        }
        if holds_ptr(&item) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "pointer `{}` cannot be placed in a list",
                        item.name()
                    ),
                    first.span,
                )
                .with_note(
                    "a pointer lives only in a local or parameter",
                ),
            );
        }
        for other in rest {
            if let Some(t) = self.expr(other, Some(&item)) {
                if t != item {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4023,
                            format!(
                                "list holds `{}`, but this is `{}`",
                                item.name(),
                                t.name()
                            ),
                            other.span,
                        )
                        .with_note("list elements share one type"),
                    );
                }
            }
        }
        Some(Ty::List(Box::new(item)))
    }

    /// Checks built-in methods on `List<T>`.
    pub(crate) fn list_method(
        &mut self,
        item: &Ty,
        name: &str,
        span: Span,
        args: &[Expr],
        receiver: &Expr,
    ) -> Option<Ty> {
        let (params, result, writes): (Vec<Ty>, Ty, bool) = match name
        {
            "len" => (vec![], Ty::Int(IntWidth::signed(64)), false),
            "is_empty" => (vec![], Ty::Bool, false),
            "push" => (vec![item.clone()], Ty::Unit, true),
            "pop" => (vec![], Ty::optional(item.clone()), true),
            "copy" => {
                let whole = Ty::List(Box::new(item.clone()));
                if !self.copyable(item) {
                    self.refuse_copy(item, &whole, span);
                    return None;
                }
                (vec![], whole, false)
            }
            "first" | "last" => {
                (vec![], Ty::optional(item.clone()), false)
            }
            "at" => (
                vec![Ty::Int(IntWidth::signed(64))],
                Ty::optional(item.clone()),
                false,
            ),
            "all" | "found" => {
                let Ty::Optional(inside, faults) = item else {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4007,
                            format!(
                                "`.{name}` collects values that may \
                                 be absent, but the list holds `{}`",
                                item.name()
                            ),
                            span,
                        )
                        .with_note("there is nothing to collect"),
                    );
                    return None;
                };
                if faults.has_named() {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4006,
                            format!(
                                "`{}` carries named faults, and \
                                 `.{}` keeps only an unnamed absence",
                                Ty::List(Box::new(item.clone()))
                                    .name(),
                                name
                            ),
                            span,
                        )
                        .with_label("this collects values and drops the fault kind")
                        .with_help(
                            "match each element with `match`, or \
                             use a list of plain values",
                        ),
                    );
                    return None;
                }
                let whole = Ty::List(Box::new(item.clone()));
                if !self.copyable(inside) {
                    self.refuse_copy(inside, &whole, span);
                    return None;
                }
                let list = Ty::List(inside.clone());
                if name == "all" {
                    (vec![], Ty::optional(list), false)
                } else {
                    (vec![], list, false)
                }
            }
            other => {
                let said = Diagnostic::error(
                    codes::E4012,
                    format!("list has no method `{other}`"),
                    span,
                );
                self.sink.push(if other == "get_or" {
                    said.with_note("ask and replace: `xs.at(i).or(d)`")
                } else {
                    said.with_note(
                        "there are: len, is_empty, push, pop, copy, \
                         first, last, at, all, found",
                    )
                });
                return None;
            }
        };
        if writes && !self.writable(receiver) {
            let (why, note) = self.not_writable(receiver);
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`{name}` changes the list, but it {why}"
                    ),
                    receiver.span,
                )
                .with_note(note),
            );
        }
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                span,
            );
        }
        self.arguments(args, &params);
        if writes {
            self.args_escape(receiver, args);
        }
        Some(result)
    }

    /// Checks whether a mutating method stores an arena view into an outer place.
    /// Reuses the already-inferred argument types from the type table so literals
    /// keep their contextual width (such as `i128` keys).
    pub(crate) fn args_escape(&mut self, receiver: &Expr, args: &[Expr]) {
        let Some(root) = Self::place_root(receiver) else {
            return;
        };
        for arg in args {
            if let Some(ty) = self.typed.get(arg.id).cloned() {
                self.escapes_arena(&ty, &root, arg.span);
            }
        }
    }
}

/// Checks all written types across the program for invalid (non-exact) map keys
/// in a single pass covering fields, parameters, returns, and locals.
pub fn check_map_keys(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) {
    let mut seen: Vec<(&TypeExpr, Span, Vec<String>)> = Vec::new();
    for f in &program.functions {
        let generics: Vec<String> =
            type_names(&f.generics);
        let mut here = Vec::new();
        written(&f.params, &f.body, &mut here);
        if let Some(r) = &f.result {
            here.push((r, r.span));
        }
        seen.extend(
            here.into_iter()
                .map(|(name, span)| (name, span, generics.clone())),
        );
    }
    for d in &program.types {
        let generics: Vec<String> =
            d.generics.iter().map(|(name, _)| name.clone()).collect();
        let mut here = Vec::new();
        for f in &d.fields {
            here.push((&f.ty, f.ty.span));
            if let Some(def) = &f.default {
                capabilities::written_expr(def, &mut here);
            }
        }
        if let Some(m) = &d.make {
            written(&m.params, &m.body, &mut here);
        }
        for m in &d.methods {
            written(&m.params, &m.body, &mut here);
            if let Some(r) = &m.result {
                here.push((r, r.span));
            }
        }
        seen.extend(
            here.into_iter()
                .map(|(name, span)| (name, span, generics.clone())),
        );
    }
    for c in &program.consts {
        let mut here = vec![(&c.ty, c.ty.span)];
        capabilities::written_expr(&c.value, &mut here);
        seen.extend(
            here.into_iter().map(|(name, span)| (name, span, vec![])),
        );
    }
    for test in &program.tests {
        let mut here = Vec::new();
        written(&[], &test.body, &mut here);
        seen.extend(
            here.into_iter().map(|(name, span)| (name, span, vec![])),
        );
    }
    for (name, span, generics) in seen {
        let Some(ty) = resolve_in(name, enums, types, &generics, &[])
        else {
            continue;
        };
        let Some((why, kind)) = unfit_key_kind(&ty, types, &mut Vec::new()) else {
            continue;
        };
        say_unfit_key(sink, &why, kind, span);
    }
}

/// Emits the shared diagnostic for an invalid map key type.
pub(crate) fn say_unfit_key(sink: &mut Sink, why: &str, kind: MapKind, span: Span) {
    let note = match kind {
        MapKind::Hash => {
            "a key is found by equality, and it must be exact; \
             allowed: integers and decimals, strings, chars, \
             `bool`, and lists, maps, `struct` and `entity` of \
             them"
        }
        MapKind::Tree => {
            "a `TreeMap` key is ordered; allowed: integers and \
             decimals, strings, chars"
        }
    };
    sink.push(
        Diagnostic::error(
            codes::E4005,
            format!("`{why}` cannot be a map key"),
            span,
        )
        .with_note(note),
    );
}

/// Checks instantiated generic calls for invalid map keys introduced by type
/// substitution, reporting the error at the call site.
pub(crate) fn check_map_instances(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    instances: &Instances,
    sink: &mut Sink,
) {
    let spans = crate::node_spans(program);
    for (id, (callee, bound)) in instances.iter() {
        let Some(&span) = spans.get(id) else {
            continue;
        };
        let (file, start, end) = (span.file, span.start, span.end);
        let Some(f) =
            program.functions.iter().find(|f| &f.name == callee)
        else {
            continue;
        };
        let mut here = Vec::new();
        written(&f.params, &f.body, &mut here);
        if let Some(r) = &f.result {
            here.push((r, r.span));
        }
        let generics: Vec<String> =
            type_names(&f.generics);
        let bound: HashMap<String, Ty> =
            bound.iter().cloned().collect();
        if bound
            .values()
            .any(|v| unfit_key(v, types, &mut Vec::new()).is_some())
        {
            continue;
        }
        for (name, _span) in here {
            let Some(ty) =
                resolve_in(name, enums, types, &generics, &[])
            else {
                continue;
            };
            if unfit_key(&ty, types, &mut Vec::new()).is_some() {
                continue;
            }
            let ty = Checker::substitute(&ty, &bound);
            let Some((why, kind)) =
                unfit_key_kind(&ty, types, &mut Vec::new())
            else {
                continue;
            };
            say_unfit_key(
                sink,
                &why,
                kind,
                Span::new(file, start, end),
            );
        }
    }
}

/// Collects all written type expressions in a body: parameters, declarations, and `::<...>`.
pub(crate) fn written<'a>(
    params: &'a [Param],
    body: &'a Block,
    out: &mut Vec<(&'a TypeExpr, Span)>,
) {
    for p in params {
        out.push((&p.ty, p.ty.span));
    }
    capabilities::written_here(&body.statements, out);
}

pub(crate) fn lets_in<'a>(
    statements: &'a [Stmt],
    out: &mut Vec<(&'a TypeExpr, Span)>,
) {
    walk_body(statements, &mut |node| {
        if let BodyNode::Stmt(Stmt::Let(l)) = node {
            out.push((&l.ty, l.ty.span));
        }
        None
    });
}

/// Validates that a map key type supports exact equality.
/// Keys move into the map on insertion and are looked up strictly by equality.
pub(crate) fn unfit_key(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
    seen: &mut Vec<Ty>,
) -> Option<String> {
    unfit_key_kind(t, types, seen).map(|(why, _)| why)
}

/// Returns the first invalid map key with the map kind that rejected it.
pub(crate) fn unfit_key_kind(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
    seen: &mut Vec<Ty>,
) -> Option<(String, MapKind)> {
    match t {
        Ty::Map(key, value, kind) => {
            let bad = match kind {
                MapKind::Hash => unfit_part(key, types)
                    .map(|why| (why, MapKind::Hash)),
                MapKind::Tree => unfit_tree_key(key)
                    .map(|why| (why, MapKind::Tree)),
            };
            bad.or_else(|| unfit_key_kind(value, types, seen))
        }
        Ty::Optional(inner, faults) => unfit_key_kind(inner, types, seen)
            .or_else(|| {
                faults
                    .types()
                    .find_map(|t| unfit_key_kind(t, types, seen))
            }),
        Ty::List(inner)
        | Ty::Ref(inner)
        | Ty::MutRef(inner)
        | Ty::Ptr(inner)
        | Ty::MutPtr(inner)
        | Ty::Span(inner)
        | Ty::MutSpan(inner) => unfit_key_kind(inner, types, seen),
        Ty::Fn(sig) => sig
            .params
            .iter()
            .chain(sig.result.as_deref())
            .find_map(|part| unfit_key_kind(part, types, seen)),
        Ty::Data(..) => unfit_inside(t, types, seen),
        _ => None,
    }
}

/// Reported key that is not ordered by the language's key order.
pub(crate) fn unfit_tree_key(t: &Ty) -> Option<String> {
    if t.is_ordered() && !matches!(t, Ty::Float(_)) {
        None
    } else {
        Some(t.name())
    }
}

/// Walks struct fields with substituted generic arguments to validate nested key types.
/// Stops only when the same type constructor repeats without shrinking
/// (for example, `Grow<T>` -> `Grow<List<T>>`).
pub(crate) fn unfit_inside(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
    seen: &mut Vec<Ty>,
) -> Option<(String, MapKind)> {
    let Ty::Data(name, args) = t else {
        return None;
    };
    if seen.contains(t) {
        return None;
    }
    if seen.iter().any(|prev| {
        matches!(prev, Ty::Data(n, _) if n == name)
            && type_complexity(t) >= type_complexity(prev)
    }) {
        return None;
    }
    seen.push(t.clone());
    let info = types.get(name);
    let bound = info.map(|i| bind_of(&i.generics, args));
    let found = args
        .iter()
        .find_map(|arg| unfit_key_kind(arg, types, seen))
        .or_else(|| {
            info.zip(bound).and_then(|(i, b)| {
                i.fields.iter().find_map(|(_, ty, _)| {
                    let concrete = Checker::substitute(ty, &b);
                    unfit_key_kind(&concrete, types, seen)
                })
            })
        });
    seen.pop();
    found
}

/// Returns the inner part of a map key type that lacks exact equality.
/// Lists, maps, `struct`, and `entity` are valid when all contents are exact;
/// cell handles compare by identity rather than content.
pub(crate) fn unfit_part(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
) -> Option<String> {
    unfit_seen(t, types, &mut Vec::new())
}

pub(crate) fn unfit_seen(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
    seen: &mut Vec<String>,
) -> Option<String> {
    match t {
        Ty::Bool
        | Ty::Int(_)
        | Ty::Decimal
        | Ty::Char
        | Ty::Str
        | Ty::Addr(_) => None,
        Ty::Optional(inner, faults) => unfit_seen(inner, types, seen)
            .or_else(|| {
                faults.types().find_map(|t| unfit_seen(t, types, seen))
            }),
        Ty::List(inner) => unfit_seen(inner, types, seen),
        Ty::Map(_, _, MapKind::Tree) => Some(t.name()),
        Ty::Map(key, value, MapKind::Hash) => {
            unfit_seen(key, types, seen)
                .or_else(|| unfit_seen(value, types, seen))
        }
        Ty::Data(name, args) => {
            let info = types.get(name)?;
            if info.kind == TypeKind::Cell {
                return Some(name.clone());
            }
            let here = t.name();
            if seen.contains(&here) {
                return Some(name.clone());
            }
            seen.push(here);
            let bound = bind_of(&info.generics, args);
            let unstable =
                info.fields.iter().find_map(|(_, ty, _)| {
                    let concrete = Checker::substitute(ty, &bound);
                    if supplied_key_type(ty) {
                        unfit_part(&concrete, types)
                    } else {
                        unfit_seen(&concrete, types, seen)
                    }
                });
            seen.pop();
            unstable
        }
        _ => Some(t.name()),
    }
}

pub(crate) fn supplied_key_type(ty: &Ty) -> bool {
    match ty {
        Ty::Var(_) => true,
        Ty::Optional(inner, _) => supplied_key_type(inner),
        _ => false,
    }
}

impl<'a> Checker<'a> {
    /// Checks indexing (`items[i]`). Lists require an integer index; maps accept
    /// keys by read-only reference on lookup, while writes move the key into the map.
    pub(crate) fn item_at(
        &mut self,
        owner: &Ty,
        at: &Expr,
        span: Span,
        reads: bool,
    ) -> Option<Ty> {
        if let Ty::Map(key, value, _) = owner {
            let (key, value) = ((**key).clone(), (**value).clone());
            if let Some(t) = self.expr(at, Some(&key)) {
                let t = if reads { t.behind().clone() } else { t };
                if t != key {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4026,
                            format!(
                                "the key here is `{}`, but this is \
                                    `{}`",
                                key.name(),
                                t.name()
                            ),
                            at.span,
                        )
                        .with_note(
                            "the language has no implicit conversions",
                        ),
                    );
                }
            }
            return Some(value);
        }
        let Ty::List(item) = owner else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4025,
                    format!(
                        "indexing takes from a list or a map, but \
this is `{}`",
                        owner.name()
                    ),
                    span,
                )
                .with_note(match owner {
                    Ty::Str => {
                        "strings are not indexed: a place in a \
string is not a number"
                    }
                    Ty::Span(_) | Ty::MutSpan(_) => {
                        "a view is read with `.get(i)` and written \
                         with `.set(i, v)`"
                    }
                    _ => "lists and maps have places",
                }),
            );
            return None;
        };
        let want = Ty::Int(IntWidth::signed(64));
        if let Some(t) = self.expr(at, Some(&want)) {
            if !matches!(t, Ty::Int(_)) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4026,
                        format!(
                            "a place is an integer, but this is \
                            `{}`",
                            t.name()
                        ),
                        at.span,
                    )
                    .with_note(
                        "the language has no implicit \
                        conversions",
                    ),
                );
            }
        }
        Some((**item).clone())
    }
}

impl<'a> Checker<'a> {
    /// Checks `i within items`: integer on the left, list on the right, `bool` result.
    /// Avoids manual off-by-one and wrong-list bounds bugs.
    pub(crate) fn within(
        &mut self,
        at: &Expr,
        list: &Expr,
    ) -> Option<Ty> {
        let right = self.expr(list, None).map(|t| t.behind().clone());
        if let Some(Ty::Map(key, _, _)) = right {
            let key = *key;
            if let Some(t) = self.expr(at, Some(&key)) {
                if *t.behind() != key {
                    self.sink.error(
                        codes::E4026,
                        format!(
                            "the key here is `{}`, but this is `{}`",
                            key.name(),
                            t.name()
                        ),
                        at.span,
                    );
                }
            }
            return Some(Ty::Bool);
        }
        let want = Ty::Int(IntWidth::signed(64));
        if let Some(t) = self.expr(at, Some(&want)) {
            if !matches!(t, Ty::Int(_)) {
                self.sink.error(
                    codes::E4026,
                    format!(
                        "left of `within`: a place, but this is `{}`",
                        t.name()
                    ),
                    at.span,
                );
            }
        }
        if let Some(t) = right {
            if !matches!(t, Ty::List(_)) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4025,
                        format!(
                            "right of `within` is a list or a map, \
but this is `{}`",
                            t.name()
                        ),
                        list.span,
                    )
                    .with_note("lists and maps have bounds"),
                );
            }
        }
        Some(Ty::Bool)
    }
}

impl<'a> Checker<'a> {
    /// Checks built-in methods on maps.
    pub(crate) fn map_method(
        &mut self,
        key: &Ty,
        value: &Ty,
        kind: MapKind,
        name: &str,
        span: Span,
        args: &[Expr],
        receiver: &Expr,
    ) -> Option<Ty> {
        let (params, result, writes): (Vec<Ty>, Ty, bool) = match name
        {
            "len" => (vec![], Ty::Int(IntWidth::signed(64)), false),
            "is_empty" => (vec![], Ty::Bool, false),
            "put" => {
                (vec![key.clone(), value.clone()], Ty::Unit, true)
            }
            "get" => (
                vec![key.clone()],
                Ty::optional(value.clone()),
                false,
            ),
            "remove" => (
                vec![key.clone()],
                Ty::optional(value.clone()),
                true,
            ),
            "keys" if matches!(kind, MapKind::Hash) => {
                if !self.copyable(key) {
                    if self.missing_copyable(key).is_some() {
                        let whole = Ty::Map(
                            Box::new(key.clone()),
                            Box::new(value.clone()),
                            kind,
                        );
                        self.refuse_copy(key, &whole, span);
                    } else {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E5016,
                                format!(
                                    "`keys` would copy every `{}` key: \
                                     one word would copy all of them",
                                    key.name()
                                ),
                                span,
                            )
                            .with_help(
                                "walk the map through a reference: \
                                 `view as Ref<...> = m.ref(); \
                                 for key in view`",
                            ),
                        );
                    }
                    return None;
                }
                (vec![], Ty::List(Box::new(key.clone())), false)
            }
            "copy" => {
                let whole = Ty::Map(
                    Box::new(key.clone()),
                    Box::new(value.clone()),
                    kind,
                );
                if !self.copyable(key) {
                    self.refuse_copy(key, &whole, span);
                    return None;
                }
                if !self.copyable(value) {
                    self.refuse_copy(value, &whole, span);
                    return None;
                }
                (vec![], whole, false)
            }
            other => {
                let owner_name = match kind {
                    MapKind::Hash => "map",
                    MapKind::Tree => "TreeMap",
                };
                let said = Diagnostic::error(
                    codes::E4012,
                    format!("{owner_name} has no method `{other}`"),
                    span,
                );
                self.sink.push(if other == "get_or" {
                    said.with_note("ask and replace: `m.get(k).or(d)`")
                } else if matches!(kind, MapKind::Tree) {
                    said.with_note(
                        "there are: len, is_empty, put, get, remove, \
                         copy",
                    )
                } else {
                    said.with_note(
                        "there are: len, is_empty, put, get, remove, \
                         keys, copy",
                    )
                });
                return None;
            }
        };
        if writes && !self.writable(receiver) {
            let (why, note) = self.not_writable(receiver);
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`{name}` changes the map, but it {why}"
                    ),
                    receiver.span,
                )
                .with_note(note),
            );
        }
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                span,
            );
        }
        if matches!(name, "get" | "remove") {
            self.read_arguments(args, &params);
        } else {
            self.arguments(args, &params);
        }
        if writes {
            self.args_escape(receiver, args);
        }
        Some(result)
    }
}
