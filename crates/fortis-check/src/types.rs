use super::*;
use std::collections::HashSet;

/// Returns the underlying type behind a reference: `Ref<T>` and `MutRef<T>` unwrap to `T`.
pub(crate) fn behind_ref(ty: &Ty) -> &Ty {
    match ty {
        Ty::Ref(inner) | Ty::MutRef(inner) => inner,
        other => other,
    }
}

/// Returns the condition span of a step block: its tail expression, or the whole block if none.
pub(crate) fn condition_span(block: &fortis_tree::InlineBlock) -> Span {
    let body = &block.body;
    match body.statements.last() {
        Some(Stmt::Expr(e)) if body.tail => e.span,
        _ => body.span,
    }
}

/// Types written directly inside `ty`.
pub(crate) fn parts(ty: &Ty) -> Vec<&Ty> {
    match ty {
        Ty::Data(_, args) => args.iter().collect(),
        Ty::Optional(t, faults) => {
            std::iter::once(&**t).chain(faults.types()).collect()
        }
        Ty::List(t)
        | Ty::Span(t)
        | Ty::MutSpan(t)
        | Ty::Ref(t)
        | Ty::MutRef(t)
        | Ty::Ptr(t)
        | Ty::MutPtr(t) => vec![&**t],
        Ty::Map(k, v, _) => vec![&**k, &**v],
        Ty::Fn(sig) => {
            sig.params.iter().chain(sig.result.as_deref()).collect()
        }
        _ => Vec::new(),
    }
}

/// Reports whether `prev` can be read out of `ty` by dropping wrappers:
/// `G<T>` out of `G<G<T>>`, but not `G<A>` out of `G<G<B>>`.
///
/// A walk that grows without end always meets such a pair, and types that
/// merely share a wrapper do not make one.
///
/// `failed` keeps the pairs already refused: without it deeply nested types
/// take exponential time.
fn grows_from(
    prev: &Ty,
    ty: &Ty,
    failed: &mut HashSet<(*const Ty, *const Ty)>,
) -> bool {
    if prev == ty {
        return true;
    }
    if failed.contains(&(prev as *const Ty, ty as *const Ty)) {
        return false;
    }
    let (small, big) = (parts(prev), parts(ty));
    let same_head = match (prev, ty) {
        (Ty::Data(a, _), Ty::Data(b, _)) => a == b,
        _ => std::mem::discriminant(prev) == std::mem::discriminant(ty),
    };
    let found = big.iter().any(|part| grows_from(prev, part, failed))
        || same_head
            && !small.is_empty()
            && small.len() == big.len()
            && small
                .iter()
                .zip(&big)
                .all(|(a, b)| grows_from(a, b, failed));
    if !found {
        failed.insert((prev, ty));
    }
    found
}

/// Reports whether `ty` is `prev` again or has the same declaration and
/// grows from it.
pub fn grown(prev: &Ty, ty: &Ty) -> bool {
    match (prev, ty) {
        (Ty::Data(a, _), Ty::Data(b, _)) => {
            a == b && grows_from(prev, ty, &mut HashSet::new())
        },
        _ => prev == ty,
    }
}

/// Fields of enum variants keyed by `Enum.Variant`; ordered, so the variants
/// of one enum lie side by side.
pub type Payloads = BTreeMap<String, Vec<(String, Ty)>>;

/// Fields of every variant of `name`.
pub(crate) fn variant_fields<'a>(
    payloads: &'a Payloads,
    name: &str,
) -> impl Iterator<Item = &'a (String, Ty)> {
    let head = format!("{name}.");
    payloads
        .range(head.clone()..)
        .take_while(move |(k, _)| k.starts_with(&head))
        .flat_map(|(_, fields)| fields)
}

/// Types met while walking what a type holds.
#[derive(Default)]
pub struct Walk {
    /// Types from the root down to the current one.
    pub path: Vec<Ty>,
    /// Types walked in full. They did not settle the answer, so meeting one
    /// again cannot settle it either.
    done: Vec<Ty>,
}

impl Walk {
    pub fn enter(&mut self, ty: &Ty) {
        self.path.push(ty.clone());
    }

    pub fn leave(&mut self) {
        self.done.extend(self.path.pop());
    }

    pub fn finished(&self, ty: &Ty) -> bool {
        self.done.contains(ty)
    }

    pub fn met(&self, ty: &Ty) -> bool {
        self.path.contains(ty) || self.finished(ty)
    }

    /// `ty` is on the path already, or grows from a type of the same
    /// declaration there: `G<G<T>>` inside `G<T>`.
    pub fn repeats(&self, ty: &Ty) -> bool {
        self.path.iter().any(|prev| grown(prev, ty))
    }
}

/// Returns whether `ty` contains an explicit optional (`~`), ignoring bare
/// type parameters (which are checked via the `printable` capability).
pub(crate) fn holds_optional(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
) -> bool {
    reaches(ty, types, payloads, &|t| matches!(t, Ty::Optional(..)))
}

/// Returns whether `leaf` matches any type reachable from `ty` through wrappers,
/// collections, struct fields, or enum variant payloads.
pub(crate) fn reaches(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
    leaf: &dyn Fn(&Ty) -> bool,
) -> bool {
    reaches_with_growth(ty, types, payloads, true, false, &mut |t| leaf(t))
}

pub(crate) fn reaches_with_growth(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &Payloads,
    assume_match_on_growth: bool,
    only_map_values: bool,
    leaf: &mut dyn FnMut(&Ty) -> bool,
) -> bool {
    fn visit(
        ty: &Ty,
        types: &HashMap<String, TypeInfo>,
        payloads: &Payloads,
        assume_match_on_growth: bool,
        only_map_values: bool,
        leaf: &mut dyn FnMut(&Ty) -> bool,
        seen: &mut Walk,
    ) -> bool {
        if leaf(ty) {
            return true;
        }
        match ty {
            Ty::Optional(t, faults) => std::iter::once(&**t)
                .chain(faults.types())
                .any(|t| visit(t, types, payloads, assume_match_on_growth, only_map_values, leaf, seen)),
            Ty::List(t)
            | Ty::Span(t)
            | Ty::MutSpan(t)
            | Ty::Ref(t)
            | Ty::MutRef(t)
            | Ty::Ptr(t)
            | Ty::MutPtr(t) => visit(t, types, payloads, assume_match_on_growth, only_map_values, leaf, seen),
            Ty::Map(k, v, _) => {
                (!only_map_values
                    && visit(k, types, payloads, assume_match_on_growth, only_map_values, leaf, seen))
                    || visit(v, types, payloads, assume_match_on_growth, only_map_values, leaf, seen)
            }
            Ty::Data(name, args) => {
                if seen.met(ty) {
                    return false;
                }
                if seen.repeats(ty) {
                    return assume_match_on_growth || args.iter().any(|arg| {
                        visit(arg, types, payloads, assume_match_on_growth, only_map_values, leaf, seen)
                    });
                }
                seen.enter(ty);
                let found = types.get(name).is_some_and(|d| {
                    let bound = d
                        .generics
                        .iter()
                        .cloned()
                        .zip(args.iter().cloned())
                        .collect();
                    d.fields.iter().any(|(_, t, _)| {
                        visit(
                            &Checker::substitute(t, &bound),
                            types,
                            payloads,
                            assume_match_on_growth,
                            only_map_values,
                            leaf,
                            seen,
                        )
                    })
                });
                seen.leave();
                found
            }
            Ty::Enum(name) => {
                if seen.met(ty) {
                    return false;
                }
                seen.enter(ty);
                let found = variant_fields(payloads, name).any(|(_, t)| {
                    visit(t, types, payloads, assume_match_on_growth, only_map_values, leaf, seen)
                });
                seen.leave();
                found
            }
            Ty::Decimal
            | Ty::Var(_)
            | Ty::Cause
            | Ty::Bool
            | Ty::Int(_)
            | Ty::Float(_)
            | Ty::Char
            | Ty::Str
            | Ty::Text
            | Ty::Range(_)
            | Ty::Resource
            | Ty::Arena
            | Ty::Cell(_)
            | Ty::Addr(_)
            | Ty::Fn(_)
            | Ty::Unit => false,
        }
    }
    visit(
        ty,
        types,
        payloads,
        assume_match_on_growth,
        only_map_values,
        leaf,
        &mut Walk::default(),
    )
}

/// Counts how many `~` layers wrap `actual` inside `expected` (for example,
/// `int` to `~(~int)` is 2). Returns 0 if `expected` does not contain `actual`.
pub(crate) fn layers_apart(actual: &Ty, expected: &Ty) -> usize {
    let mut place = expected;
    let mut layers = 0;
    while let Ty::Optional(inner, _) = place {
        layers += 1;
        if **inner == *actual {
            return layers;
        }
        place = inner;
    }
    0
}

/// Returns the trap reasons emitted by a binary arithmetic operation:
/// division by zero first, then overflow, matching native codegen order.
pub(crate) fn arithmetic_reasons(op: BinOp, ty: Option<&Ty>) -> &'static [Reason] {
    const OVERFLOW: [Reason; 1] = [Reason::ArithmeticOverflow];
    const BY_ZERO: [Reason; 1] = [Reason::DivisionByZero];
    const DIVISION: [Reason; 2] =
        [Reason::DivisionByZero, Reason::ArithmeticOverflow];
    match op {
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Shl
        | BinOp::Shr => &OVERFLOW,
        BinOp::Div => &DIVISION,
        BinOp::Rem if matches!(ty, Some(Ty::Decimal)) => &DIVISION,
        BinOp::Rem => &BY_ZERO,
        _ => &[],
    }
}

/// Unwraps one `~T` layer from an expected type to guide literals inside.
///
/// Integer literals take their width from context, so `~i8` propagates `i8`
/// to an integer literal wrapped into it.
pub(crate) fn payload(expected: Option<&Ty>) -> Option<&Ty> {
    match expected {
        Some(Ty::Optional(inner, _)) => Some(inner),
        other => other,
    }
}

/// Function signature: parameter types, return type, generics, and contracts.
///
/// Collected before checking bodies so functions can call declarations that
/// appear later in the file regardless of order.
pub struct Signature {
    pub(crate) params: Vec<Ty>,
    pub(crate) result: Option<Ty>,
    /// Type-parameter names. Empty for non-generic functions.
    pub(crate) generics: Vec<String>,
    /// Capability bounds on type parameters (such as `<T: ordered>`).
    pub(crate) bounds: HashMap<String, Caps>,
    /// True when a parameter or return type failed to resolve and was already
    /// reported. The function stays registered to avoid false undeclared-function errors.
    pub(crate) refused: bool,
    /// Spans of `requires ...` preconditions: a false condition stops the
    /// program with `R1020` before the body runs.
    pub(crate) requires: Vec<(u32, u32, u32)>,
    /// Declared contract: positive effect boundary and guarantees.
    pub(crate) spec: ContractSpec,
    /// Effect parameters `(E)` on the signature: name and call-edge identifier.
    pub(crate) scope: Vec<(String, EffectParamId)>,
}

/// Converts a function declaration into its `Signature`.
pub(crate) fn signature(
    f: &Function,
    sink: &mut Sink,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    resolution: &Resolution,
) -> Option<Signature> {
    if f.name == "main"
        && (!f.params.is_empty()
            || !f.generics.is_empty()
            || f.result.is_some()
            || f.effects.is_some())
    {
        sink.push(
            Diagnostic::error(
                codes::E3008,
                "`main` has one signature: `main() { ... }`",
                f.name_span,
            )
            .with_label("this entry point has a different signature")
            .with_note("no parameters, no `<T>`, no result, no list"),
        );
        return None;
    }
    let generics: Vec<String> = type_names(&f.generics);
    let scope = effect_scope(&f.generics, f.name_span);
    let mut params = Vec::new();
    for p in &f.params {
        match resolve_in(&p.ty, enums, types, &generics, &scope) {
            Some(t) => params.push(t),
            None => {
                sink.error(
                    codes::E4002,
                    format!("unknown type `{}`", p.ty),
                    p.ty.span,
                );
                return None;
            }
        }
    }
    let result = match &f.result {
        None => None,
        Some(name) => {
            match resolve_in(name, enums, types, &generics, &scope) {
                Some(t) => Some(t),
                None => {
                    sink.error(
                        codes::E4002,
                        format!("unknown type `{name}`"),
                        name.span,
                    );
                    return None;
                }
            }
        }
    };
    let _ = resolution;
    let mut spec = ContractSpec::from_effects(f.effects.as_deref(), &scope);
    spec.ensures = !f.ensures.is_empty();
    Some(Signature {
        params,
        result,
        generics,
        bounds: capabilities::caps_of(&f.generics),
        refused: false,
        spec,
        scope,
        requires: f
            .requires
            .iter()
            .map(|c| (c.span.file, c.span.start, c.span.end))
            .collect(),
    })
}

/// Checks that type, enum, and constant names do not collide with any other
/// declaration across kinds, and forbids declaring reserved names `state` and `State`.
///
/// Syntax alone cannot distinguish kinds in `F()` or `F::V`, and module surfaces
/// export bare names. Only functions in different modules may share a name.
/// `state` is reserved for method receivers and `State` for the enclosing type.
pub(crate) fn refuse_reserved_names(
    program: &Program,
    resolution: &Resolution,
    sink: &mut Sink,
) {
    use fortis_tree::BindingKind;
    let mut seen: std::collections::HashSet<(u32, u32, u32)> =
        std::collections::HashSet::new();
    let mut refuse = |name: &str, what: Option<&str>, at: Span| {
        let name = name.rsplit("::").next().unwrap_or(name);
        if name.starts_with("fortis_") {
            if seen.insert((at.file, at.start, at.end)) {
                sink.push(
                    Diagnostic::error(
                        codes::E3006,
                        "names beginning with `fortis_` belong to the \
                         standard library",
                        at,
                    )
                    .with_label("this name is reserved")
                    .with_note("choose another name"),
                );
            }
            return;
        }
        let Some(what) = what else { return };
        if name != "state" && name != "State" {
            return;
        }
        let says = if name == "state" {
            format!("`state` is the receiver of a method; a {what} \
                     cannot take its name")
        } else {
            format!("`State` is the type a declaration stands in; a \
                     {what} cannot take its name")
        };
        sink.push(
            Diagnostic::error(codes::E3006, says, at)
                .with_label("this name is reserved")
                .with_note("choose another name"),
        );
    };
    for f in &program.functions {
        refuse(&f.name, Some("function"), f.name_span);
    }
    for e in &program.enums {
        refuse(&e.name, Some("type"), e.name_span);
        for v in &e.variants {
            refuse(&v.name, None, v.name_span);
            for f in &v.fields {
                refuse(&f.name, None, f.name_span);
            }
        }
    }
    for d in &program.types {
        refuse(&d.name, Some("type"), d.name_span);
        for f in &d.fields {
            refuse(&f.name, Some("field"), f.name_span);
        }
        for m in &d.methods {
            refuse(&m.name, Some("method"), m.name_span);
        }
    }
    for t in &program.tests {
        refuse(&t.name, None, t.name_span);
    }
    for b in &resolution.bindings {
        if b.kind == BindingKind::Capture
            && b.name.rsplit("::").next().unwrap_or(&b.name)
                .starts_with("fortis_")
        {
            continue;
        }
        if b.kind == BindingKind::Parameter {
            refuse(&b.name, None, b.span);
            continue;
        }
        let what = match b.kind {
            BindingKind::Local => "variable",
            BindingKind::Iteration => "loop variable",
            BindingKind::PatternBinding => "pattern name",
            BindingKind::Arena => "arena name",
            BindingKind::BlockParam => "block parameter",
            BindingKind::Function => "nested function",
            BindingKind::Capture => "captured name",
            BindingKind::Parameter
            | BindingKind::Receiver
            | BindingKind::Constant => continue,
        };
        refuse(&b.name, Some(what), b.span);
    }
}

pub(crate) fn kinds_share_no_name(program: &Program, sink: &mut Sink) -> bool {
    let mut all: Vec<(&str, &str, Span)> = Vec::new();
    for f in &program.functions {
        let bare = f.name.rsplit("::").next().unwrap_or(&f.name);
        all.push((bare, "a function", f.name_span));
    }
    for d in &program.types {
        all.push((&d.name, "a type", d.name_span));
    }
    for e in &program.enums {
        all.push((&e.name, "an enum", e.name_span));
    }
    for c in &program.consts {
        all.push((&c.name, "a constant", c.name_span));
    }
    all.sort_by_key(|(_, _, at)| (at.file, at.start));
    let mut first: HashMap<(u32, &str), &str> = HashMap::new();
    let mut kept = true;
    for (name, kind, at) in all {
        let bare = name.rsplit("::").next().unwrap_or(name);
        let key = (at.file, bare);
        let Some(was) = first.get(&key).copied() else {
            first.insert(key, kind);
            continue;
        };
        let typed = |k: &str| k == "a type" || k == "an enum";
        let same = was == kind || (typed(was) && typed(kind));
        if same {
            continue;
        }
        sink.push(
            Diagnostic::error(
                codes::E3002,
                format!("`{name}` is already declared as {was}"),
                at,
            )
            .with_label(format!("this is {kind}"))
            .with_note(
                "a type, an enum or a constant shares its name with \
                 nothing else in the file",
            ),
        );
        kept = false;
    }
    kept
}

/// Collects all declared enums.
pub(crate) fn collect_enums(
    program: &Program,
    sink: &mut Sink,
) -> HashMap<String, Vec<String>> {
    let mut out: HashMap<String, Vec<String>> = HashMap::new();
    let mut names = BTreeSet::new();
    for e in &program.enums {
        if !names.insert((e.name_span.file, &e.name)) {
            sink.error(
                codes::E3002,
                format!("enum `{}` is already declared", e.name),
                e.name_span,
            );
            continue;
        }
        let mut variants = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for v in &e.variants {
            if !seen.insert(v.name.as_str()) {
                sink.error(
                    codes::E3003,
                    format!("variant `{}` is repeated", v.name),
                    v.name_span,
                );
                continue;
            }
            variants.push(v.name.clone());
        }
        out.insert(e.name.clone(), variants);
    }
    out
}

/// Refuses `Text` everywhere except the whole type of a parameter.
pub(crate) fn check_text_types(program: &Program, sink: &mut Sink) {
    use fortis_tree::{ExprKind, Pattern, SearchHead, Stmt};

    fn refuse(at: Span, sink: &mut Sink) {
        sink.push(
            Diagnostic::error(
                codes::E5033,
                "`Text` is only the type of a parameter",
                at,
            )
            .with_help("store a `string`: `\"{text}\"` builds one"),
        );
    }
    fn ty_expr(ty: &TypeExpr, whole_param: bool, sink: &mut Sink) {
        match &ty.kind {
            TypeExprKind::Named { name, args, .. } => {
                if name == "Text" {
                    if !args.is_empty() || !whole_param {
                        refuse(ty.span, sink);
                    }
                    for a in args {
                        ty_expr(a, false, sink);
                    }
                    return;
                }
                for a in args {
                    ty_expr(a, false, sink);
                }
            }
            TypeExprKind::Optional(inner, faults) => {
                ty_expr(inner, false, sink);
                for fault in faults {
                    if let FaultExpr::Type(t) = fault {
                        ty_expr(t, false, sink);
                    }
                }
            }
            TypeExprKind::Ptr { inner, .. } => ty_expr(inner, false, sink),
            TypeExprKind::Group(inner) => ty_expr(inner, whole_param, sink),
            TypeExprKind::Fn { params, result, .. } => {
                for p in params {
                    ty_expr(p, true, sink);
                }
                if let Some(r) = result {
                    ty_expr(r, false, sink);
                }
            }
        }
    }
    fn params(ps: &[fortis_tree::Param], whole_ok: bool, sink: &mut Sink) {
        for p in ps {
            ty_expr(&p.ty, whole_ok && !p.is_mut, sink);
        }
    }
    fn pattern_types(pat: &Pattern, sink: &mut Sink) {
        match pat {
            Pattern::Record { fields, .. } => {
                for f in fields {
                    pattern_types(&f.pattern, sink);
                }
            }
            Pattern::VariantWith { args, .. } => {
                for a in args {
                    pattern_types(a, sink);
                }
            }
            Pattern::Fault { inner, .. } => pattern_types(inner, sink),
            Pattern::Typed { ty, .. } => ty_expr(ty, false, sink),
            _ => {}
        }
    }
    fn expr_types(e: &Expr, sink: &mut Sink) {
        match &e.kind {
            ExprKind::Call { generic_args, .. }
            | ExprKind::StructLit { generic_args, .. }
            | ExprKind::VariantLit { generic_args, .. } => {
                for a in generic_args {
                    ty_expr(a, false, sink);
                }
            }
            ExprKind::Match(m) => {
                for a in &m.arms {
                    pattern_types(&a.pattern, sink);
                }
            }
            ExprKind::SearchCall { head, .. } => match &**head {
                SearchHead::Pattern { pattern, .. }
                | SearchHead::Bind { pattern, .. } => {
                    pattern_types(pattern, sink);
                }
                SearchHead::Arg(_) => {}
            },
            _ => {}
        }
    }
    fn walk_exprs<'a>(
        e: &'a Expr,
        sink: &mut Sink,
        pending: &mut Vec<&'a Block>,
    ) {
        walk_expr(e, &mut |node| {
            node_types(node, sink, pending);
            None
        });
    }
    fn node_types<'a>(
        node: BodyNode<'a>,
        sink: &mut Sink,
        pending: &mut Vec<&'a Block>,
    ) {
        match node {
            BodyNode::Stmt(Stmt::Let(l)) => ty_expr(&l.ty, false, sink),
            BodyNode::Stmt(Stmt::Fn(f)) => {
                function(f, true, sink, pending);
                pending.push(&f.body);
            }
            BodyNode::Expr(x) => {
                expr_types(x, sink);
                if let ExprKind::Fn(f) = &x.kind {
                    function(&f.function, true, sink, pending);
                    pending.push(&f.function.body);
                }
            }
            BodyNode::Stmt(_) => {}
        }
    }
    fn function<'a>(
        f: &'a Function,
        whole_ok: bool,
        sink: &mut Sink,
        pending: &mut Vec<&'a Block>,
    ) {
        params(&f.params, whole_ok, sink);
        if let Some(r) = &f.result {
            ty_expr(r, false, sink);
        }
        for e in &f.requires {
            walk_exprs(e, sink, pending);
        }
        for clause in &f.ensures {
            walk_exprs(&clause.condition, sink, pending);
        }
    }

    let mut pending: Vec<&Block> = Vec::new();
    for c in &program.consts {
        ty_expr(&c.ty, false, sink);
        walk_exprs(&c.value, sink, &mut pending);
    }
    for f in &program.functions {
        function(f, true, sink, &mut pending);
        pending.push(&f.body);
    }
    for d in &program.types {
        for field in &d.fields {
            ty_expr(&field.ty, false, sink);
            if let Some(def) = &field.default {
                walk_exprs(def, sink, &mut pending);
            }
        }
        if let Some(m) = &d.make {
            params(
                &m.params,
                d.kind == fortis_tree::TypeKind::Entity,
                sink,
            );
            if let Some(r) = &m.result {
                ty_expr(r, false, sink);
            }
            pending.push(&m.body);
        }
        for m in &d.methods {
            params(&m.params, d.kind != fortis_tree::TypeKind::Cell, sink);
            if let Some(r) = &m.result {
                ty_expr(r, false, sink);
            }
            pending.push(&m.body);
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for field in &v.fields {
                ty_expr(&field.ty, false, sink);
                if let Some(def) = &field.default {
                    walk_exprs(def, sink, &mut pending);
                }
            }
        }
    }
    for t in &program.tests {
        pending.push(&t.body);
    }
    while let Some(body) = pending.pop() {
        walk_body(&body.statements, &mut |node| {
            node_types(node, sink, &mut pending);
            None
        });
    }
}

/// Resolves a syntactic `TypeExpr` against the program's type declarations.
pub(crate) fn resolve_ty(
    ty: &TypeExpr,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
) -> Option<Ty> {
    resolve_in(ty, enums, types, &[], &[])
}

pub(crate) fn resolve_in(
    ty: &TypeExpr,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    generics: &[String],
    scope: &EffectScope,
) -> Option<Ty> {
    let resolve = |inner| {
        resolve_in(inner, enums, types, generics, scope)
    };
    let (name, args) = match &ty.kind {
        TypeExprKind::Named { name, args, .. } => {
            (name.as_str(), args)
        }
        TypeExprKind::Optional(inner, faults) => {
            if faults.is_empty() {
                return None;
            }
            let inner = Box::new(resolve(inner)?);
            let mut atoms = Vec::with_capacity(faults.len());
            for fault in faults {
                atoms.push(match fault {
                    FaultExpr::Unnamed => FaultAtom::Unnamed,
                    FaultExpr::Type(ty) => match resolve(ty)? {
                        ty @ (Ty::Data(..) | Ty::Enum(_)) => FaultAtom::Type(ty),
                        _ => return None,
                    },
                });
            }
            return Some(Ty::Optional(inner, Faults::from_atoms(atoms)));
        }
        TypeExprKind::Ptr { mutable, inner } => {
            let inner = Box::new(resolve(inner)?);
            return Some(if *mutable {
                Ty::MutPtr(inner)
            } else {
                Ty::Ptr(inner)
            });
        }
        TypeExprKind::Group(inner) => return resolve(inner),
        TypeExprKind::Fn { params, result, contracts } => {
            let params = params.iter().map(resolve).collect::<Option<Vec<_>>>()?;
            let result = match result {
                Some(ty) => Some(Box::new(resolve(ty)?)),
                None => None,
            };
            let spec = ContractSpec::from_effects(
                contracts.as_deref(),
                scope,
            );
            return Some(Ty::Fn(FnType::new(params, result, spec)));
        }
    };
    if !args.is_empty() {
        return match name {
            "Cell" | "Addr" | "std::cell::Addr" => {
                let [inner] = args.as_slice() else { return None };
                let cell = inner.plain_name()?;
                if types.get(cell)?.kind != TypeKind::Cell {
                    return None;
                }
                Some(if name == "Cell" {
                    Ty::Cell(cell.to_string())
                } else {
                    Ty::Addr(cell.to_string())
                })
            }
            "Map" | "TreeMap" => {
                let [key, value] = args.as_slice() else { return None };
                let kind = if name == "TreeMap" { MapKind::Tree } else { MapKind::Hash };
                Some(Ty::Map(Box::new(resolve(key)?), Box::new(resolve(value)?), kind))
            }
            "Range" | "List" | "Span" | "MutSpan" | "Ref" | "std::Ref"
            | "MutRef" | "std::MutRef" => {
                let [item] = args.as_slice() else { return None };
                let item = resolve(item)?;
                Some(match name {
                    "Range" => match item {
                        Ty::Int(width) => Ty::Range(width),
                        _ => return None,
                    },
                    "List" => Ty::List(Box::new(item)),
                    "Span" => Ty::Span(Box::new(item)),
                    "MutSpan" => Ty::MutSpan(Box::new(item)),
                    "Ref" | "std::Ref" => Ty::Ref(Box::new(item)),
                    _ => Ty::MutRef(Box::new(item)),
                })
            }
            _ => resolve_data(name, args, types, resolve),
        };
    }
    if generics.iter().any(|g| g == name) {
        return Some(Ty::Var(name.to_string()));
    }
    if name == "Arena" {
        return Some(Ty::Arena);
    }
    if name == "Resource" {
        return Some(Ty::Resource);
    }
    if name == "Text" {
        return Some(Ty::Text);
    }
    if let Some(builtin) = Ty::from_name(name) {
        return Some(builtin);
    }
    if enums.contains_key(name) {
        return Some(Ty::Enum(name.to_string()));
    }
    if types.get(name)?.kind == TypeKind::Cell {
        return Some(Ty::Cell(name.to_string()));
    }
    resolve_data(name, args, types, resolve)
}

pub(crate) fn resolve_data<'a>(
    name: &str,
    args: &'a [TypeExpr],
    types: &HashMap<String, TypeInfo>,
    resolve: impl FnMut(&'a TypeExpr) -> Option<Ty>,
) -> Option<Ty> {
    let info = types.get(name)?;
    if args.len() != info.generics.len() {
        return None;
    }
    let args = args.iter().map(resolve).collect::<Option<_>>()?;
    Some(Ty::Data(name.to_string(), args))
}

/// Classification of what a value type can carry, computed in a single walk.
///
/// Ordered by strictness: `Nothing < Unknown < Owned < View`.
/// Views carry the strictest escape diagnostic.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Carries {
    /// Plain value: contains no owned heap handle, view, or unknown type.
    Nothing,
    /// Contains a type name whose declaration is unavailable to the checker.
    /// Treated distinctly from `Nothing` so unknown types are never assumed safe.
    Unknown(String),
    /// Owns heap memory behind a handle (`entity`, list, or map) with a single owner.
    Owned,
    /// Carries a view pointing into arena-allocated memory.
    View,
}

/// Bundled declaration tables passed to `carried` and related type queries.
pub struct Tables<'a> {
    pub enums: &'a HashMap<String, Vec<String>>,
    pub types: &'a HashMap<String, TypeInfo>,
    pub payloads: &'a Payloads,
}

/// Builds a capability lookup closure from the active generic parameter bounds.
pub(crate) fn cap_env(caps: &HashMap<String, Caps>) -> impl Fn(&str) -> Caps + '_ {
    |name| caps.get(name).copied().unwrap_or_default()
}

/// Returns whether `ty` has a well-defined zero value.
///
/// Closed list: zero is a valid value rather than absence, so `alloc_zeroed`
/// cannot fabricate zero bytes for arbitrary structs or strings.
pub(crate) fn has_zero(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Int(_) | Ty::Float(_) | Ty::Decimal | Ty::Resource
    )
}

/// Computes what `ty` carries iteratively, substituting generic arguments and
/// tracking visited canonical instantiations so `Box<int>` and `Box<Span<int>>`
/// remain distinct and recursive types terminate.
pub fn carried(ty: &Ty, tables: &Tables) -> Carries {
    carries_parts(ty, tables).0
}

/// Returns whether `ty` carries an owned handle (even if it also contains a `Span` view).
pub fn carries_owned(ty: &Ty, tables: &Tables) -> bool {
    carries_parts(ty, tables).1
}

pub(crate) fn carries_parts(ty: &Ty, tables: &Tables) -> (Carries, bool) {
    let mut queue = vec![(ty.clone(), Vec::<Ty>::new())];
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut answer = Carries::Nothing;
    let mut owned = false;
    while let Some((cur, mut ancestors)) = queue.pop() {
        if ancestors.iter().any(|prev| prev == &cur) {
            let has_opt = ancestors
                .iter()
                .any(|a| matches!(a, Ty::Optional(..)));
            if has_opt {
                answer = answer.max(Carries::Owned);
                owned = true;
            }
            continue;
        }
        if !seen.insert(cur.name()) {
            continue;
        }
        if let Ty::Data(name, _) = &cur {
            if ancestors.iter().any(|prev| grown(prev, &cur)) {
                return (Carries::Unknown(name.clone()), false);
            }
        }
        ancestors.push(cur.clone());
        match &cur {
            Ty::Span(_)
            | Ty::MutSpan(_)
            | Ty::Arena
            | Ty::Ref(_)
            | Ty::MutRef(_)
            | Ty::Ptr(_)
            | Ty::MutPtr(_) => {
                answer = answer.max(Carries::View);
            }
            Ty::Str => {
                answer = answer.max(Carries::Owned);
                owned = true;
            }
            Ty::Fn(sig) => {
                if sig.may_capture() {
                    answer = answer.max(Carries::Owned);
                    owned = true;
                }
            }
            Ty::List(inner) => {
                answer = answer.max(Carries::Owned);
                owned = true;
                queue.push(((**inner).clone(), ancestors.clone()));
            }
            Ty::Map(key, value, _) => {
                answer = answer.max(Carries::Owned);
                owned = true;
                queue.push(((**key).clone(), ancestors.clone()));
                queue.push(((**value).clone(), ancestors.clone()));
            }
            Ty::Cell(_) => {
                answer = answer.max(Carries::Owned);
                owned = true;
            }
            Ty::Addr(_) => {}
            Ty::Optional(inner, faults) => {
                queue.push(((**inner).clone(), ancestors.clone()));
                for ty in faults.types() {
                    queue.push((ty.clone(), ancestors.clone()));
                }
            }
            Ty::Data(name, args) => {
                let Some(info) = tables.types.get(name) else {
                    return (Carries::Unknown(name.clone()), false);
                };
                if info.kind == TypeKind::Entity {
                    answer = answer.max(Carries::Owned);
                    owned = true;
                }
                let bound = bind_of(&info.generics, args);
                for (_, field, _) in &info.fields {
                    queue.push((
                        Checker::substitute(field, &bound),
                        ancestors.clone(),
                    ));
                }
            }
            Ty::Enum(name) => {
                let own = Ty::optional(cur.clone());
                for (_, field) in variant_fields(tables.payloads, name) {
                    if *field == own {
                        answer = answer.max(Carries::Owned);
                        owned = true;
                    }
                    queue.push((field.clone(), ancestors.clone()));
                }
            }
            _ => {}
        }
    }
    (answer, owned)
}

/// Returns whether `ty` carries a view into arena memory directly or through
/// generic wrappers or variant payloads, delegating to `carried`.
pub fn carries_view(ty: &Ty, tables: &Tables) -> bool {
    carried(ty, tables) == Carries::View
}

/// Returns typed signatures (parameters and optional return type) for all
/// non-generic functions whose types resolved cleanly.
///
/// Functions with unresolved parameter or return types are omitted rather than
/// emitting truncated signatures. Generic functions are omitted because their
/// concrete signatures are built per instantiation.
pub fn signatures(
    program: &Program,
) -> Vec<(String, Vec<Ty>, Option<Ty>)> {
    declared(program)
        .into_iter()
        .filter(|(_, generics, _, _)| generics.is_empty())
        .map(|(name, _, params, result)| (name, params, result))
        .collect()
}

/// Returns signatures of generic functions (type-parameter names and types
/// containing `T`), used with `Instances` to specialize each call site.
pub fn generic_signatures(
    program: &Program,
) -> Vec<(String, Vec<String>, Vec<Ty>, Option<Ty>)> {
    declared(program)
        .into_iter()
        .filter(|(_, generics, _, _)| !generics.is_empty())
        .collect()
}

/// Collects signatures of all functions whose parameter and return types resolved.
pub(crate) fn declared(
    program: &Program,
) -> Vec<(String, Vec<String>, Vec<Ty>, Option<Ty>)> {
    let mut quiet = Sink::new();
    let enums = collect_enums(program, &mut quiet);
    let types = collect_types(program, &enums, &mut quiet);
    let mut out = Vec::new();
    for f in &program.functions {
        let generics: Vec<String> = type_names(&f.generics);
        let scope = effect_scope(&f.generics, f.name_span);
        let ty_of = |name: &TypeExpr| {
            resolve_in(name, &enums, &types, &generics, &scope)
        };
        let params: Option<Vec<Ty>> =
            f.params.iter().map(|p| ty_of(&p.ty)).collect();
        let result = match &f.result {
            Some(name) => match ty_of(name) {
                Some(ty) => Some(ty),
                None => continue,
            },
            None => None,
        };
        let Some(params) = params else {
            continue;
        };
        out.push((f.name.clone(), generics, params, result));
    }
    out
}
