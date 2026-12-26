use super::*;

impl<'a> Checker<'a> {
    /// Checks `assert` and `invariant` conditions: must strictly have type `bool`.
    pub(crate) fn proof(&mut self, e: &Expr, word: &str) {
        let Some(t) = self.expr(e, Some(&Ty::Bool)) else {
            return;
        };
        if t == Ty::Bool {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4020,
                format!(
                    "`{word}` checks a `bool`, but this is `{}`",
                    t.name()
                ),
                e.span,
            )
            .with_note("compare: `==`, `>`, `<`"),
        );
    }
}

/// Checks `test` and `scenario` bodies as regular value-less bodies, additionally
/// checking that held scenario invariants do not outlive referenced bindings.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_proofs(
    program: &Program,
    declared: &HashMap<&str, Signature>,
    consts: &HashMap<String, Binding>,
    builtins: &HashMap<&'static str, Builtin>,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    panics: &mut Vec<Span>,
    question_panics: &mut Vec<Span>,
    sink: &mut Sink,
    resolution: &Resolution,
    typed: &mut Types,
    notes: &mut Notes,
) {
    proof_lifetimes::no_invariant_program(program, sink);
    let layout = Layout::new(program);
    let mut names: Vec<(&str, &str)> = Vec::new();
    for d in &program.tests {
        if let Some((_, kind)) =
            names.iter().find(|(n, _)| *n == d.name)
        {
            sink.error(
                codes::E3002,
                format!(
                    "`{}` is taken in this scope: {kind} above",
                    d.name
                ),
                d.name_span,
            );
            continue;
        }
        names.push((&d.name, d.kind.word()));

        if d.kind == TestKind::Test {
            proof_lifetimes::no_invariant(&d.body.statements, sink);
        }
        if d.kind == TestKind::Scenario {
            proof_lifetimes::short_lived(&d.body, resolution, sink);
        }

        let mut c = Checker {
            typed,
            notes,
            sink,
            consts: &consts,
            builtins,
            functions: declared,
            enums,
            types,
            payloads,
            layout: &layout,
            panics,
            question_panics,
            result: None,
            result_place: None,
            scopes: Vec::new(),
            loops: 0,
            generics: Vec::new(),
            caps: HashMap::new(),
            effect_scope: Vec::new(),
            in_check: true,
            frames: Vec::new(),
            top_undos: BTreeSet::new(),
            undoable: Vec::new(),
            mut_aliases: HashMap::new(),
            next_frame: None,
            making: None,
            answering: false,
            in_atomic: false,
            in_arena: 0,
            arena_level: 0,
                floors: Vec::new(),
        };
        c.scopes.push(HashMap::new());
        c.block(&d.body.statements);
        c.scopes.pop();
    }
}

/// Returns spans of expressions whose types own heap memory behind a handle.
/// Combined with IR places by ownership analysis to track drops; scalars are
/// excluded because they copy by value.
pub fn node_spans(program: &Program) -> NodeTable<Span> {
    let mut out = NodeTable::new();
    for f in &program.functions {
        record_fn_spans(f, &mut out);
    }
    for d in &program.types {
        for field in &d.fields {
            if let Some(e) = &field.default {
                record_expr_spans(e, &mut out);
            }
        }
        if let Some(m) = &d.make {
            record_block_spans(&m.body, &mut out);
        }
        for m in &d.methods {
            record_block_spans(&m.body, &mut out);
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for field in &v.fields {
                if let Some(def) = &field.default {
                    record_expr_spans(def, &mut out);
                }
            }
        }
    }
    for c in &program.consts {
        record_expr_spans(&c.value, &mut out);
    }
    for t in &program.tests {
        record_block_spans(&t.body, &mut out);
    }
    out
}

fn record_fn_spans(f: &Function, out: &mut NodeTable<Span>) {
    out.insert(f.id, f.name_span);
    for req in &f.requires {
        record_expr_spans(req, out);
    }
    record_block_spans(&f.body, out);
}

fn record_block_spans(b: &Block, out: &mut NodeTable<Span>) {
    out.insert(b.id, b.span);
    for s in &b.statements {
        record_stmt_spans(s, out);
    }
}

fn record_stmt_spans(s: &Stmt, out: &mut NodeTable<Span>) {
    match s {
        Stmt::Let(l) => {
            out.insert(l.id, l.name_span);
            record_expr_spans(&l.value, out);
        }
        Stmt::Fn(f) => record_fn_spans(f, out),
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => record_expr_spans(e, out),
        Stmt::If(i) => {
            record_expr_spans(&i.cond, out);
            record_block_spans(&i.then_block, out);
            if let Some(b) = &i.else_block {
                record_block_spans(b, out);
            }
        }
        Stmt::While(w) => {
            record_expr_spans(&w.cond, out);
            record_block_spans(&w.body, out);
        }
        Stmt::Undo(b) => record_block_spans(b, out),
        Stmt::For(f) => {
            out.insert(f.id, f.name_span);
            record_expr_spans(&f.source, out);
            record_block_spans(&f.body, out);
        }
        Stmt::Assign(a) => {
            out.insert(a.id, compound_span(a));
            out.insert(a.root_id, a.name_span);
            if let Some(ptr) = &a.deref {
                record_expr_spans(ptr, out);
            }
            for step in &a.path {
                if let Step::Index(e) = step {
                    record_expr_spans(e, out);
                }
            }
            record_expr_spans(&a.value, out);
        }
        Stmt::Return(r) => {
            if let Some(e) = &r.value {
                record_expr_spans(e, out);
            }
        }
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

fn record_pattern_spans(p: &Pattern, out: &mut NodeTable<Span>) {
    match p {
        Pattern::Literal(e) => record_expr_spans(e, out),
        Pattern::Range { id, start, end, span } => {
            out.insert(*id, *span);
            record_expr_spans(start, out);
            if let Some(end) = end {
                record_expr_spans(end, out);
            }
        }
        Pattern::Record { id, fields, span, .. } => {
            out.insert(*id, *span);
            for f in fields {
                out.insert(f.id, f.name_span);
                record_pattern_spans(&f.pattern, out);
            }
        }
        Pattern::VariantWith { id, base, variant_span, args, .. } => {
            out.insert(*id, *variant_span);
            record_expr_spans(base, out);
            for arg in args {
                record_pattern_spans(arg, out);
            }
        }
        Pattern::Typed { id, name_span, .. } => {
            out.insert(*id, *name_span);
        }
        Pattern::Bind { id, span, .. } => {
            out.insert(*id, *span);
        }
        Pattern::Wildcard | Pattern::Absent(_) => {}
    }
}

fn record_expr_spans(e: &Expr, out: &mut NodeTable<Span>) {
    out.insert(e.id, e.span);
    match &e.kind {
        ExprKind::Str(parts) => {
            for p in parts {
                if let StrPart::Expr(inner) = p {
                    record_expr_spans(inner, out);
                }
            }
        }
        ExprKind::Unary { value, .. } | ExprKind::Ask(value) => {
            record_expr_spans(value, out);
        }
        ExprKind::Member { base, .. }
        | ExprKind::Maybe { base, .. }
        | ExprKind::OrReturn { base } => record_expr_spans(base, out),
        ExprKind::Binary { left, right, .. } => {
            record_expr_spans(left, out);
            record_expr_spans(right, out);
        }
        ExprKind::Within { at, list } => {
            record_expr_spans(at, out);
            record_expr_spans(list, out);
        }
        ExprKind::Index { base, at } => {
            record_expr_spans(base, out);
            record_expr_spans(at, out);
        }
        ExprKind::Chain { first, rest } => {
            record_expr_spans(first, out);
            for (_, item) in rest {
                record_expr_spans(item, out);
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            for item in args {
                record_expr_spans(item, out);
            }
        }
        ExprKind::Range { start, end } => {
            record_expr_spans(start, out);
            if let Some(end) = end {
                record_expr_spans(end, out);
            }
        }
        ExprKind::CallValue { callee, args }
        | ExprKind::MethodCall { base: callee, args, .. } => {
            record_expr_spans(callee, out);
            for arg in args {
                record_expr_spans(arg, out);
            }
        }
        ExprKind::VariantLit { base, fields, .. } => {
            record_expr_spans(base, out);
            for (_, _, val) in fields {
                record_expr_spans(val, out);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, _, val) in fields {
                record_expr_spans(val, out);
            }
        }
        ExprKind::Arena(a) => {
            record_expr_spans(&a.cap, out);
            record_expr_spans(&a.site, out);
            record_block_spans(&a.body, out);
        }
        ExprKind::Fn(f) => {
            for c in &f.captures {
                out.insert(c.id, c.span);
            }
            record_fn_spans(&f.function, out);
        }
        ExprKind::Block(b) => record_block_spans(b, out),
        ExprKind::ChainCall { base, block, .. } => {
            record_expr_spans(base, out);
            for (&pid, (_, pspan)) in block.param_ids.iter().zip(&block.params) {
                out.insert(pid, *pspan);
            }
            record_block_spans(&block.body, out);
        }
        ExprKind::SearchCall { base, head, .. } => {
            record_expr_spans(base, out);
            match &**head {
                SearchHead::Arg(arg) => record_expr_spans(arg, out),
                SearchHead::Pattern { pattern, .. } => {
                    record_pattern_spans(pattern, out);
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    record_pattern_spans(pattern, out);
                    record_expr_spans(cond, out);
                }
            }
        }
        ExprKind::Match(m) => {
            record_expr_spans(&m.scrutinee, out);
            for arm in &m.arms {
                out.insert(arm.id, arm.span);
                record_pattern_spans(&arm.pattern, out);
                record_expr_spans(&arm.value, out);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty => {}
    }
}

/// Resolves MIR source locations back to the checker's node tables.
pub struct NodesBySpan {
    nodes: Vec<(Span, NodeId)>,
    method_names: Vec<(Span, NodeId)>,
}

impl NodesBySpan {
    pub fn new(program: &Program) -> Self {
        let mut nodes: Vec<_> = node_spans(program).iter().map(|(id, span)| (*span, id)).collect();
        nodes.sort_unstable_by_key(|&(span, id)| (span, id.0));
        let mut method_names = Vec::new();
        fortis_tree::walk::expressions(program, &mut |e| {
            if let ExprKind::MethodCall { name_span, .. } = &e.kind {
                method_names.push((*name_span, e.id));
            }
        });
        method_names.sort_by_key(|&(span, _)| span);
        Self { nodes, method_names }
    }

    fn matches(entries: &[(Span, NodeId)], span: Span) -> impl Iterator<Item = NodeId> + '_ {
        let end = entries.partition_point(|&(at, _)| at <= span);
        entries[..end].iter().rev().take_while(move |&&(at, _)| at == span).map(|&(_, id)| id)
    }

    pub fn at(&self, span: Span) -> impl Iterator<Item = NodeId> + '_ {
        Self::matches(&self.nodes, span)
    }

    /// Several AST nodes may share a span. Prefer the last checked node in this table.
    pub fn get<'a, T>(&self, table: &'a NodeTable<T>, span: Span) -> Option<&'a T> {
        self.at(span).find_map(|id| table.get(id))
    }

    /// Rollback MIR uses the method name span for the saved previous value.
    pub fn undo_at(&self, span: Span) -> impl Iterator<Item = NodeId> + '_ {
        Self::matches(&self.method_names, span)
    }
}

/// Builds a span-keyed projection of `types` for legacy span-based passes.
pub fn types_by_span(
    program: &Program,
    typed: &Types,
) -> HashMap<(u32, u32, u32), Ty> {
    let spans = node_spans(program);
    let mut out = HashMap::new();
    for (id, ty) in typed.iter() {
        if let Some(span) = spans.get(id) {
            out.insert((span.file, span.start, span.end), ty.clone());
        }
    }
    out
}

/// Queries heap ownership for the source locations used by MIR.
pub fn held_places<'a>(program: &Program, typed: &'a Types) -> impl Fn(Span) -> bool + 'a {
    let nodes = NodesBySpan::new(program);
    let owns = ownership(program);
    move |span| nodes.at(span).filter_map(|id| typed.get(id)).any(&owns)
}

/// Includes reversible put slots, whose MIR uses the method name span.
pub fn held_places_with_undo<'a>(
    program: &Program,
    typed: &'a Types,
    undo_old: &'a NodeTable<Ty>,
) -> impl Fn(Span) -> bool + 'a {
    let nodes = NodesBySpan::new(program);
    let owns = ownership(program);
    move |span| {
        nodes.at(span).filter_map(|id| typed.get(id)).any(&owns)
            || nodes.undo_at(span).filter_map(|id| undo_old.get(id)).any(&owns)
    }
}

/// Resolves the declarations used by repeated heap ownership queries.
pub fn ownership(program: &Program) -> impl Fn(&Ty) -> bool + use<> {
    let mut quiet = Sink::new();
    let enums = collect_enums(program, &mut quiet);
    let types = collect_types(program, &enums, &mut quiet);
    let payloads = collect_payloads(program, &enums, &types, &mut quiet);
    move |ty| carries_owned(ty, &Tables { enums: &enums, types: &types, payloads: &payloads })
}

/// Returns whether the type owns heap memory.
pub fn owns_memory(program: &Program, ty: &Ty) -> bool {
    ownership(program)(ty)
}

/// Returns whether a parameter declared by `TypeExpr` owns heap memory.
pub fn owns_param(
    program: &Program,
    ty_expr: &TypeExpr,
) -> bool {
    let mut quiet = Sink::new();
    let enums = collect_enums(program, &mut quiet);
    let types = collect_types(program, &enums, &mut quiet);
    let Some(ty) = resolve_ty(ty_expr, &enums, &types) else {
        return false;
    };
    owns_memory(program, &ty)
}
