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
    payloads: &Payloads,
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
            resolution,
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
            loop_scopes: Vec::new(),
            generics: Vec::new(),
            caps: HashMap::new(),
            effect_scope: Vec::new(),
            in_check: true,
            fault_statement: false,
            fresh_fault: false,
            frames: Vec::new(),
            top_undos: BTreeSet::new(),
            undoable: Vec::new(),
            mut_aliases: HashMap::new(),
            mut_alias_bases: HashMap::new(),
            next_frame: None,
            making: None,
            answering: false,
            in_atomic: false,
            in_arena: 0,
            arena_body: None,
                floors: Vec::new(),
                undo_frames: Vec::new(),
                text_name_ok: false,
        };
        c.scopes.push(HashMap::new());
        c.block(&d.body.statements);
        c.scopes.pop();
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

/// Function parameters whose type carries heap memory.
pub fn owning_params(
    program: &fortis_tree::Program,
    f: &fortis_tree::Function,
    resolution: &fortis_tree::Resolution,
) -> Vec<fortis_tree::BindingId> {
    owning_params_of(program, &f.params, resolution)
}

/// Owning parameters of any body. A method receiver belongs to the caller
/// and is excluded.
pub fn owning_params_of(
    program: &fortis_tree::Program,
    params: &[fortis_tree::Param],
    resolution: &fortis_tree::Resolution,
) -> Vec<fortis_tree::BindingId> {
    let mut out = Vec::new();
    for p in params {
        if owns_param(program, &p.ty) {
            if let Some(id) =
                resolution.declared_at(p.name_span, &p.name)
            {
                out.push(id);
            }
        }
    }
    out
}
