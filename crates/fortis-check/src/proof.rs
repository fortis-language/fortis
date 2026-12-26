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
    typed: &mut HashMap<(u32, u32, u32), Ty>,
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
pub fn held_places(
    program: &Program,
    typed: &Types,
) -> std::collections::HashSet<(u32, u32, u32)> {
    let mut quiet = Sink::new();
    let enums = collect_enums(program, &mut quiet);
    let types = collect_types(program, &enums, &mut quiet);
    let payloads =
        collect_payloads(program, &enums, &types, &mut quiet);
    let tables = Tables {
        enums: &enums,
        types: &types,
        payloads: &payloads,
    };
    typed
        .iter()
        .filter(|(_, ty)| carries_owned(ty, &tables))
        .map(|(key, _)| *key)
        .collect()
}

/// Returns whether `ty` owns heap memory behind a handle (list, map, or entity).
pub fn owns_memory(program: &Program, ty: &Ty) -> bool {
    let mut quiet = Sink::new();
    let enums = collect_enums(program, &mut quiet);
    let types = collect_types(program, &enums, &mut quiet);
    let payloads =
        collect_payloads(program, &enums, &types, &mut quiet);
    let tables = Tables {
        enums: &enums,
        types: &types,
        payloads: &payloads,
    };
    carries_owned(ty, &tables)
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
