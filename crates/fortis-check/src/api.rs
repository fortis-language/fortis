use super::*;

/// Returns the built-in functions known before reading a program, mapping
/// each name to the expected argument types (`None` accepts any value).
///
/// This table mirrors the interpreter conceptually without sharing code:
/// the checker knows names and signatures while execution knows behavior.
/// Keeping them separate preserves the boundary between compiler layers.
pub fn builtins() -> HashMap<&'static str, Builtin> {
    primitives::with_std(HashMap::from([
        ("print", vec![None]),
        ("bytes", vec![Some(Ty::Int(IntWidth::signed(64)))]),
    ]))
}

/// Signature of a built-in operation, one expected type per argument slot.
///
/// An argument count alone would not check types, letting `bytes("three")`
/// pass checking and fail at runtime where execution expects a narrower
/// type than checking proved.
///
/// `None` accepts any type. For printing, any Fortis value is accepted
/// except optionals, which printing rejects with its own rule. For range
/// bounds, types depend on the sibling bound rather than the slot index.
pub type Builtin = Vec<Option<Ty>>;

/// Checks a parsed program and returns its name resolution.
pub fn check(program: &Program, sink: &mut Sink) -> Resolution {
    check_typed(
        program,
        sink,
        &mut HashMap::new(),
        &mut Notes::default(),
        true,
        true,
    )
}

/// Inferred expression types keyed by expression span `(file, start, end)`.
pub type Types = HashMap<(u32, u32, u32), Ty>;

/// Checks types and effects before constant evaluation.
/// Arena capacity proofs run after constant values are known.
pub fn check_artifact(
    program: &Program,
    sink: &mut Sink,
) -> CheckArtifact {
    let mut types = HashMap::new();
    let mut notes = Notes::default();
    let resolution = check_typed(
        program, sink, &mut types, &mut notes, true, false,
    );
    CheckArtifact {
        resolution,
        types,
        injections: notes.injections,
        sites: notes.sites,
        instances: notes.instances,
        nested: notes.nested,
    }
}

/// Returns expression types after checking, including inferred generic arguments.
pub fn expression_types(
    program: &Program,
) -> HashMap<(u32, u32, u32), Ty> {
    let mut typed = HashMap::new();
    check_typed(
        program,
        &mut Sink::new(),
        &mut typed,
        &mut Notes::default(),
        false,
        false,
    );
    typed
}

pub(crate) fn check_typed(
    program: &Program,
    sink: &mut Sink,
    typed: &mut HashMap<(u32, u32, u32), Ty>,
    notes: &mut Notes,
    effects: bool,
    arena: bool,
) -> Resolution {
    if sink.has_errors() {
        return Resolution::default();
    }
    let mut resolution = Resolution::resolve(program);
    refuse_reserved_names(program, &resolution, sink);
    contracts::check_program(program, sink);
    let builtins = builtins();
    let enums = collect_enums(program, sink);
    let types = collect_types(program, &enums, sink);
    check_type_params(program, &enums, &types, sink);
    let payloads = collect_payloads(program, &enums, &types, sink);
    let layout = Layout::new(program);
    refuse_value_rings(program, &types, &payloads, sink);
    refuse_default_rings(program, sink);
    check_ref_types(program, &enums, &types, &payloads, sink);
    check_cell_types(program, &enums, &types, sink);
    check_ptr_types(program, &enums, &types, sink);
    let consts = const_rules::check_consts(
        program, &resolution, &enums, &types, &payloads, sink,
    );
    let one_name = kinds_share_no_name(program, sink);
    let mut declared: HashMap<&str, Signature> = HashMap::new();
    for f in &program.functions {
        if declared.contains_key(f.name.as_str()) {
            sink.push(
                Diagnostic::error(
                    codes::E3002,
                    format!(
                        "function `{}` is already declared",
                        f.name
                    ),
                    f.name_span,
                )
                .with_label("this function is declared twice")
                .with_note("a program must declare a single entry"),
            );
            continue;
        }
        if builtins.contains_key(f.name.as_str()) {
            sink.error(
                codes::E3006,
                format!(
                    "`{}` is a builtin function and cannot be \
                         redeclared",
                    f.name
                ),
                f.name_span,
            );
            continue;
        }
        let bare = f.name.rsplit("::").next().unwrap_or(&f.name);
        if bare.starts_with("fortis_") {
            sink.push(
                Diagnostic::error(
                    codes::E3006,
                    format!(
                        "name `{}` is taken: the `fortis_` prefix \
belongs to the runtime",
                        f.name
                    ),
                    f.name_span,
                )
                .with_note(
                    "generated code calls freeing, memory, traps and \
printing by these names",
                ),
            );
            continue;
        }
        match signature(f, sink, &enums, &types, &resolution) {
            Some(sig) => {
                declared.insert(&f.name, sig);
            }
            None => {
                declared.insert(
                    &f.name,
                    Signature {
                        params: Vec::new(),
                        result: None,
                        generics: Vec::new(),
                        bounds: HashMap::new(),
                        refused: true,
                        requires: Vec::new(),
                        spec: ContractSpec::default(),
                        scope: Vec::new(),
                    },
                );
            }
        }
    }
    check_map_keys(program, &enums, &types, sink);
    let mut panics = Vec::new();
    let mut question_panics = Vec::new();

    if !declared.contains_key("main") && program.tests.is_empty() {
        sink.error(
            codes::E3007,
            "the program has no `main` function",
            None,
        );
    }

    for c in &program.consts {
        let Some(want) = consts
            .get(&c.name)
            .filter(|b| b.kind != BindKind::Refused)
            .map(|b| b.ty.clone())
        else {
            continue;
        };
        let mut aside = Vec::new();
        let mut question_aside = Vec::new();
        let got = {
            let mut k = Checker {
                typed,
                notes,
                sink,
                consts: &consts,
                builtins: &builtins,
                functions: &declared,
                enums: &enums,
                types: &types,
                payloads: &payloads,
                layout: &layout,
                panics: &mut aside,
                question_panics: &mut question_aside,
                result: None,
                result_place: None,
                scopes: Vec::new(),
                loops: 0,
                generics: Vec::new(),
                caps: HashMap::new(),
                effect_scope: Vec::new(),
                in_check: false,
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
            let got = k.expr(&c.value, Some(&want));
            got.filter(|got| {
                !k.takes_declared(
                    got,
                    &want,
                    c.value.span,
                    Some(&c.ty),
                )
            })
        };
        if let Some(got) = got {
            {
                sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "`{}` is declared as `{}`, but `{}` is \
                             assigned",
                            c.name,
                            want.name(),
                            got.name()
                        ),
                        c.value.span,
                    )
                    .with_note(
                        "a constant's initial value is checked like \
                         any expression",
                    ),
                );
            }
        }
    }

    for d in &program.types {
        let mut c = Checker {
            typed,
            notes,
            sink,
            consts: &consts,
            builtins: &builtins,
            functions: &declared,
            enums: &enums,
            types: &types,
            payloads: &payloads,
            layout: &layout,
            panics: &mut panics,
            question_panics: &mut question_panics,
            result: None,
            result_place: None,
            scopes: Vec::new(),
            loops: 0,
            generics: Vec::new(),
            caps: HashMap::new(),
            effect_scope: Vec::new(),
            in_check: false,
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
        c.type_body(d);
    }

    for f in &program.functions {
        let Some(sig) =
            declared.get(f.name.as_str()).filter(|s| !s.refused)
        else {
            continue;
        };
        let mut c = Checker {
            typed,
            notes,
            sink,
            consts: &consts,
            builtins: &builtins,
            functions: &declared,
            enums: &enums,
            types: &types,
            payloads: &payloads,
            layout: &layout,
            panics: &mut panics,
            question_panics: &mut question_panics,
            result: sig.result.clone(),
            result_place: f.result.clone(),
            scopes: Vec::new(),
            loops: 0,
            generics: Vec::new(),
            caps: HashMap::new(),
            effect_scope: Vec::new(),
            in_check: false,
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
        c.function(f);
    }

    check_proofs(
        program,
        &declared,
        &consts,
        &builtins,
        &enums,
        &types,
        &payloads,
        &mut panics,
        &mut question_panics,
        sink,
        &resolution,
        typed,
        notes,
    );
    const_rules::check_indirect_method_consts(
        program,
        &resolution,
        typed,
        sink,
    );
    if one_name && effects {
        visibility::check(program, &resolution, typed, sink);
    }
    if !effects {
        return resolution;
    }
    if arena {
        static_arena::check(program, typed, sink);
    }
    for at in &notes.resets {
        resolution.mark_reset(*at);
    }
    for (at, fields) in &notes.variant_fields {
        resolution.mark_variant_fields(*at, fields.clone());
    }
    for (at, layers) in &notes.peels {
        resolution.mark_peel(*at, *layers);
    }
    for at in &notes.shown {
        resolution.mark_shown(*at);
    }
    for at in &notes.lazy_stops {
        resolution.mark_lazy_stop(*at);
    }
    for (at, takes_ref) in &notes.predicates {
        resolution.mark_predicate(*at, *takes_ref);
    }
    if !sink.has_errors() {
        lost::check(program, typed, &resolution, sink);
    }
    if !sink.has_errors() {
        moves::check_given(
            program,
            typed,
            &resolution,
            &types,
            &payloads,
            sink,
        );
    }
    let cost = cost::Cost::with_types(program, typed.clone());
    let writes = write_analysis::WriteAnalysis::analyze(
        program,
        &cost,
        &resolution,
        &declared,
        &enums,
        &types,
        &notes.subst,
    );
    let reach = graph(program, &panics, &cost, &notes.subst);
    for f in &program.functions {
        check_effects(
            f,
            &writes,
            program,
            &cost,
            &panics,
            &question_panics,
            sink,
        );
        check_reach(f, &reach, sink);
        check_write_reach(f, &writes, sink);
    }
    check_deals(program, &reach, &cost, sink);
    check_conditions(
        program,
        &cost,
        &panics,
        &reach,
        &writes,
        &resolution,
        &declared,
        &enums,
        &types,
        sink,
    );
    for f in signed_bodies(program) {
        check_effects(
            &f,
            &writes,
            program,
            &cost,
            &panics,
            &question_panics,
            sink,
        );
        check_reach(&f, &reach, sink);
        check_write_reach(&f, &writes, sink);
    }
    for f in nested_signed(program) {
        check_effects(
            &f,
            &writes,
            program,
            &cost,
            &panics,
            &question_panics,
            sink,
        );
        check_reach(&f, &reach, sink);
        check_write_reach(&f, &writes, sink);
    }
    check_map_instances(program, &enums, &types, &notes.instances, sink);
    if effects {
        let tables = Tables { enums: &enums, types: &types, payloads: &payloads };
        capabilities::check_all_bodies(program, typed, &tables, sink);
        if !sink.has_errors() {
            specializations::check(
                program,
                &notes.instances,
                typed,
                &tables,
                sink,
            );
        }
    }

    resolution
}
