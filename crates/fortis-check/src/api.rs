use super::*;

/// Returns the built-in functions known before reading a program, mapping
/// each name to the expected argument types (`None` accepts any value).
///
/// This table mirrors the interpreter conceptually without sharing code:
/// the checker knows names and signatures while execution knows behavior.
/// Keeping them separate preserves the boundary between compiler layers.
pub fn builtins() -> HashMap<&'static str, Builtin> {
    with_std(HashMap::from([
        ("print", vec![None]),
        ("bytes", vec![Some(Ty::Int(IntWidth::signed(64)))]),
    ]))
}

/// Checks a parsed program and returns its name resolution.
pub fn check(program: &Program, sink: &mut Sink) -> Resolution {
    check_typed(
        program,
        sink,
        &mut NodeTable::new(),
        &mut Notes::default(),
        true,
        true,
    )
}

/// Inferred expression and node types keyed by [`NodeId`].
pub type Types = NodeTable<Ty>;

/// Checks types and effects before constant evaluation.
/// Arena capacity proofs run after constant values are known.
pub fn check_artifact(
    program: &Program,
    sink: &mut Sink,
) -> CheckArtifact {
    artifact(program, sink, false)
}

/// Checks the program and returns its artifact with static arena checks enabled.
pub fn check_artifact_with_arena(
    program: &Program,
    sink: &mut Sink,
) -> CheckArtifact {
    artifact(program, sink, true)
}

fn artifact(program: &Program, sink: &mut Sink, arena: bool) -> CheckArtifact {
    let mut types = NodeTable::new();
    let mut notes = Notes::default();
    let resolution = check_typed(
        program, sink, &mut types, &mut notes, true, arena,
    );
    CheckArtifact {
        resolution,
        types,
        injections: notes.injections,
        sites: notes.sites,
        instances: notes.instances,
        nested: notes.nested,
        undo_old: notes.undo_old,
        resets: notes.resets,
        peels: notes.peels,
        shown: notes.shown,
        lazy_stops: notes.lazy_stops,
        predicates: notes.predicates,
        variant_fields: notes.variant_fields,
        fault_atoms: notes.fault_atoms,
        passed_faults: notes.passed_faults,
        places: notes.places,
        place_bases: notes.place_bases,
        never_success: notes.never_success,
        ensures: notes.ensures,
        contracts: Default::default(),
        unproved_entries: Vec::new(),
    }
}

/// Returns expression types after checking, including inferred generic arguments.
pub fn expression_types(program: &Program) -> Types {
    let mut typed = NodeTable::new();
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
    typed: &mut Types,
    notes: &mut Notes,
    effects: bool,
    arena: bool,
) -> Resolution {
    if sink.has_errors() {
        return Resolution::default();
    }
    let resolution = Resolution::resolve(program);
    refuse_reserved_names(program, &resolution, sink);
    names::check(program, &resolution, sink);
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
    check_ptr_types(program, &enums, &types, &payloads, sink);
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
                resolution: &resolution,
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
                loop_scopes: Vec::new(),
                generics: Vec::new(),
                caps: HashMap::new(),
                effect_scope: Vec::new(),
                in_check: false,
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
                };
            let got = k.expr(&c.value, Some(&want));
            got.filter(|got| {
                !k.takes_declared(
                    got,
                    &want,
                    c.value.id,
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
            resolution: &resolution,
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
            loop_scopes: Vec::new(),
            generics: Vec::new(),
            caps: HashMap::new(),
            effect_scope: Vec::new(),
            in_check: false,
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
            resolution: &resolution,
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
            loop_scopes: Vec::new(),
            generics: Vec::new(),
            caps: HashMap::new(),
            effect_scope: Vec::new(),
            in_check: false,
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
        visibility::check(program, &resolution, typed, &enums, &types, sink);
    }
    if !effects {
        return resolution;
    }
    if arena {
        static_arena::check(program, typed, &resolution, sink);
    }
    if !sink.has_errors() {
        lost::check(program, typed, &resolution, sink);
    }
    let cost = cost::Cost::with_refs(program, typed, &resolution);
    let mir = mir::ProgramMir::build(
        program,
        &resolution,
        typed,
        notes,
        &declared,
        &enums,
        &types,
        sink.has_errors(),
    );
    if !sink.has_errors() {
        moves::check_armed_exits(&mir, sink);
        moves::check_given(
            &mir,
            &resolution,
            &enums,
            &types,
            &payloads,
            sink,
        );
    }
    let writes = write_analysis::WriteAnalysis::analyze(
        program,
        &cost,
        &resolution,
        mir,
        &declared,
        &enums,
        &types,
        &payloads,
        &notes.subst,
    );
    for (key, spans) in &notes.atomic_calls {
        for (at, callee) in
            writes.cell_state_call_writes(key, spans)
        {
            sink.push(
                Diagnostic::error(
                    codes::E6007,
                    format!(
                        "not allowed in a transaction: `{callee}` may \
                         change `state` inside a matched block"
                    ),
                    at,
                )
                .with_note(
                    "a local rollback inside the handler is invisible \
                     to the atomic snapshot",
                )
                .with_help(
                    "use `push~`/`put~`, a paired write and \
                     `~{ ... }`, or call it after the `match`",
                ),
            );
        }
    }
    let reach = graph(program, &panics, &cost, &notes.subst);
    check_public_contracts(program, &reach, &writes, sink);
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
    check_transactions(program, &reach, &cost, sink);
    check_conditions(
        program,
        &cost,
        &panics,
        &reach,
        &writes,
        &resolution,
        &declared,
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
            let fault_limit = notes
                .fault_limit
                .unwrap_or(specializations::MAX_FAULT_TYPES);
            specializations::check(
                program,
                &notes.instances,
                typed,
                &notes.injections,
                &tables,
                fault_limit,
                sink,
            );
        }
        if let Some(at) = notes.sites.overflow() {
            sink.push(
                Diagnostic::error(
                    codes::E9014,
                    "the program has too many sites for a cause",
                    at,
                )
                .with_note(
                    "a cause stores a site index in 24 bits: at most \
                     16777215 places",
                ),
            );
        }
    }

    crate::methods::check_field_defaults(program, &cost, &reach, sink);
    resolution
}
