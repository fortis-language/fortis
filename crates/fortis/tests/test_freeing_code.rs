#[path = "support/native.rs"]
mod native;

use fortis_diagnostics::Sink;

/// Program parsed from string together with its LLVM module text.
fn written(
    src: &str,
) -> (String, fortis_tree::Program, fortis_check::CheckArtifact) {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "lang-freeing-write-{}-{turn:03}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("probe.ft");
    std::fs::write(&path, src).unwrap();
    let shown = path.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        fortis::prepare(&program, &mut sink).expect("собрано");
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let text = native::module_with_bodies(
        "proba",
        &program,
        &prepared.checked,
        &files,
    )
    .expect("модуль складывается");
    std::fs::remove_dir_all(&dir).unwrap();
    (text, program, prepared.checked)
}



fn runs(src: &str, expected: &[u8]) {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "lang-freeing-run-{}-{id}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("probe.ft");
    std::fs::write(&path, src).unwrap();
    for level in ["0", "3"] {
        let ran = native::cli("native", &path, b"", level);
        assert!(ran.status.success(), "{ran:?}");
        assert_eq!(ran.stdout, expected, "{ran:?}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

const BRANCHES: &str = "build() as List<int> { return [1, 2, 3]; }
    hold(twice as bool) as int {
        first as List<int> = build();
        if twice {
            second as List<int> = build();
            second~;
            return 2;
        }
        first~;
        return 1;
    }
    main() { std::io::print(\"{hold(false)}\"); std::io::print(\"{hold(true)}\"); }";

#[test]
fn every_named_point_releases_its_value() {
    let (_, program, checked) = written(BRANCHES);
    let resolution = &checked.resolution;
    let held = fortis_check::held_places(&program, &checked.types);
    let function = program
        .functions
        .iter()
        .find(|f| f.name == "hold")
        .expect("function hold");
    let graph = fortis_graph::lower(function, checked.lower_meta())
        .expect("граф переводится");
    let reach = fortis_graph::reachable(&graph);
    let params = fortis::owning_params(&program, function, resolution);
    let looking =
        fortis::looking_names(&graph, &held, &params, resolution);
    let owning = fortis::owning_names(&graph, &held, &params, &looking);
    let given = fortis::given_reads(&graph, &held, &looking);
    let named =
        fortis_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    assert_eq!(named.len(), 3, "{named:?}");
    runs(BRANCHES, b"1\n2\n");
}

#[test]
fn the_same_program_gives_the_same_text() {
    // Repeated loads use the same diagnostic path as well as the same source.
    let mut sink = Sink::new();
    let plain = BRANCHES.replace("std::io::print(", "fortis_print(");
    let file = fortis_diagnostics::SourceFile::new(0, "free.ft", &plain);
    let tokens = fortis_lexer::Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    let prepared = fortis::prepare(&program, &mut sink).unwrap();
    let emit = || fortis::llvm_bridge::module(
        &program, &prepared.checked, &prepared.constants, std::slice::from_ref(&file),
    ).unwrap();
    assert_eq!(emit(), emit());
    fortis_llvm::verify_ir(&emit()).unwrap();
}

#[test]
fn a_list_is_freed_after_its_element_is_taken() {
    let (_, program, checked) = written(
        "main() {
             xs as List<List<int>> = [[1], [2]];
             inner as List<int> = xs[0];
             std::io::print(\"{inner.len()}\");
         }",
    );
    let resolution = &checked.resolution;
    let held = fortis_check::held_places(&program, &checked.types);
    let f = &program.functions[0];
    let graph = fortis_graph::lower(f, checked.lower_meta()).expect("переводится");
    let reach = fortis_graph::reachable(&graph);
    let params = fortis::owning_params(&program, f, resolution);
    let looking =
        fortis::looking_names(&graph, &held, &params, resolution);
    let owning = fortis::owning_names(&graph, &held, &params, &looking);
    let given = fortis::given_reads(&graph, &held, &looking);
    let freed: Vec<_> =
        fortis_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    )
            .into_iter()
            .map(|f| f.binding)
            .collect();
    assert_eq!(freed.len(), 2, "и `xs`, и `inner`: {freed:?}");
}

#[test]
fn a_string_is_freed_by_its_one_owner() {
    let (_, program, checked) = written(
        "main() {
             a as string = \"{1}\";
             b as string = a;
             std::io::print(\"{b}\");
         }",
    );
    let resolution = &checked.resolution;
    let held = fortis_check::held_places(&program, &checked.types);
    let f = &program.functions[0];
    let graph = fortis_graph::lower(f, checked.lower_meta()).expect("переводится");
    let reach = fortis_graph::reachable(&graph);
    let params = fortis::owning_params(&program, f, resolution);
    let looking =
        fortis::looking_names(&graph, &held, &params, resolution);
    let owning = fortis::owning_names(&graph, &held, &params, &looking);
    let given = fortis::given_reads(&graph, &held, &looking);
    let freed =
        fortis_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    assert_eq!(freed.len(), 1, "только `b`: {freed:?}");
}

#[test]
fn a_part_write_keeps_the_name_whole() {
    let (_, program, checked) = written(
        "struct Box { items as mut List<int>; }
         main() {
             b as mut Box = Box { items = [1] };
             b::items = [7, 8];
             std::io::print(\"{b::items}\");
         }",
    );
    let resolution = &checked.resolution;
    let held = fortis_check::held_places(&program, &checked.types);
    let f = &program.functions[0];
    let graph = fortis_graph::lower(f, checked.lower_meta()).expect("переводится");
    let reach = fortis_graph::reachable(&graph);
    let params = fortis::owning_params(&program, f, resolution);
    let looking =
        fortis::looking_names(&graph, &held, &params, resolution);
    let owning = fortis::owning_names(&graph, &held, &params, &looking);
    let given = fortis::given_reads(&graph, &held, &looking);
    let freed =
        fortis_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    assert_eq!(freed.len(), 1, "только в конце: {freed:?}");
}

#[test]
fn a_walked_value_without_a_name_is_freed_after_the_walk() {
    let (_, program, checked) = written(
        "build() as List<List<int>> { return [[1], [2]]; }
         main() {
             for inner in build() {
                 std::io::print(\"{inner}\");
             }
         }",
    );
    let resolution = &checked.resolution;
    let held = fortis_check::held_places(&program, &checked.types);
    let f = program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main");
    let graph = fortis_graph::lower(f, checked.lower_meta()).expect("переводится");
    let reach = fortis_graph::reachable(&graph);
    let params = fortis::owning_params(&program, f, resolution);
    let looking =
        fortis::looking_names(&graph, &held, &params, resolution);
    let owning = fortis::owning_names(&graph, &held, &params, &looking);
    let given = fortis::given_reads(&graph, &held, &looking);
    let freed =
        fortis_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    assert_eq!(freed.len(), 2, "элемент и список: {freed:?}");
}

#[test]
fn builtin_reading_functions_match_registry() {
    let builtins = fortis_check::builtins();
    assert!(!builtins.contains_key("print"));
    assert!(!builtins.contains_key("bytes"));
    assert!(builtins.contains_key("fortis_print"));
    assert!(builtins.contains_key("fortis_read_line"));
    assert!(builtins.contains_key("fortis_parse_f64"));
    assert!(builtins.contains_key("fortis_pool_next_id"));
    assert!(builtins.contains_key("fortis_stale_handle"));
    assert_eq!(builtins.len(), 19);
    assert!(fortis_check::builtin_reads("fortis_utf8_byte_at", 1));
    assert!(!fortis_check::builtin_reads("fortis_utf8_from_bytes", 0));
    assert!(fortis_check::builtin_reads("Resource::bytes", 0));
    assert!(fortis_check::builtin_reads("Map::with_seed", 0));
}

#[test]
fn a_compound_write_to_the_receiver_does_not_free_it() {
    runs(
        "entity Counter {
             n as mut int;
             mut state.bump() {
                 state::n += 1;
             }
         }
         main() {
             c as mut Counter = Counter { n = 0 };
             c.bump();
             std::io::print(\"{c::n}\");
         }",
        b"1\n",
    );
}

#[test]
fn a_chain_of_gives_frees_once() {
    runs(
        "build() as List<int> {
             return [1];
         }
         main() {
             a as List<int> = build();
             b as List<int> = a;
             c as List<int> = b;
             std::io::print(\"{1}\");
         }",
        b"1\n",
    );
}

#[test]
fn a_given_argument_is_not_freed_by_the_caller() {
    runs(
        "build() as List<int> {
             return [1];
         }
         keep(xs as List<int>) as List<int> {
             return xs;
         }
         main() {
             a as List<int> = build();
             b as List<int> = keep(a);
             std::io::print(\"{1}\");
             b~;
         }",
        b"1\n",
    );
}

#[test]
fn an_unread_parameter_is_freed_by_its_function() {
    runs(
        "build() as List<int> {
             return [1];
         }
         ignore(_xs as List<int>) {
         }
         main() {
             a as List<int> = build();
             ignore(a);
             std::io::print(\"{1}\");
         }",
        b"1\n",
    );
}

#[test]
fn an_overwritten_handle_is_freed() {
    runs(
        "build() as List<int> {
             return [1];
         }
         main() {
             a as mut List<int> = build();
             a = build();
             std::io::print(\"{1}\");
         }",
        b"1\n",
    );
}
