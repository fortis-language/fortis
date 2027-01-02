use fortis_diagnostics::{Sink, SourceFile};
use fortis_lexer::Lexer;

fn errors(src: &str) -> Vec<String> {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn a_price_set_by_a_declaration_names_it() {
    let src = "entity Box { v as int; }
        struct Point { x as int; }
        main() {
            b as Box = Box { v = 1 };
            p as Point = Point { x = 2 };
            fortis_print(\"{b::v} {p::x}\");
        }";
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    let spent = fortis_check::spending(&program);
    let boxed: Vec<_> =
        spent.iter().filter(|s| s.ty.name() == "Box").collect();
    assert_eq!(boxed.len(), 2, "{spent:?}");
    for s in &boxed {
        let (kind, at) =
            s.declared.expect("цену назначило объявление");
        assert_eq!(kind, fortis_tree::TypeKind::Entity);
        assert_eq!(&src[at.start as usize..at.end as usize], "Box");
    }
    assert!(spent.iter().all(|s| s.ty.name() != "Point"), "{spent:?}");
}

#[test]
fn no_alloc_allows_shared_string_read() {
    let got = errors(
        "f(s as string) as string (no_alloc) {
        return s; } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn no_alloc_allows_live_list_iteration() {
    let got = errors(
        "f(xs as List<int>) (no_alloc) {
        for x in xs { x~; } } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn no_alloc_allows_optional_shared_values() {
    for ty in ["~string", "~List<int>", "~E"] {
        let got = errors(&format!(
            "entity E {{ n as int; }}
            f(x as {ty}) as {ty} (no_alloc) {{ return x; }}
            main() {{}}"
        ));
        assert!(got.is_empty(), "{got:?}");
    }
}

#[test]
fn no_alloc_rejects_heap_copies() {
    for src in [
        "f(m as Map<string, int>) (no_alloc) {
            m.copy()~; } main() {}",
        "f(xs as List<int>) (no_alloc) {
            xs.copy()~; } main() {}",
        "f(s as string) (no_alloc) {
            s.copy()~; } main() {}",
        "struct P { x as int; }
            f(xs as List<P>) (no_alloc) {
                for x in xs.copy() {} } main() {}",
        "struct P { xs as List<int> = [1]; make() as State { State { }
         } }
            f() (no_alloc) { P()~; } main() {}",
        "f(x as string, n as int) as int (no_alloc) {
            return match x { \"{n}\" => 1, _ => 0 }; } main() {}",
    ] {
        let got = errors(src);
        assert!(got.iter().any(|e| e.contains("no_alloc")), "{got:?}");
    }
}

#[test]
fn flat_record_copy_is_allowed_in_no_alloc_and_pure() {
    let src = "struct P { x as int; y as int; }
        both(a as P) as P (pure) { return a.copy(); }
        twice(a as P) as P (no_alloc) { return a.copy(); }
        main() { p as P = P { x = 1, y = 2 }; fortis_print(\"{both(p)::x}\"); }";
    let got = errors(src);
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn reason_interpolation_in_a_value_allocates() {
    let src = "absent() as ~string { return ~; }
        f(x as ~string) as string (no_alloc) {
            return x.or_else {
                \"x {~}\"
            };
        }
        main() { fortis_print(\"{f(absent())}\"); }";
    let got = errors(src);
    assert!(got.iter().any(|e| e.contains("no_alloc")), "{got:?}");
}

#[test]
fn e5032_sees_an_immediately_called_default_closure() {
    let got = errors(
        "struct S {
            ok as bool = ((x as int) as bool {
                xs as List<int> = [x];
                return xs.len() > 0;
            })(1);
        }
        main() { s as S = S {}; fortis_print(\"{s::ok}\"); }",
    );
    assert!(
        got.iter().any(|e| e.contains("default of field `ok`")),
        "{got:?}"
    );
}

#[test]
fn writes_and_pointer_derefs_report_indirections() {
    let src = "entity E { v as mut int; }
main() {
    n as int = 1;
    p as *int = &n;
    fortis_print(\"{*p}\");
    xs as mut List<string> = [\"a\"];
    xs[0] = \"b\";
    e as mut E = E { v = 1 };
    e::v = 2;
    m as mut Map<int, int> = Map();
    m[1] = 2;
    fortis_print(\"{xs[0]} {e::v} {m[1]}\");
}";
    let line = |needle: &str| {
        src.lines()
            .position(|l| l.contains(needle))
            .expect("line") as u32
            + 1
    };
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let spent = fortis_check::spending(&program);
    let at = |s: &fortis_check::Spend, needle: &str| {
        file.line_col(s.span.start).0 == line(needle)
    };
    let ptr_line = line("*p");
    let pointers: Vec<_> = spent
        .iter()
        .filter(|s| s.what == "pointer")
        .collect();
    assert_eq!(pointers.len(), 2, "{pointers:?}");
    assert!(pointers.iter().any(|s| file.line_col(s.span.start).0 == ptr_line));
    let write = line("xs[0] =");
    let written: Vec<_> = spent
        .iter()
        .filter(|s| at(s, "xs[0] =") && s.kind == fortis_check::SpendKind::Indirection)
        .collect();
    assert_eq!(written.len(), 2, "{written:?}");
    assert!(written.iter().any(|s| s.ty == fortis_check::Ty::from_name("string").unwrap()));
    assert!(written.iter().any(|s| s.ty == fortis_check::Ty::List(Box::new(fortis_check::Ty::from_name("string").unwrap()))), "{written:?}");
    assert_eq!(file.line_col(written[0].span.start).0, write);
    assert!(spent.iter().any(|s| at(s, "e::v =") && s.kind == fortis_check::SpendKind::Indirection && s.ty.name() == "E"), "{spent:?}");
    assert!(spent.iter().any(|s| at(s, "m[1] =") && s.what == "growth"));
    assert!(spent.iter().any(|s| at(s, "m[1] =") && s.kind == fortis_check::SpendKind::Indirection && s.ty.name().starts_with("Map")), "{spent:?}");
}

#[test]
fn nested_and_anonymous_functions_cost_the_same_and_once() {
    let nested = "main() {
        inner() as int {
            xs as List<int> = [1, 2, 3];
            return xs.find[v](v > 1).or(0);
        }
        fortis_print(\"{inner()}\");
    }";
    let anonymous = "main() {
        inner as () as int = () as int {
            xs as List<int> = [1, 2, 3];
            return xs.find[v](v > 1).or(0);
        };
        fortis_print(\"{inner()}\");
    }";
    let kinds = |src: &str| {
        let mut sink = Sink::new();
        let file = SourceFile::new(0, "cost", src);
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        fortis_check::check(&program, &mut sink);
        assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
        let mut out: Vec<_> = fortis_check::spending(&program)
            .into_iter()
            .map(|s| (s.what, s.kind))
            .collect();
        out.sort_by_key(|(what, kind)| (*what, format!("{kind:?}")));
        out
    };
    let nested = kinds(nested);
    let anonymous = kinds(anonymous);
    assert_eq!(nested, anonymous);
    assert_eq!(nested.iter().filter(|(w, _)| *w == "list").count(), 1);
    assert_eq!(
        nested.iter().filter(|(w, _)| *w == "indirection").count(),
        1
    );
}

#[test]
fn a_cell_with_make_does_not_cost_unused_field_defaults() {
    let src = "cell C {
    items as mut List<int> = [1];
    make() as State { State { items = [] } }
    state.len() as int { return state::items.len(); }
}
main() { c as Cell<C> = create C(); fortis_print(\"{c.ask().len()}\"); c.drain(); }";
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let spent = fortis_check::spending(&program);
    let lists = spent
        .iter()
        .filter(|s| s.what == "list" && s.kind == fortis_check::SpendKind::Allocation)
        .count();
    assert_eq!(lists, 1, "{spent:?}");
    let create_line = src.lines().position(|l| l.contains("create C")).unwrap() as u32 + 1;
    assert!(spent.iter().all(|s| !(s.what == "list" && file.line_col(s.span.start).0 == create_line)));
}

#[test]
fn an_entity_with_make_allocates_once() {
    let src = "entity Box<T> {
    value as T;
    make(v as T) as State { State { value = v } }
}
main() { b as Box<int> = Box(1); fortis_print(\"{b::value}\"); }";
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let spent = fortis_check::spending(&program);
    let refs: Vec<_> = spent
        .iter()
        .filter(|s| s.what == "reference" && s.kind == fortis_check::SpendKind::Allocation)
        .collect();
    assert_eq!(refs.len(), 1, "{spent:?}");
}

#[test]
fn no_alloc_allows_a_field_read_of_a_value() {
    let got = errors(
        "struct Q { x as int; }
        struct P { x as int; inner as Q; }
        f(p as P) as int (no_alloc, panic) {
            return p::x + p::inner::x; } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn method_name_collision_does_not_invent_builtin_growth() {
    let got = errors(
        "entity Quiet { state.push() {} }
        entity Loud { state.push() { xs as List<int> = [1]; } }
        f(q as Quiet) (no_alloc) { q.push(); } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn typed_places_use_resolved_shadowed_bindings() {
    let mut sink = Sink::new();
    let file = SourceFile::new(
        7,
        "cost",
        "main() {
        x as string = \"s\";
        if true { shadow x as int = 1; x~; }
        x~;
    }",
    );
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let spent = fortis_check::spending(&program);
    assert_eq!(spent.len(), 1, "{spent:?}");
    assert_eq!(spent[0].ty, fortis_check::Ty::Str);
    assert_eq!(spent[0].kind, fortis_check::SpendKind::Indirection);
    assert_eq!(spent[0].size, fortis_check::Size::Dynamic);
    assert_eq!(spent[0].span.file, 7);
}

#[test]
fn arena_reports_declared_capacity_and_typed_placements() {
    let mut sink = Sink::new();
    let file = SourceFile::new(
        0,
        "cost",
        "main() {
        arena(Resource::bytes(8), \"s\") { |a|
            buf as MutSpan<u16> = a.alloc_zeroed(4);
            a.copy_out(buf)~;
            0
        }~;
    }",
    );
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let spent = fortis_check::spending(&program);
    assert!(spent.iter().any(|s| s.ty == fortis_check::Ty::Arena
        && s.size == fortis_check::Size::Fixed(8)));
    assert!(spent
        .iter()
        .any(|s| s.ty == fortis_check::Ty::from_name("u16").unwrap()
            && s.size == fortis_check::Size::Fixed(8)));
    assert!(spent
        .iter()
        .any(|s| s.kind == fortis_check::SpendKind::Copy));
}

#[test]
fn printing_a_plain_string_allocates_nothing() {
    let src = "say() (io, no_alloc) { fortis_print(\"ok\"); }
main() { say(); }";
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    assert!(
        !sink.has_errors(),
        "ожидалась сборка: {:?}",
        sink.diagnostics()
    );
}

#[test]
fn reading_a_line_records_allocation() {
    let src = "main() {
    s as ~(~string) = fortis_read_line(Resource::bytes(16));
    out as string = s.then { |q| q.or(\"?\") }.or(\"?\");
    fortis_print(\"{out}\");
}";
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let spent = fortis_check::spending(&program);
    assert!(spent.iter().any(|s| {
        s.kind == fortis_check::SpendKind::Allocation
            && s.ty == fortis_check::Ty::Str
            && s.size == fortis_check::Size::Dynamic
    }));
}
