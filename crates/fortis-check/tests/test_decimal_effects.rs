use fortis_diagnostics::{Sink, SourceFile};
use fortis_lexer::Lexer;

#[test]
fn decimal_comparison_never_requires_panic() {
    for op in ["==", "!=", "<", "<=", ">", ">="] {
        let src = format!(
            "f(a as decimal, b as decimal) as bool
            (io) {{ return a {op} b; }} main() {{}}"
        );
        let mut sink = Sink::new();
        let file = SourceFile::new(0, "decimal", src);
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        fortis_check::check(&program, &mut sink);
        assert!(
            sink.diagnostics().is_empty(),
            "{op}: {:?}",
            sink.diagnostics()
        );
    }
}
fn messages(src: &str) -> Vec<String> {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "decimal", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn aggregate_and_generic_decimal_comparisons_do_not_require_panic() {
    for (decl, ty) in [
        ("", "List<decimal>"),
        ("", "~decimal"),
        ("", "Map<int, decimal>"),
        ("struct Box<T> { value as T; }", "Box<Box<decimal>>"),
        ("entity E { amount as decimal; }", "E"),
        ("enum E { v(amount as decimal) }", "E"),
    ] {
        let src = format!(
            "{decl}
            f(a as {ty}, b as {ty}) as bool (alloc) {{
                return a == b;
            }} main() {{}}"
        );
        let got = messages(&src);
        assert!(
            got.iter().all(|e| !e.contains("panic")),
            "{ty}: {got:?}"
        );
    }
}

#[test]
fn decimal_map_key_searches_do_not_require_panic() {
    for body in [
        "if values.has(1.5d) {}",
        "values.get(1.5d)~;",
        "values.put(1.5d, 0);",
        "values[1.5d] = 0;",
    ] {
        let got = messages(&format!(
            "f(values as mut Map<decimal,int>) (io) {{
                {body} }} main() {{}}"
        ));
        assert!(
            got.iter().all(|e| !e.contains("panic")),
            "{body}: {got:?}"
        );
    }
    let got = messages(
        "f(x as decimal) as int (io) {
        return match x { 1.5d => 1, _ => 0 };
    } main() {}",
    );
    assert!(got.iter().all(|e| !e.contains("panic")), "{got:?}");
}

#[test]
fn map_comparison_never_requires_panic() {
    for ty in [
        "Map<decimal, int>",
        "Map<int, decimal>",
        "Map<Map<decimal, int>, int>",
    ] {
        let got = messages(&format!(
            "f(a as {ty}, b as {ty}) as bool (alloc) {{
                return a == b;
            }} main() {{}}"
        ));
        assert!(
            got.iter().all(|e| !e.contains("panic")),
            "{ty}: {got:?}"
        );
    }
}

#[test]
fn expanding_generic_comparison_terminates_without_panic() {
    let got = messages(
        "struct Grow<T> { next as Grow<List<T>>; }
        f(a as Grow<int>, b as Grow<int>) as bool (alloc) {
            return a == b;
        } main() {}",
    );
    assert!(got.iter().all(|e| !e.contains("panic")), "{got:?}");
}

#[test]
fn explicit_panic_and_inferred_panic_are_accepted() {
    for effects in ["(panic)", ""] {
        let got = messages(&format!(
            "f(a as decimal, b as decimal) as bool {effects} {{
                return a == b; }} main() {{}}"
        ));
        assert!(got.is_empty(), "{got:?}");
    }
}
