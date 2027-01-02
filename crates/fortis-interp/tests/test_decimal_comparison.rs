use fortis_diagnostics::{Sink, SourceFile};
use fortis_interp::{
    Decimal, Escape, Opt, Value, checked_same, run,
};
use fortis_lexer::Lexer;

fn run_source(source: &str) -> Result<Vec<String>, Escape> {
    let file = SourceFile::new(0, "decimal-comparison", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let mut lines = Vec::new();
    run(&program, &mut lines)?;
    Ok(lines)
}

#[test]
fn comparisons_answer_across_distant_scales() {
    for (operation, expected) in [("==", "false"), ("!=", "true"), ("<", "false"), (">", "true")] {
        let source = format!(
            "main() {{
                a as decimal =
                    170141183460469231731687303715884105727;
                b as decimal = 1.5d;
                fortis_print(\"{{a {operation} b}}\");
            }}"
        );
        assert_eq!(
            run_source(&source).unwrap(),
            [expected],
            "{operation}"
        );
    }
}

#[test]
fn equality_across_scales_still_compares_values() {
    assert_eq!(
        run_source("main() { fortis_print(\"{1.00d == 1}\"); }").unwrap(),
        ["true"]
    );
}

#[test]
fn nested_optional_equality_answers() {
    assert_eq!(
        run_source(
            "main() {
                a as ~decimal =
                    170141183460469231731687303715884105727d;
                b as ~decimal = 1.5d;
                fortis_print(\"{a == b}\");
            }"
        )
        .unwrap(),
        ["false"]
    );
}

#[test]
fn map_search_treats_scale_overflow_as_not_equal() {
    assert_eq!(
        run_source(
            "main() {
                values as mut Map<decimal, int> = Map();
                values.put(
                    170141183460469231731687303715884105727,
                    1);
                fortis_print(\"{values.get(1.5d).or(0)}\");
                fortis_print(\"{1.0d == 1.00d}\");
            }"
        )
        .unwrap(),
        ["0", "true"]
    );
}

#[test]
fn every_language_key_search_never_traps_on_scale_overflow() {
    for (operation, expected) in [
        ("if values.has(1.5d) { fortis_print(\"{1}\"); }", Vec::<&str>::new()),
        ("fortis_print(\"{values.get(1.5d).or(0)}\");", vec!["0"]),
        ("values.put(1.5d, 2); fortis_print(\"{values.len()}\");", vec!["2"]),
        (
            "values[1.5d] = 2;
                if values.has(1.5d) { fortis_print(\"yes\"); }",
            vec!["yes"],
        ),
    ] {
        let source = format!(
            "main() {{
                values as mut Map<decimal, int> = Map();
                values.put(
                    170141183460469231731687303715884105727,
                    1);
                {operation}
            }}"
        );
        assert_eq!(
            run_source(&source).unwrap(),
            expected,
            "{operation}"
        );
    }
}

#[test]
fn literal_patterns_answer() {
    assert_eq!(
        run_source(
            "main() {
                amount as decimal =
                    170141183460469231731687303715884105727;
                shown as int = match amount { 1.5d => 1, _ => 0 };
                fortis_print(\"{shown}\");
            }"
        )
        .unwrap(),
        ["0"]
    );
}

#[test]
fn maps_are_equal_by_contents_not_by_order() {
    assert_eq!(
        run_source(
            "main() {
                a as mut Map<int, int> = Map();
                a.put(1, 10);
                a.put(2, 20);
                b as mut Map<int, int> = Map();
                b.put(2, 20);
                b.put(1, 10);
                fortis_print(\"{a == b}\");
                outer as mut Map<Map<int, int>, int> = Map();
                outer.put(a, 7);
                fortis_print(\"{outer.get(b).or(-1)}\");
            }"
        )
        .unwrap(),
        ["true", "7"]
    );
}

#[test]
fn recursive_aggregate_equality_answers() {
    let big = Value::Dec(Decimal::from_int(i128::MAX));
    let small = Value::Dec(Decimal::parse("1.5").unwrap());
    let decimal_wrapped = |value: Value| {
        Value::Opt(Opt::Some(Box::new(Value::Struct {
            type_name: "Price".to_string(),
            fields: vec![("amount".to_string(), value)],
        })))
    };
    assert_eq!(
        checked_same(&decimal_wrapped(big), &decimal_wrapped(small)),
        Ok(false)
    );
}
