//! Public checker entry points: basic parse-and-check behavior.

use fortis_diagnostics::{codes, Sink, SourceFile};
use fortis_lexer::Lexer;


fn errors(src: &str) -> Vec<String> {
    let file = SourceFile::new(0, "проба", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

fn ok(src: &str) {
    let e = errors(src);
    assert!(
        e.is_empty(),
        "ожидалось без ошибок, а получено {e:?}"
    );
}

fn fails_with(src: &str, needle: &str) {
    let e = errors(src);
    assert!(
        e.iter().any(|m| m.contains(needle)),
        "ожидалось «{needle}», а получено {e:?}"
    );
}

fn diagnostics(
    src: &str,
) -> Vec<fortis_diagnostics::Diagnostic> {
    let file = SourceFile::new(0, "проба", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    sink.diagnostics().to_vec()
}

#[test]
fn left_literal_hint_allows_reordering_addition() {
    let notes = diagnostics(
        "main() { a as u8 = 1; fortis_print(\"{200 + a}\"); }",
    );
    assert!(notes.iter().any(|d| d.code == codes::E4018
        && d.notes.iter().any(|n| n.contains("put it on the \
                                              right"))),
        "{notes:?}");
}

#[test]
fn left_literal_hint_preserves_subtraction_order() {
    let notes = diagnostics(
        "main() { a as u8 = 1; fortis_print(\"{200 - a}\"); }",
    );
    assert!(notes.iter().any(|d| d.code == codes::E4018
        && d.notes.iter().any(|n| n.contains("name it")
            && !n.contains("put it on the right"))),
        "{notes:?}");
}

#[test]
fn a_later_argument_cannot_replace_the_borrowed_receiver() {
    for (loan, receiver) in [
        ("", "xs"),
        ("r as MutRef<List<int>> = xs.mut_ref();", "r"),
        ("p as *mut List<int> = &mut xs;", "(*p)"),
    ] {
        let text = format!(r#"main() {{
            xs as mut List<int> = [1];
            {loan}
            empty as List<int> = [];
            missing as ~int = empty.first();
            {receiver}.push(missing.or_else {{ {receiver} = [2]; 3
            }});
            fortis_print("{{xs}}");
        }}"#);
        let errors = diagnostics(&text);
        assert!(errors.iter().any(|d| d.code == codes::E5020),
            "{errors:?}");
    }
}

#[test]
fn equivalent_integer_indices_alias_during_traversal() {
    for index in ["0_0", "00"] {
        let notes = diagnostics(&format!(
            "main() {{
                rows as mut List<List<int>> = [[1, 2], [3]];
                for n in rows[{index}] {{ rows[0] = [99]; }}
            }}"
        ));
        assert!(notes.iter().any(|d| d.code == codes::E5020), "{notes:?}");
    }
}

#[test]
fn hello_passes() {
    ok("main() { fortis_print(\"Привет\"); }");
}

#[test]
fn a_nested_function_is_visible_from_its_declaration() {
    ok("main() {
            inner(x as int) as int { x + 1 }
            fortis_print(\"{inner(1)}\");
            if true { fortis_print(\"{inner(2)}\"); }
            while false { fortis_print(\"{inner(3)}\"); }
        }");
}

#[test]
fn a_nested_function_is_invisible_before_and_after() {
    fails_with(
        "main() { fortis_print(\"{inner()}\"); inner() as int { 1 } }",
        "function `inner` is not declared",
    );
    fails_with(
        "main() {
            if true { inner() as int { 1 } fortis_print(\"{inner()}\"); }
            fortis_print(\"{inner()}\");
         }",
        "function `inner` is not declared",
    );
}

#[test]
fn a_nested_function_cannot_read_an_outer_local() {
    fails_with(
        "main() {
            a as int = 1;
            inner() as int { return a; }
            fortis_print(\"{inner()}\");
         }",
        "a nested function cannot use `a` from the enclosing \
         function",
    );
}

#[test]
fn a_nested_function_repeats_only_by_mistake() {
    fails_with(
        "main() { inner() { } inner() { } }",
        "is already taken in this scope",
    );
    fails_with(
        "main() { a as int = 1; if true { a() { } } }",
        "shadows an outer one",
    );
}

#[test]
fn a_nested_function_in_a_generic_uses_its_type() {
    ok("wrap<T>(x as T) as T {
            id(v as T) as T { v }
            return id(x);
        }
        main() { fortis_print(\"{wrap(1)} {wrap(true)}\"); }");
}

#[test]
fn an_anonymous_function_is_a_value_without_capture() {
    ok("main() {
            f as (int) as int (no_capture) =
                (x as int) as int { x + 1 };
            g as (int) as int = f;
            fortis_print(\"{g(1)}\");
        }");
    fails_with(
        "main() {
            f as () as int = () as int { return f(); };
        }",
        "function `f` is not declared",
    );
}

#[test]
fn an_anonymous_body_is_isolated_like_a_nested_one() {
    fails_with(
        "main() {
            a as int = 1;
            f as () as int = () as int { return a; };
            fortis_print(\"{f()}\");
         }",
        "an anonymous function cannot use `a` from the enclosing \
         function",
    );
    fails_with(
        "cell C {
            n as mut int = 0;
            make() as State { State { } }
            state.show() as int {
                f as () as int = () as int { return state::n; };
                return f();
            }
         }
         main() { }",
        "an anonymous function cannot use `state` from the \
         enclosing function",
    );
    fails_with(
        "scenario s {
            a as int = 1;
            f as () as () = () { invariant 1 > 0; };
            f();
            assert a == 1;
         }",
        "`invariant` cannot appear in an anonymous function",
    );
}

#[test]
fn an_anonymous_contract_is_checked_by_its_body() {
    ok("main() {
            f as (int) as int (pure) =
                (x as int) as int (pure) { x + 1 };
            fortis_print(\"{f(1)}\");
        }");
    fails_with(
        "main() {
            f as (int) as int (pure) =
                (x as int) as int (pure) {
                    fortis_print(\"{x}\");
                    x
                };
            fortis_print(\"{f(1)}\");
         }",
        "contract `pure`: body touches the outside world",
    );
    fails_with(
        "main() {
            f as (MutRef<List<int>>) as () (pure) =
                (r as MutRef<List<int>>) (pure) {
                    r[0] = 1;
                };
            xs as mut List<int> = [0];
            v as MutRef<List<int>> = xs.mut_ref();
            f(v);
         }",
        "contract `pure`: body touches the outside world",
    );
}

#[test]
fn an_anonymous_value_does_not_pass_for_pure() {
    fails_with(
        "pure_use(f as (int) as int (pure)) as int { f(1) }
         main() {
             noisy as (int) as int = (x as int) as int {
                 fortis_print(\"{x}\");
                 return x;
             };
             fortis_print(\"{pure_use(noisy)}\");
         }",
        "argument of type `(i64) as i64`, parameter \
         `(i64) as i64 (pure)`",
    );
}

#[test]
fn a_nested_contract_is_checked_by_its_body() {
    ok("outer() as int (pure) {
            good(x as int) as int (pure) { x + 1 }
            return good(1);
        }
        main() { fortis_print(\"{outer()}\"); }");
    fails_with(
        "outer() as int (pure) {
            bad() as int (pure) { fortis_print(\"x\"); return 1; }
            return bad();
         }
         main() { }",
        "contract `pure`: body touches the outside world",
    );
    fails_with(
        "outer(r as MutRef<List<int>>) as int (pure) {
            bad(x as MutRef<List<int>>) as int (pure) {
                x[0] = 1;
                return 0;
            }
            return bad(r);
         }
         main() { }",
        "contract `pure`: body touches the outside world",
    );
}

#[test]
fn missing_main_rejected() {
    fails_with(
        "other() { }",
        "the program has no `main` function",
    );
}

#[test]
fn duplicate_main_rejected() {
    fails_with("main() { } main() { }", "is already declared");
}

#[test]
fn unknown_callee_rejected() {
    fails_with(
        "main() { zzz(\"a\"); }",
        "function `zzz` is not declared",
    );
}

#[test]
fn argument_count_checked() {
    fails_with(
        "main() { fortis_print(); }",
        "wrong number of arguments for `fortis_print`: expected 1, passed 0",
    );
}
