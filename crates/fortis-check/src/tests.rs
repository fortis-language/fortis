//! Semantic checker unit tests.

use fortis_diagnostics::{Sink, SourceFile};
use fortis_lexer::Lexer;

pub(crate) fn errors(src: &str) -> Vec<String> {
    let file = SourceFile::new(0, "проба", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    crate::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

pub(crate) fn ok(src: &str) {
    let e = errors(src);
    assert!(
        e.is_empty(),
        "ожидалось без ошибок, а получено {e:?}"
    );
}

pub(crate) fn fails_with(src: &str, needle: &str) {
    let e = errors(src);
    assert!(
        e.iter().any(|m| m.contains(needle)),
        "ожидалось «{needle}», а получено {e:?}"
    );
}

pub(crate) fn diagnostics(
    src: &str,
) -> Vec<fortis_diagnostics::Diagnostic> {
    let file = SourceFile::new(0, "проба", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    crate::check(&program, &mut sink);
    sink.diagnostics().to_vec()
}

#[test]
fn site_table_overflow_is_e9014() {
    let src = "main() { xs as List<int> = []; fortis_print(\"{xs[0]}\"); \
               ys as List<int> = []; fortis_print(\"{ys[0]}\"); }";
    let file = SourceFile::new(0, "проба", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    let mut notes = crate::Notes::default();
    notes.sites.set_limit(1);
    let mut typed = fortis_tree::NodeTable::new();
    crate::check_typed(
        &program,
        &mut sink,
        &mut typed,
        &mut notes,
        true,
        false,
    );
    assert!(
        sink.diagnostics()
            .iter()
            .any(|d| d.code == fortis_diagnostics::codes::E9014),
        "{:?}",
        sink.diagnostics()
    );
}

mod undo_tests {
    use super::{fails_with, ok};

    #[test]
    fn a_place_handed_on_as_mut_ref_after_an_undoable_change_is_refused() {
        fails_with(
            "more(log as MutRef<List<int>>) { log.push(2); }
             f(log as MutRef<List<int>>, k as int) as ~int {
                 log.push~(1);
                 more(log);
                 return k.when { |v| v > 0 };
             }
             main() { }",
            "changes without `~` after an undoable change",
        );
    }

    #[test]
    fn a_rollback_is_armed_at_the_top_of_a_body_with_an_absence() {
        ok("f(xs as List<int>) as ~int {
                ~{ fortis_print(\"назад\"); }
                v as int = xs.first().or_return();
                return v; }
            main() { xs as List<int> = [1]; fortis_print(\"{f(xs).or(0)}\");
            }");
        fails_with(
            "f(n as int) as ~int { if n > 0 { ~{ fortis_print(\"x\"); } }
                return n; }
             main() { fortis_print(\"{f(1).or(0)}\"); }",
            "a rollback is armed only at the top of the body",
        );
        fails_with(
            "f(n as int) as int { ~{ fortis_print(\"x\"); } return n; }
             main() { fortis_print(\"{f(1)}\"); }",
            "a rollback runs on an absence, but the function answers",
        );
        fails_with(
            "f(xs as List<int>) as ~int {
                ~{ v as int = xs.first().or_return(); }
                return 1; }
             main() { xs as List<int> = [1]; fortis_print(\"{f(xs).or(0)}\");
             }",
            "a rollback does not leave the function",
        );
    }

    #[test]
    fn a_rollback_does_not_leave_from_a_nested_statement() {
        for src in [
            "f(n as int) as ~int {
                 ~{ if n > 0 { return n; } }
                 return 0; }
             main() { }",
            "f(n as int) as ~int {
                 ~{ while n > 0 { return n; } }
                 return 0; }
             main() { }",
            "f(xs as List<int>) as ~int {
                 ~{ for x in xs { return x; } }
                 return 0; }
             main() { }",
            "f(n as int) as ~int {
                 ~{ m as int = match n { 1 => { return n; }, _ => 0 }; }
                 return 0; }
             main() { }",
        ] {
            fails_with(src, "a rollback does not leave the function");
        }
        fails_with(
            "f(xs as List<int>) as ~int {
                 ~{ if xs.len() > 0 {
                        v as int = xs.first().or_return();
                        fortis_print(\"{v}\");
                    } }
                 return 0; }
             main() { }",
            "a rollback does not leave the function",
        );
    }

    #[test]
    fn a_rollback_does_not_jump_to_an_outer_loop() {
        fails_with(
            "f(n as int) as ~int {
                 i as mut int = 0;
                 while i < n { ~{ break; } i = i + 1; }
                 return 0; }
             main() { }",
            "a rollback does not jump to an outer loop",
        );
        fails_with(
            "f(xs as List<int>) as ~int {
                 for x in xs { ~{ continue; } }
                 return 0; }
             main() { }",
            "a rollback does not jump to an outer loop",
        );
    }

    #[test]
    fn loops_and_closures_inside_a_rollback_stay_inside() {
        ok("f() as ~int {
                ~{
                    i as mut int = 0;
                    while i < 5 {
                        i = i + 1;
                        if i == 2 { continue; }
                        if i == 4 { break; }
                    }
                    xs as List<int> = [1, 2, 3];
                    for x in xs {
                        if x == 1 { continue; }
                        if x == 2 { break; }
                    }
                }
                return 1; }
            main() { fortis_print(\"{f().or(0)}\"); }");
        ok("f() as ~int {
                ~{
                    g as () as int = () as int { return 1; };
                    fortis_print(\"{g()}\");
                }
                return 2; }
            main() { fortis_print(\"{f().or(0)}\"); }");
        ok("f() as ~int {
                ~{
                    inner() as int { return 1; }
                    fortis_print(\"{inner()}\");
                }
                return 2; }
            main() { fortis_print(\"{f().or(0)}\"); }");
    }

    #[test]
    fn a_reversible_change_keeps_its_discipline() {
        const LOG: &str = "l as mut List<string> = [];
            v as MutRef<List<string>> = l.mut_ref();";
        ok(&format!(
            "f(log as MutRef<List<string>>) as ~int {{
                log.push~(\"a\"); log.push~(\"b\");
                xs as List<int> = []; return xs.first(); }}
             main() {{ {LOG} fortis_print(\"{{f(v).or(0)}}\"); }}"
        ));
        fails_with(
            &format!(
                "f(log as MutRef<List<string>>) as ~int {{
                    log.push~(\"a\"); log.push(\"b\");
                    xs as List<int> = []; return xs.first(); }}
                 main() {{ {LOG} fortis_print(\"{{f(v).or(0)}}\"); }}"
            ),
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f(m as MutRef<Map<int, int>>) as ~int { i as mut int = 0;
                while i < 2 { m.put~(i, i); i = i + 1; } return 1; }
             main() { mm as mut Map<int, int> = Map();
                v as MutRef<Map<int, int>> = mm.mut_ref();
                fortis_print(\"{f(v).or(0)}\"); }",
            "`put~` inside a loop",
        );
        fails_with(
            &format!(
                "f(log as MutRef<List<string>>) {{ log.push~(\"a\"); }}
                 main() {{ {LOG} f(v); }}"
            ),
            "`push~` is undone on an absence",
        );
        fails_with(
            &format!(
                "f(log as MutRef<List<string>>) as ~int {{
                    n as int = log.len~(); return n; }}
                 main() {{ {LOG} fortis_print(\"{{f(v).or(0)}}\"); }}"
            ),
            "`len~` is not a change the compiler can undo",
        );
    }

    #[test]
    fn what_a_rollback_reads_stays_until_the_exit() {
        fails_with(
            "keep(s as string) { fortis_print(\"{s}\"); }
             f(s as string) as ~int {
                ~{ fortis_print(\"{s}\"); }
                keep(s);
                xs as List<int> = [];
                return xs.first(); }
             main() { fortis_print(\"{f(\"a\").or(0)}\"); }",
            "`s` is gone before the rollback reads it",
        );
    }

    #[test]
    fn an_alias_of_an_undoable_place_changes_without_a_tilde() {
        fails_with(
            "f(log as MutRef<List<string>>) as ~int {
                log.push~(\"first\");
                view as MutRef<List<string>> = log.mut_ref();
                view.push(\"helper\");
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                fortis_print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f(log as MutRef<List<string>>) as ~int {
                view as MutRef<List<string>> = log.mut_ref();
                log.push~(\"first\");
                view.push(\"helper\");
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                fortis_print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f(log as MutRef<List<string>>) as ~int {
                log.push~(\"first\");
                view as MutRef<List<string>> = log.mut_ref();
                v2 as MutRef<List<string>> = view;
                v2.push(\"helper\");
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                fortis_print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f() as ~int {
                log as mut List<string> = [];
                log.push~(\"first\");
                p as *mut List<string> = &mut log;
                (*p).push(\"helper\");
                xs as List<int> = [];
                return xs.first(); }
             main() { fortis_print(\"{f().or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "note(log as MutRef<List<string>>) as int {
                return log.len(); }
             f(log as MutRef<List<string>>) as ~int {
                log.push~(\"first\");
                v as MutRef<List<string>> = log.mut_ref();
                note(v)~;
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                fortis_print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f(log as MutRef<List<string>>) as ~int {
                log.push~(\"first\");
                view as MutRef<List<string>> = log.mut_ref();
                view.pop();
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                fortis_print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
    }
}

mod view_tests {
    use super::{diagnostics, fails_with, ok};

    const MAP: &str = "m as mut Map<int, string> = Map(); m.put(1,
                       \"ab\");
        v as Ref<Map<int, string>> = m.ref();";

    #[test]
    fn a_query_through_a_view_gives_a_view() {
        ok(&format!(
            "main() {{ {MAP}
                name as Ref<string> = v.get(1).or_stop(\"нет\");
                own as string = v.get(1).then {{ |s| s.copy()
                }}.or(\"x\");
                fortis_print(\"{{name}} {{own}}\"); }}"
        ));
        ok("main() { xs as List<int> = [5];
            v as Ref<List<int>> = xs.ref();
            n as int = v.at(0).or(0); fortis_print(\"{n}\"); }");
        fails_with(
            &format!(
                "main() {{ {MAP} w as string = v.get(1).or(3);
                    fortis_print(\"{{w}}\"); }}"
            ),
            "`i64`, but `Ref<string>` is needed",
        );
    }

    #[test]
    fn a_literal_without_substitutions_is_a_static_spare() {
        ok(&format!(
            "main() {{ {MAP}
                shown as Ref<string> = v.get(2).or(\"нет\");
                fortis_print(\"{{shown}}\"); }}"
        ));
        ok(&format!(
            "main() {{ {MAP}
                shown as Ref<string> = v.get(2).or_else {{ \"нет\" }};
                fortis_print(\"{{shown}}\"); }}"
        ));
        let said = diagnostics(&format!(
            "main() {{ {MAP} id as int = 3;
                w as Ref<string> = v.get(1).or(\"нет {{id}}\");
                fortis_print(\"{{w}}\"); }}"
        ));
        assert!(
            said.iter().any(|d| d
                .notes
                .iter()
                .any(|n| n.contains("made at run time"))),
            "ожидалось замечание про run time, а получено {said:?}"
        );
        assert!(
            said.iter().any(|d| d
                .help
                .iter()
                .any(|h| h.contains("use a string without \
                                     substitutions"))),
            "ожидалась подсказка про литерал, а получено {said:?}"
        );
        fails_with(
            &format!(
                "main() {{ {MAP}
                    found as Ref<string> = v.get(2).or(\"нет\");
                    m.put(2, \"Вера\");
                    fortis_print(\"{{found}}\"); }}"
            ),
            "`m` is lent to",
        );
    }

    #[test]
    fn the_source_does_not_change_while_the_view_lives() {
        fails_with(
            &format!(
                "main() {{ {MAP}
                    name as Ref<string> = v.get(1).or_stop(\"нет\");
                    m.put(1, \"x\"); fortis_print(\"{{name.len()}}\"); }}"
            ),
            "`m` is lent to `name` for reading",
        );
        fails_with(
            &format!(
                "main() {{ {MAP}
                    n as int = v.get(1).then {{ |s| m.put(2, \"c\");
                        s.len() }}.or(0);
                    fortis_print(\"{{n}}\"); }}"
            ),
            "`m` is lent to `v` for reading",
        );
        ok(&format!(
            "main() {{ {MAP}
                name as Ref<string> = v.get(1).or_stop(\"нет\");
                fortis_print(\"{{name.len()}}\");
                m.put(1, \"x\"); fortis_print(\"{{m.len()}}\"); }}"
        ));
    }

    #[test]
    fn map_get_on_owning_value_requires_view() {
        let said = super::diagnostics(
            "main() {
                 m as mut Map<int, string> = Map();
                 m.put(1, \"a\");
                 got as ~string = m.get(1);
                 fortis_print(\"{got.or(\"\")}\");
             }",
        );
        assert!(
            said.iter().any(|d| {
                d.code == fortis_diagnostics::codes::E5028
                    && d.help.iter().any(|h| h.contains(".ref()"))
            }),
            "{said:?}"
        );
        ok("main() {
                m as mut Map<string, int> = Map();
                m.put(\"a\", 1);
                fortis_print(\"{m.get(\"a\").or(0)}\");
            }");
        ok(&format!(
            "main() {{ {MAP}
                fortis_print(\"{{v.get(1).or(\"нет\")}}\"); }}"
        ));
    }
}

mod lost_tests {
    use super::{fails_with, ok};

    const HALF: &str = "half(n as int) as ~int { return n / 2; }";

    #[test]
    fn a_thrown_away_absence_is_an_error() {
        fails_with(
            &format!("{HALF} main() {{ half(4); }}"),
            "the absence is thrown away",
        );
        fails_with(
            &format!(
                "{HALF} main() {{ x as ~int = 1; x.then {{ |v| v }};
                 }}"
            ),
            "the absence is thrown away",
        );
        fails_with(
            &format!(
                "{HALF} leave() as ~int {{ a as ~int = 8;
                    a.then {{ |v| half(v); }}.or_return();
                    return 0; }}
                 main() {{ leave()~; }}"
            ),
            "the absence is thrown away",
        );
    }

    #[test]
    fn an_answer_a_handling_and_an_end_are_not_lost() {
        fails_with(
            &format!(
                "{HALF} main() {{ a as ~int = 8;
                     a.then {{ |v| fortis_print(\"{{v}}\") }}; }}"
            ),
            "the absence is thrown away",
        );
        ok(&format!(
            "{HALF} deep() as ~(~int) {{ xs as List<int> = [];
                 return xs.first(); }}
             take() as ~int {{
                 deep().or_return();
                 deep().or_stop(\"none\");
                 return half(2);
             }}
             main() {{
                 deep()~;
                 take()~;
                 a as ~int = 8;
                 b as ~int = a.then {{ |v| half(v) }};
                 fortis_print(\"{{b.or(0)}}\");
                 a.then {{ |v| fortis_print(\"{{v}}\") }}~;
             }}"
        ));
    }

    #[test]
    fn an_absence_overwritten_unread_is_an_error() {
        fails_with(
            &format!(
                "{HALF} main() {{ x as mut ~int = half(3);
                     x = half(4); fortis_print(\"{{x.or(0)}}\"); }}"
            ),
            "the absence is overwritten unread",
        );
        ok(&format!(
            "{HALF} struct Box {{ v as mut ~int; }}
             main() {{
                 x as mut ~int = half(3);
                 fortis_print(\"{{x.or(0)}}\");
                 x = half(4);
                 y as mut ~int = half(3);
                 y = half(y.or(2));
                 z as mut ~int = half(3);
                 if x.or(0) > 0 {{ z = half(4); }}
                 p as mut Box = Box {{ v = half(3) }};
                 p::v = half(4);
                 n as mut int = 1;
                 n = 2;
                 fortis_print(\"{{x.or(0)}} {{y.or(0)}} {{z.or(0)}} {{p::v.or(0)}} {{n}}\");
             }}"
        ));
    }
}

mod refused_tests {
    use super::diagnostics;
    use fortis_diagnostics::{codes, Code};

    /// Returns all diagnostic codes emitted for `src`, in order.
    fn said(src: &str) -> Vec<Code> {
        diagnostics(src).iter().map(|d| d.code).collect()
    }

    #[test]
    fn a_refused_variable_is_not_named_again() {
        assert_eq!(
            said(
                "main() { x as Foo = 1; fortis_print(\"{x}\");
                          y as int = x + 1; }"
            ),
            vec![codes::E4002]
        );
    }

    #[test]
    fn a_refused_variable_takes_writes_quietly() {
        assert_eq!(
            said(
                "main() { x as Foo = 1; x = 2;
                          y as mut int = 0; y = x; }"
            ),
            vec![codes::E4002]
        );
    }

    #[test]
    fn a_refused_loop_variable_is_not_named_again() {
        assert_eq!(
            said(
                "main() { word as string = \"привет\";
                          for letter in word { fortis_print(\"{letter}\"); } }"
            ),
            vec![codes::E4021]
        );
    }

    #[test]
    fn a_refused_constant_is_not_named_again() {
        assert_eq!(
            said("const N as Foo = 3; main() { fortis_print(\"{N}\"); }"),
            vec![codes::E4002]
        );
    }

    #[test]
    fn a_refused_function_is_not_named_again() {
        assert_eq!(
            said(
                "twice(n as int) as Foo { return n * 2; }
                 main() { a as int = twice(2); }"
            ),
            vec![codes::E4002]
        );
        assert_eq!(
            said("show(p as Foo) { } main() { show(1); }"),
            vec![codes::E4002]
        );
    }

    #[test]
    fn a_refused_field_is_not_named_again() {
        assert_eq!(
            said(
                "struct Point { x as Foo; y as int; }
                 main() { p as Point = Point { x = 1, y = 2 };
                          fortis_print(\"{p::y}\"); }"
            ),
            vec![codes::E4002]
        );
    }

    #[test]
    fn an_independent_error_is_still_named() {
        assert_eq!(
            said("main() { x as Foo = 1; z as int = \"два\"; }"),
            vec![codes::E4002, codes::E4001]
        );
    }

    #[test]
    fn an_undeclared_name_is_still_named() {
        assert_eq!(
            said("main() { fortis_print(\"{total}\"); }"),
            vec![codes::E3001]
        );
    }
}

mod type_tests {
    use super::{fails_with, ok};

    #[test]
    fn declared_type_must_match() {
        ok("main() { a as int = 1; fortis_print(\"{a}\"); }");
        fails_with(
            "main() { a as int = 1.5; }",
            "declared type `i64`, but the value has type `f64`",
        );
        fails_with(
            "main() { a as bool = 1; }",
            "declared type `bool`, but the value has type `i64`",
        );
    }

    #[test]
    fn a_literal_must_be_writable_at_all() {
        fails_with(
            "main() { a as decimal = 1.123456789012345678901234567890d;
                      fortis_print(\"{a}\"); }",
            "the number is not exact",
        );
        fails_with(
            "main() { a as decimal =
                          9999999999999999999999999999999999999999;
                      fortis_print(\"{a}\"); }",
            "number is too long",
        );
        ok("main() { a as i128 =
                -170141183460469231731687303715884105728;
            fortis_print(\"{a}\"); }");
    }

    #[test]
    fn literal_width_comes_from_declaration() {
        ok("main() { a as i8 = 127; fortis_print(\"{a}\"); }");
        fails_with(
            "main() { a as i8 = 128; }",
            "128 does not fit in `i8`",
        );
        ok("main() { a as i8 = -128; }");
        fails_with(
            "main() { a as i8 = -129; }",
            "-129 does not fit in `i8`",
        );
        fails_with(
            "main() { a as u8 = 256; }",
            "does not fit in `u8`",
        );
        fails_with(
            "main() { a as u8 = -1; }",
            "`-` does not apply to `u8`",
        );
    }

    #[test]
    fn mixed_widths_rejected() {
        fails_with(
            "main() { a as i32 = 1; b as i64 = 2; c as i64 = a + b; }",
            "operands of different types",
        );
    }

    #[test]
    fn the_place_types_literal_arithmetic() {
        ok("f(a as i8) as i8 { return a; }
            main() { x as i8 = 1 + 1; y as f64 = 1 + 2;
                     fortis_print(\"{x} {y} {f(2 * 3)}\"); }");
    }

    #[test]
    fn the_note_reads_what_is_written() {
        let notes = |src: &str| -> Vec<String> {
            super::diagnostics(src)
                .into_iter()
                .flat_map(|d| d.notes)
                .collect()
        };
        let got = notes(
            "main() { f as u8 = 6; m as u8 = 2;
                      b as bool = f & m > 0; }",
        );
        assert!(
            got.iter().any(|n| n.contains("`(a & b) > c`")),
            "{got:?}"
        );
        let got = notes("main() { a as u8 = 20; fortis_print(\"{200 + a}\"); }");
        assert!(
            got.iter().any(|n| n.contains("`k as u8 = 200;`")),
            "{got:?}"
        );
        ok("main() { f as u8 = 6; m as u8 = 2;
                     b as bool = (f & m) > 0; a as u8 = 20;
                     c as u8 = a + 200; d as u8 = 30 + a;
                     e as ~i8 = 1 + 1;
                     fortis_print(\"{b} {c} {d} {e.or(0)}\"); }");
    }

    #[test]
    fn aliases_are_the_same_type() {
        ok("main() { a as int = 1; b as i64 = 2; c as int = a + b;
            fortis_print(\"{c}\"); }");
    }

    #[test]
    fn bit_operations_want_integers() {
        ok("main() { a as int = 6; b as int = 3; c as int = a & b;
            fortis_print(\"{c}\"); }");
        fails_with(
            "main() { a as decimal = 1.00d; b as decimal = 2.00d;
             c as decimal = a & b; }",
            "`&` applies only to integers, not to `decimal`",
        );
    }

    #[test]
    fn logic_wants_bool() {
        ok("main() { a as bool = true; b as bool = false;
            c as bool = a && b; fortis_print(\"{c}\"); }");
        fails_with(
            "main() { a as int = 1; b as int = 2;
                    c as bool = a && b; }",
            "`&&` applies to `bool`, not to `i64`",
        );
    }
}

mod scope_tests {
    use super::{diagnostics, fails_with, ok};

    #[test]
    fn unknown_name_rejected() {
        fails_with("main() { fortis_print(\"{zzz}\"); }", "is not declared");
    }

    #[test]
    fn scope_ends_with_the_block() {
        fails_with(
            "helper() { a as int = 1; fortis_print(\"{a}\"); } main() {
             fortis_print(\"{a}\"); }",
            "is not declared",
        );
    }

    #[test]
    fn repeat_in_one_scope_needs_shadow() {
        fails_with(
            "main() { a as int = 1; a as int = 2; }",
            "is already taken in this scope",
        );
    }

    #[test]
    fn shadowing_an_outer_scope_needs_shadow() {
        fails_with(
            "main() { a as int = 1; if true { a as int = 2; } }",
            "shadows an outer one",
        );
    }

    #[test]
    fn shadow_over_nothing_rejected() {
        fails_with(
            "main() { shadow a as int = 1; }",
            "`shadow` with a free name `a`",
        );
    }

    #[test]
    fn a_float_literal_must_be_written_exactly() {
        fails_with(
            "main() {
                 a as f64 = 170141183460469231731687303715884105727;
                 fortis_print(\"{a}\");
             }",
            "the number is not exact in `f64`: 39 significant digits",
        );
        fails_with(
            "main() {
                 b as f32 = 16777217;
                 fortis_print(\"{b}\");
             }",
            "the number is not exact in `f32`: 8 significant digits",
        );
    }

    #[test]
    fn a_float_literal_must_fit_the_declared_width() {
        let wide = "1".to_string() + &"0".repeat(300);
        fails_with(
            &format!("main() {{ a as f32 = {wide}.0; fortis_print(\"{{a}}\"); }}"),
            "the number does not fit in `f32`",
        );
        let wider = "1".to_string() + &"0".repeat(400);
        fails_with(
            &format!("main() {{ a as f64 = {wider}.0; fortis_print(\"{{a}}\"); }}"),
            "the number does not fit in `f64`",
        );
    }

    #[test]
    fn float_arithmetic_carries_the_panic_effect() {
        fails_with(
            "sum() as float (io) { return 1.5 + 2.0; }
             main() { fortis_print(\"{sum()}\"); }",
            "effect `panic` is not declared",
        );
    }

    #[test]
    fn an_absence_names_the_way_out_and_the_declaration() {
        let said = diagnostics(
            "main() { a as ~int = 1; b as int = a; }",
        );
        let d = said
            .iter()
            .find(|d| d.code == fortis_diagnostics::codes::E4006)
            .expect("E4006 сказан");
        assert!(
            d.help.iter().any(|h| h.contains(".or(...)")
                && !h.contains(".then")
                && h.contains(".or_return()")),
            "{:?}",
            d.help
        );
        assert!(
            d.secondary.iter().any(|l| l.text
                == "expected due to this: `int` is `i64`"),
            "{:?}",
            d.secondary
        );
        ok("main() {
                x as ~int = 5;
                y as int = x.or(0);
                fortis_print(\"{y}\");
            }");
        ok("take(x as ~int) as ~int {
                y as int = x.or_return();
                return y;
            }
            main() { fortis_print(\"{take(5).or(0)}\"); }");
        let said = diagnostics(
            "main() {
                 x as ~int = 5;
                 n as int = 2;
                 m as ~int = x.then { |v| v } + n;
                 fortis_print(\"{m.or(0)}\");
             }",
        );
        let d = said
            .iter()
            .find(|d| d.code == fortis_diagnostics::codes::E4018)
            .expect("E4018");
        assert!(
            d.notes.iter().any(|n| n.contains(".or(...)")
                && !n.contains(".then")),
            "{:?}",
            d.notes
        );
        ok("main() {
                x as ~int = 5;
                n as int = 2;
                fortis_print(\"{x.or(0) + n}\");
            }");
    }

    #[test]
    fn an_argument_has_no_declaration_to_point_at() {
        let said = diagnostics(
            "g(n as int) { } main() { a as ~int = 1; g(a); }",
        );
        let d = said
            .iter()
            .find(|d| d.code == fortis_diagnostics::codes::E4006)
            .expect("E4006 сказан");
        assert!(d.help.iter().any(|h| h.contains(".or(...)")));
        assert!(d.secondary.is_empty(), "{:?}", d.secondary);
    }

    #[test]
    fn a_return_points_at_the_function_result() {
        let said = diagnostics(
            "f() as int { a as ~int = 1; return a; } main() { }",
        );
        let d = said
            .iter()
            .find(|d| d.code == fortis_diagnostics::codes::E4006)
            .expect("E4006 сказан");
        assert!(
            d.secondary.iter().any(|l| l.text
                == "expected due to this: `int` is `i64`"),
            "{:?}",
            d.secondary
        );
    }

    #[test]
    fn an_undeclared_panic_points_at_questions() {
        let said = diagnostics(
            "split(a as int, b as int) as int (io) {
                 c as int = a / b; return c;
             }
             main() { fortis_print(\"{split(7, 2)}\"); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == fortis_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            d.notes.iter().any(|n| n.contains("xs.at(i)")
                && n.contains("a.div(b)")
                && n.contains("has")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn a_deliberate_stop_does_not_mention_questions() {
        let said = diagnostics(
            "tell(a as ~int) (io) { a.or_stop(\"lost\"); }
             main() { tell(7); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == fortis_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            !d.notes.iter().any(|n| n.contains("xs.at(i)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn an_undeclared_index_panic_points_at_questions() {
        let said = diagnostics(
            "pick(xs as List<int>, i as int) as int (io) {
                 return xs[i];
             }
             main() { values as List<int> = [1];
                      fortis_print(\"{pick(values, 0)}\"); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == fortis_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            d.notes.iter().any(|n| n.contains("xs.at(i)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn a_map_index_panic_points_at_get() {
        let said = diagnostics(
            "look() as int (io) {
                 m as mut Map<string, int> = Map();
                 m.put(\"a\", 1);
                 return m[\"a\"];
             }
             main() { fortis_print(\"{look()}\"); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == fortis_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            d.notes.iter().any(|n| n.contains("m.get(k)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn a_borrowed_panic_does_not_offer_a_question_at_the_call() {
        let said = diagnostics(
            "split(a as int, b as int) as int { return a / b; }
             show(a as int, b as int) (io) {
                 fortis_print(\"{split(a, b)}\");
             }
             main() { show(7, 2); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == fortis_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            !d.notes.iter().any(|n| n.contains("xs.at(i)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn an_undeclared_allocation_does_not_mention_questions() {
        let said = diagnostics(
            "tell(n as int) (io) { s = \"{n}\"; }
             main() { tell(7); }",
        );
        let d = said
            .iter()
            .find(|d| d.code == fortis_diagnostics::codes::E6001)
            .expect("E6001 сказан");
        assert!(
            !d.notes.iter().any(|n| n.contains("xs.at(i)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn there_is_no_unsigned_width_of_a_hundred_and_twenty_eight() {
        fails_with(
            "main() {
                 a as u128 = 1;
                 fortis_print(\"{a}\");
             }",
            "unknown type `u128`",
        );
    }

    #[test]
    fn loop_step_and_match_bindings_refuse_silent_shadowing() {
        for (what, code) in [
            (
                "for",
                "main() { x as int = 9; for x in 0..2 { fortis_print(\"{x}\"); } }",
            ),
            (
                "step",
                "half(n as int) as ~int requires n % 2 == 0 {
                 return n / 2; }
                 main() {
                     x as int = 9;
                     half(4).then { |x| x + 1 }~;
                     fortis_print(\"{x}\");
                 }",
            ),
            (
                "match",
                "enum E { a(x as int), b }
                 main() {
                     x as int = 9;
                     e as E = E::a { x = 1 };
                     v as int = match e { E::a(x) => x, E::b => 0 };
                     fortis_print(\"{v}\");
                 }",
            ),
            (
                "search",
                "main() {
                     x as int = 9;
                     xs as List<int> = [1, 2, 3];
                     found as bool = xs.any[x](x > 1);
                     fortis_print(\"{x} {found}\");
                 }",
            ),
        ] {
            let said = diagnostics(code);
            assert!(
                said.iter().any(|d| d.code == fortis_diagnostics::codes::E3004),
                "{what}: {said:?}"
            );
        }
        ok("main() {
                for x in 0..2 { fortis_print(\"{x}\"); }
                for x in 0..2 { fortis_print(\"{x}\"); }
            }");
    }
}

mod branch_tests {
    use super::{diagnostics, fails_with, ok};

    #[test]
    fn an_optional_in_a_condition_points_at_the_step() {
        let said = diagnostics(
            "main() { s_from as List<string> = []; s as ~string =
             s_from.first();
                      if s { fortis_print(\"да\"); } }",
        );
        let d = said
            .iter()
            .find(|d| d.code == fortis_diagnostics::codes::E4020)
            .expect("E4020 сказан");
        assert!(
            d.notes.iter().any(|n| n.contains(".then")
                && n.contains(".or(false)")
                && n.contains("parentheses")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn condition_must_be_bool() {
        ok("main() { a as int = 1; if a != 0 { fortis_print(\"да\"); } }");
        fails_with(
            "main() { a as int = 1; if a { fortis_print(\"да\"); } }",
            "the condition must be `bool`",
        );
        fails_with(
            "main() { a as string = \"x\"; while a {
                    fortis_print(\"да\"); } }",
            "the condition must be `bool`",
        );
    }

    #[test]
    fn branch_is_its_own_scope() {
        fails_with(
            "main() { r as bool = true; if r { a as int = 1;
             } fortis_print(\"{a}\"); }",
            "is not declared",
        );
    }
}

mod loop_tests {
    use super::{errors, fails_with, ok};

    #[test]
    fn jumps_need_a_loop_around() {
        ok("main() { for i in 0..3 { break; } }");
        fails_with(
            "main() { break; }",
            "`break` and `continue` exist only inside a loop",
        );
        fails_with(
            "main() { r as bool = true; if r { continue; } }",
            "`break` and `continue` exist only inside a loop",
        );
    }

    #[test]
    fn range_bounds_are_one_type() {
        ok("main() { for i in 0..3 { fortis_print(\"{i}\"); } }");
        fails_with(
            "main() { a as i32 = 0; b as i64 = 3;
             for i in a..b { } }",
            "range bounds of different types",
        );
        fails_with(
            "main() { for i in 3 { } }",
            "a range or a list can be walked, but this is `i64`",
        );
    }

    #[test]
    fn a_range_is_a_value_with_a_written_type() {
        ok("walk(r as Range<int>) { for i in r { fortis_print(\"{i}\"); } }
            window(a as int, n as int) as Range<int> {
                return a..a + n;
            }
            main() { r as Range<int> = 1..8; walk(r);
                     walk(window(2, 3)); }");
        fails_with(
            "main() { r as Range<bool> = 1..8; }",
            "unknown type `Range<bool>`",
        );
    }

    #[test]
    fn a_literal_bound_takes_the_other_width() {
        ok("main() { n as u8 = 9;
                     for i in 0..n { x as u8 = i;
                         fortis_print(\"{x}\"); } }");
        ok("main() { low as u8 = 250;
                     for b in low.. { x as u8 = b;
                         fortis_print(\"{x}\"); } }");
    }

    #[test]
    fn a_refused_range_is_named_once() {
        let e = errors(
            "main() { a as i32 = 0; b as i64 = 3;
                      for i in a..b { fortis_print(\"{i}\"); } }",
        );
        assert_eq!(e.len(), 1, "{e:?}");
    }

    #[test]
    fn range_bounds_must_be_integers() {
        fails_with(
            "main() { for i in true..3 { } }",
            "range bounds must be integers",
        );
    }

    #[test]
    fn loop_variable_keeps_the_width_of_the_bounds() {
        fails_with(
            "main() { a as u8 = 0; b as u8 = 3; c as i64 = 1;
             for i in a..b { d as i64 = i + c; } }",
            "operands of different types",
        );
    }

    #[test]
    fn writing_needs_mut() {
        ok("main() { a as mut int = 1; a = 2; fortis_print(\"{a}\"); }");
        fails_with(
            "main() { a as int = 1; a = 2; }",
            "`a` cannot be written: declared without `mut`",
        );
        fails_with(
            "main() { for i in 0..3 { i = 1; } }",
            "`i` cannot be written: a loop variable is immutable",
        );
        fails_with(
            "const N as int = 1; main() { N = 2; }",
            "`N` cannot be written: a constant does not change",
        );
        fails_with(
            "main() { x as ~int = 7;
                      x.then { |v| v = 2; v }~; }",
            "`v` cannot be written: a step parameter is a value",
        );
    }

    #[test]
    fn a_receiver_cannot_be_replaced_whole() {
        fails_with(
            "entity Box { n as int = 1;
                          mut state.reset() { state = Box { n = 9 }; } }
             main() { b as mut Box = Box {}; b.reset(); }",
            "`state` cannot be assigned whole",
        );
        ok("entity Box { n as mut int = 1;
                         mut state.bump() { state::n = 9; } }
            main() { b as mut Box = Box {}; b.bump();
                     fortis_print(\"{b::n}\"); }");
    }

    #[test]
    fn assignment_keeps_the_type() {
        fails_with(
            "main() { a as mut int = 1; a = \"x\"; }",
            "`a` is declared as `i64`, but `string` is assigned",
        );
        fails_with("main() { a = 1; }", "is not declared");
    }
}

mod function_tests {
    use super::{diagnostics, fails_with, ok};

    #[test]
    fn call_checks_the_signature() {
        ok("main() { fortis_print(\"{add(1, 2)}\"); }
            add(a as int, b as int) as int { return a + b; }");
        fails_with(
            "main() { fortis_print(\"{add(1)}\"); }
                    add(a as int, b as int) as int { return a + b; }",
            "arguments for `add`: expected 2, passed 1",
        );
        fails_with(
            "main() { s as string = \"x\"; fortis_print(\"{twice(s)}\"); }
                    twice(a as int) as int { return a + a; }",
            "argument of type `string`, parameter `i64`",
        );
    }

    #[test]
    fn declaration_order_does_not_matter() {
        ok("main() { fortis_print(\"{one()}\"); }
            one() as int { return 1; }");
    }

    #[test]
    fn result_type_is_checked() {
        fails_with(
            "main() { }
                    one() as int { return \"один\"; }",
            "declared result `i64`, but `string` is returned",
        );
        fails_with(
            "main() { }
                    nothing() { return 1; }",
            "the function declared no result",
        );
        fails_with(
            "main() { }
                    one() as int { return; }",
            "must return `i64`",
        );
    }

    #[test]
    fn every_path_must_return() {
        ok("main() { }
            sign(x as int) as int { if x > 0 { return 1; } else {
            return 0; } }");
        fails_with(
            "main() { }
                    sign(x as int) as int { if x > 0 { return 1; } }",
            "function `sign` does not return a value on every path",
        );
    }

    #[test]
    fn parameter_is_a_variable_of_the_body() {
        fails_with(
            "main() { }
                    f(x as int) as int { x = 1; return x; }",
            "`x` cannot be written: declared without `mut`",
        );
        ok("main() { }
            f(x as mut int) as int { x = 1; return x; }");
    }

    #[test]
    fn main_has_one_signature() {
        fails_with(
            "main() as int { return 0; }",
            "`main` has one signature",
        );
        fails_with("main(x as int) { }", "`main` has one signature");
        fails_with("main<T>() { }", "`main` has one signature");
    }

    #[test]
    fn literal_takes_width_from_the_parameter() {
        ok("main() { small(127); }
            small(x as i8) { fortis_print(\"{x}\"); }");
        fails_with(
            "main() { small(128); }
                    small(x as i8) { fortis_print(\"{x}\"); }",
            "128 does not fit in `i8`",
        );
    }

    #[test]
    fn an_early_return_gives_no_object() {
        fails_with(
            "struct S {
                 n as int;

                 make() as State {
                     return;
                     State { n = 1 }
                 }
             }

             main() { s as S = S(); fortis_print(\"{s::n}\"); }",
            "the function must return `S`",
        );
    }

    #[test]
    fn a_bare_return_of_an_optional_asks_for_the_reason() {
        let said = diagnostics(
            "half(n as int) as ~int { return; } main() { }",
        );
        let help = said[0].help.join(" ");
        assert!(help.contains("return ~;"), "{said:?}");
    }

    #[test]
    fn a_constructor_does_not_write_into_a_built_object() {
        fails_with(
            "entity S { n as int; }

             entity B {
                 s as S;

                 make(given as mut S) as State {
                     given::n = 9;
                     State { s = given }
                 }
             }

             main() {
                 one as S = S { n = 1 };
                 b as B = B(one);
                 fortis_print(\"{b::s::n}\");
             }",
            "cannot be written",
        );
    }

    #[test]
    fn a_parameter_may_not_be_called_receiver() {
        fails_with(
            "struct S {
                 n as int;

                 make(state as mut S) as State {
                     State { n = 9 }
                 }
             }

             main() { fortis_print(\"готово\"); }",
            "`state` is reserved: an argument cannot take its name",
        );
    }

    #[test]
    fn there_is_no_state_in_make() {
        fails_with(
            "entity S {
                 n as int;

                 make() as State {
                     fortis_print(\"{state::n}\");
                     State { n = 1 }
                 }
             }

             main() { s as S = S(); fortis_print(\"{s::n}\"); }",
            "name `state` is not declared",
        );
    }

    #[test]
    fn a_literal_names_a_field_once() {
        fails_with(
            "entity C {
                 n as int;

                 make() as State {
                     State { n = 1, n = 2 }
                 }
             }

             main() { c as C = C(); fortis_print(\"{c::n}\"); }",
            "field `n` is named twice",
        );
    }

    #[test]
    fn a_constructor_answers_on_every_path() {
        ok("entity D {
                 n as int;

                 make(one as bool) as State {
                     if one { return State { n = 1 }; }
                     State { n = 2 }
                 }
             }

             main() { d as D = D(true); fortis_print(\"{d::n}\"); }");
        fails_with(
            "entity D {
                 n as int;

                 make(one as bool) as State {
                     if one { return State { n = 1 }; }
                 }
             }

             main() { d as D = D(true); fortis_print(\"{d::n}\"); }",
            "the constructor of `D` does not return a value",
        );
    }

    #[test]
    fn the_own_literal_is_only_the_answer() {
        fails_with(
            "entity D {
                 n as int;

                 make() as State {
                     spare as D = State { n = 0 };
                     State { n = 1 }
                 }
             }

             main() { d as D = D(); fortis_print(\"{d::n}\"); }",
            "it is not built with a literal",
        );
    }

    #[test]
    fn the_constructor_gives_its_own_type() {
        fails_with(
            "entity D {
                 n as int;

                 make() as int {
                     1
                 }
             }

             main() { d as D = D(); fortis_print(\"{d::n}\"); }",
            "the constructor of `D` gives `State`, `~State`, or `State ~ Fault`",
        );
    }
}

mod match_tests {
    use super::{diagnostics, errors, fails_with, ok};

    #[test]
    fn a_negative_literal_named_twice_is_dead() {
        fails_with(
            "main() { n as int = -1;
                r as int = match n { -1 => 1, -1 => 2, _ => 0 };
                fortis_print(\"{r}\"); }",
            "this arm never runs",
        );
    }

    #[test]
    fn wildcard_is_required() {
        ok("main() { n as int = 1;
            s as string = match n { 1 => \"раз\", _ => \"иначе\" };
                                           fortis_print(\"{s}\"); }");
        fails_with(
            "main() { n as int = 1;
                    s as string = match n { 1 => \"раз\" };
                    fortis_print(\"{s}\"); }",
            "the match is incomplete",
        );
    }

    #[test]
    fn truth_is_covered_by_its_two_values() {
        ok("main() { f as bool = true;
            n as int = match f { true => 1, false => 2 };
            fortis_print(\"{n}\"); }");
        assert_eq!(
            errors(
                "main() { f as bool = true;
                          n as int = match f { true => 1 };
                          fortis_print(\"{n}\"); }"
            ),
            ["the match is incomplete: not covered `false`"]
        );
        fails_with(
            "main() { f as bool = true;
                    n as int = match f { true => 1, false => 2,
                                         _ => 3 };
                    fortis_print(\"{n}\"); }",
            "never runs",
        );
    }

    #[test]
    fn every_variant_named_leaves_nothing_below() {
        fails_with(
            "enum Phase { open, closed }
             main() { s as Phase = Phase::open;
                    n as int = match s {
                        Phase::open => 1, Phase::closed => 2, _ => 3 };
                    fortis_print(\"{n}\"); }",
            "never runs",
        );
    }

    #[test]
    fn a_variant_named_twice_is_dead() {
        fails_with(
            "enum Phase { open, closed }
             main() { s as Phase = Phase::open;
                    n as int = match s {
                        Phase::open => 1, Phase::open => 3,
                        Phase::closed => 2 };
                    fortis_print(\"{n}\"); }",
            "never runs",
        );
    }

    #[test]
    fn arm_below_wildcard_is_dead() {
        fails_with(
            "main() { n as int = 1;
                    s as string = match n {
                    _ => \"иначе\", 1 => \"раз\" };
                    fortis_print(\"{s}\"); }",
            "never runs",
        );
    }

    #[test]
    fn repeated_pattern_is_dead() {
        fails_with(
            "main() { n as int = 1;
                    s as string = match n {
                    1 => \"раз\", 1 => \"ещё\", _ => \"и\" };
                    fortis_print(\"{s}\"); }",
            "never runs",
        );
    }

    #[test]
    fn repeated_string_pattern_is_dead() {
        fails_with(
            "main() {
                    s as string = match \"one\" {
                    \"one\" => 1, \"one\" => 2, _ => 3 };
                    fortis_print(\"{s}\"); }",
            "never runs",
        );
    }

    #[test]
    fn different_strings_are_both_alive() {
        ok(
            "main() {
                    n as int = match \"one\" {
                    \"one\" => 1, \"two\" => 2, _ => 3 };
                    fortis_print(\"{n}\"); }",
        );
    }

    #[test]
    fn substituted_strings_are_not_repeats() {
        ok(
            "main() {
                    a as string = \"one\";
                    b as string = \"one\";
                    n as int = match a {
                    \"{a}\" => 1, \"{b}\" => 2, _ => 3 };
                    fortis_print(\"{n}\"); }",
        );
    }

    #[test]
    fn arms_give_one_type() {
        fails_with(
            "main() { n as int = 1;
                    x as int = match n { 1 => 10, _ => \"много\" };
                    fortis_print(\"{x}\"); }",
            "arms give different types",
        );
    }

    #[test]
    fn pattern_matches_the_subject_type() {
        fails_with(
            "main() { n as int = 1;
                    s as string = match n {
                    \"раз\" => \"раз\", _ => \"и\" };
                    fortis_print(\"{s}\"); }",
            "pattern of type `string`, but the subject is `i64`",
        );
    }

    #[test]
    fn literal_in_the_arm_takes_width_from_the_place() {
        ok(
            "main() { n as int = 1;
            x as i8 = match n { 1 => 127, _ => 0 }; fortis_print(\"{x}\"); }",
        );
        fails_with(
            "main() { n as int = 1;
                    x as i8 = match n { 1 => 128, _ => 0 };
                    fortis_print(\"{x}\"); }",
            "128 does not fit in `i8`",
        );
    }

    #[test]
    fn a_dash_does_not_stop_the_walk() {
        let said = errors(
            "main() {
                 n as int = 1;
                 s as string = match n {
                     _ => \"что-то\",
                     1 => not_defined_anywhere,
                 };
                 fortis_print(\"{s}\");
             }",
        );
        assert!(
            said.iter().any(|e| e.contains("never runs")),
            "{said:?}"
        );
        assert!(
            said.iter().any(|e| e.contains("is not declared")),
            "{said:?}"
        );
    }

    #[test]
    fn a_variant_pattern_is_checked_against_anything() {
        fails_with(
            "enum E { x(n as int) }

             main() {
                 s as string = match 1 {
                     E::x(n) => \"вариант\",
                     _ => \"прочее\",
                 };
                 fortis_print(\"{s}\");
             }",
            "pattern about `E`, but the subject is `i64`",
        );
    }

    #[test]
    fn operators_are_refused_in_match_patterns() {
        for (src, need_bar_help) in [
            (
                "main() {
                     n as int = 3;
                     s as string = match n { 1 | 2 => \"a\", _ =>
                     \"b\" };
                     fortis_print(\"{s}\");
                 }",
                true,
            ),
            (
                "const BASE as int = 1;
                 main() {
                     n as int = 2;
                     s as string = match n { BASE + 1 => \"a\", _ =>
                     \"b\" };
                     fortis_print(\"{s}\");
                 }",
                false,
            ),
            (
                "const READY as bool = true;
                 main() {
                     flag as bool = false;
                     s as string = match flag { !READY => \"a\", _ =>
                     \"b\" };
                     fortis_print(\"{s}\");
                 }",
                false,
            ),
        ] {
            let said = diagnostics(src);
            let d = said
                .iter()
                .find(|d| d.code == fortis_diagnostics::codes::E7011)
                .expect("E7011");
            if need_bar_help {
                assert!(
                    d.help.iter().any(|h| h.contains("separate")),
                    "{d:?}"
                );
            }
        }
        ok("const NEG as int = -2;
            main() {
                n as int = -1;
                s as string = match n {
                    -1 => \"minus one\",
                    NEG => \"minus two\",
                    _ => \"other\",
                };
                fortis_print(\"{s}\");
            }");
    }

    #[test]
    fn repeated_constant_patterns_are_dead() {
        for patterns in [
            "MAX => 1, MAX => 2, _ => 0",
            "MAX.. => 1, MAX.. => 2, _ => 0",
            "-MAX => 1, -MAX => 2, _ => 0",
        ] {
            let src = format!(
                "const MAX as int = 5;
                 main() {{
                     n as int = 5;
                     s as int = match n {{ {patterns} }};
                     fortis_print(\"{{s}}\");
                 }}"
            );
            fails_with(&src, "this arm never runs");
        }
        ok("const MAX as int = 5;
            main() {
                n as int = 5;
                s as int = match n {
                    MAX => 1,
                    5 => 2,
                    -MAX => 3,
                    -5 => 4,
                    _ => 0,
                };
                fortis_print(\"{s}\");
            }");
        ok("const MAX as string = \"1\";
            main() {
                t as string = \"1\";
                n as int = match t {
                    MAX => 1,
                    \"1\" => 2,
                    _ => 0,
                };
                fortis_print(\"{n}\");
            }");
    }

    #[test]
    fn an_enum_variant_duplicate_is_reported_once() {
        let said = diagnostics(
            "enum Phase { open, closed }
             main() {
                 s as Phase = Phase::open;
                 n as int = match s {
                     Phase::open => 1,
                     Phase::open => 2,
                     Phase::closed => 3,
                 };
                 fortis_print(\"{n}\");
             }",
        );
        let dead = said
            .iter()
            .filter(|d| {
                d.code == fortis_diagnostics::codes::E7002
            })
            .count();
        assert_eq!(dead, 1, "{said:?}");
    }

    #[test]
    fn enum_payload_bools_are_exhaustive_by_arms() {
        ok("enum E { a(b as bool), b }
            main() {
                e as E = E::b;
                n as int = match e {
                    E::a(true) => 1,
                    E::a(false) => 2,
                    E::b => 3,
                };
                fortis_print(\"{n}\");
            }");
        assert_eq!(
            errors(
                "enum E { a(b as bool), b }
                 main() {
                     e as E = E::b;
                     n as int = match e {
                         E::a(true) => 1,
                         E::b => 2,
                     };
                     fortis_print(\"{n}\");
                 }"
            ),
            ["the match is incomplete: not covered a"]
        );
    }

    #[test]
    fn nested_enum_payload_is_exhaustive_by_inner_variants() {
        ok("enum Inner { x, y }
            enum E { a(i as Inner), b }
            main() {
                e as E = E::b;
                n as int = match e {
                    E::a(Inner::x) => 1,
                    E::a(Inner::y) => 2,
                    E::b => 3,
                };
                fortis_print(\"{n}\");
            }");
        assert_eq!(
            errors(
                "enum Inner { x, y }
                 enum E { a(i as Inner), b }
                 main() {
                     e as E = E::b;
                     n as int = match e {
                         E::a(Inner::x) => 1,
                         E::b => 2,
                     };
                     fortis_print(\"{n}\");
                 }"
            ),
            ["the match is incomplete: not covered a"]
        );
    }

    #[test]
    fn multi_argument_payload_is_exhaustive_by_arms() {
        ok("enum E { a(x as bool, y as bool), b }
            main() {
                e as E = E::b;
                n as int = match e {
                    E::a(true, true) => 1,
                    E::a(true, false) => 2,
                    E::a(false, _) => 3,
                    E::b => 4,
                };
                fortis_print(\"{n}\");
            }");
        assert_eq!(
            errors(
                "enum E { a(x as bool, y as bool), b }
                 main() {
                     e as E = E::b;
                     n as int = match e {
                         E::a(true, true) => 1,
                         E::a(true, false) => 2,
                         E::a(false, true) => 3,
                         E::b => 4,
                     };
                     fortis_print(\"{n}\");
                 }"
            ),
            ["the match is incomplete: not covered a"]
        );
    }

    #[test]
    fn record_payload_is_exhaustive_when_fields_are() {
        ok("struct P { x as bool; y as bool; }
            enum E { a(p as P), b }
            main() {
                e as E = E::b;
                n as int = match e {
                    E::a(P { x = _, y = true }) => 1,
                    E::a(P { x = _, y = false }) => 2,
                    E::b => 3,
                };
                fortis_print(\"{n}\");
            }");
        ok("struct P { x as int; y as bool; }
            enum E { a(p as P), b }
            main() {
                e as E = E::b;
                n as int = match e {
                    E::a(P { .. }) => 1,
                    E::b => 2,
                };
                fortis_print(\"{n}\");
            }");
        assert_eq!(
            errors(
                "struct P { x as bool; y as bool; }
                 enum E { a(p as P), b }
                 main() {
                     e as E = E::b;
                     n as int = match e {
                         E::a(P { x = true, y = _ }) => 1,
                         E::b => 2,
                     };
                     fortis_print(\"{n}\");
                 }"
            ),
            ["the match is incomplete: not covered a"]
        );
    }

    #[test]
    fn duplicate_or_subsumed_nested_variant_arms_are_dead() {
        for arms in [
            "E::a(true) => 1, E::a(true) => 2, \
             E::a(false) => 3, E::b => 4",
            "E::a(_) => 1, E::a(true) => 2, \
             E::a(false) => 3, E::b => 4",
        ] {
            let src = format!(
                "enum E {{ a(b as bool), b }}
                 main() {{
                     e as E = E::b;
                     n as int = match e {{ {arms} }};
                     fortis_print(\"{{n}}\");
                 }}"
            );
            fails_with(&src, "this arm never runs");
        }
        let multi = format!(
            "enum E {{ a(x as bool, y as bool), b }}
             main() {{
                 e as E = E::b;
                 n as int = match e {{
                     {} }};
                 fortis_print(\"{{n}}\");
             }}",
            "E::a(true, _) => 1, E::a(true, false) => 2, \
             E::a(false, _) => 3, E::b => 4"
        );
        fails_with(&multi, "this arm never runs");
        fails_with(
            "enum Inner { x, y }
             enum E { a(i as Inner), b }
             main() {
                 e as E = E::b;
                 n as int = match e {
                     E::a(Inner::x) => 1,
                     E::a(Inner::x) => 2,
                     E::a(Inner::y) => 3,
                     E::b => 4,
                 };
                 fortis_print(\"{n}\");
             }",
            "this arm never runs",
        );
        fails_with(
            "struct P { x as int; }
             enum E { a(p as P), b }
             main() {
                 e as E = E::b;
                 n as int = match e {
                     E::a(P { x = 1 }) => 1,
                     E::a(P { x = 1 }) => 2,
                     E::a(_) => 3,
                     E::b => 4,
                 };
                 fortis_print(\"{n}\");
             }",
            "this arm never runs",
        );
    }

    #[test]
    fn decimal_range_end_notes_no_overflow_site() {
        let src = "const ZERO as int = 0;
                   main() {
                       d as decimal = 1.0d;
                       n as int = match d { ZERO..1.0d => 1, _ => 0 };
                       fortis_print(\"{n}\");
                   }";
        let file = fortis_diagnostics::SourceFile::new(0, "проба", src);
        let mut sink = fortis_diagnostics::Sink::new();
        let tokens = fortis_lexer::Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        let checked = crate::check_artifact(&program, &mut sink);
        assert!(checked.sites.entries().iter().all(|s| {
            s.reason != Some(fortis_trap::Reason::ArithmeticOverflow)
        }));
    }
}

mod optional_tests {
    use super::{fails_with, ok};

    #[test]
    fn an_absence_needs_a_place_that_tells_its_type() {
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first(); n as int = a.or(0); }");
        fails_with(
            "struct B { v as int; } main() { b as B = B { v~ }; }",
            "`i64` has no absence: this field cannot start empty",
        );
    }

    #[test]
    fn optional_is_a_different_type() {
        fails_with(
            "main() { a as ~int = 1; b as int = a; }",
            "`~i64` may be absent where `i64` is required",
        );
        fails_with(
            "main() { a as ~int = 1; b as int = a + 1; }",
            "operands of different types: `~i64` and `i64`",
        );
    }

    #[test]
    fn an_absence_is_not_shown() {
        fails_with(
            "main() { a as ~int = 7; fortis_print(\"{a}\"); }",
            "`~i64` may be absent: a string shows a value",
        );

        ok("main() { a as ~int = 7; n as int = a.or(0);
            fortis_print(\"{n}\"); }");
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first();
                n as int = a.or_else { fortis_print(\"почему: {~}\"); 0 };
                }");
        fails_with(
            "struct Node { next as ~int; }
             main() { n as Node = Node { next = 7 };
                      fortis_print(\"{n}\"); }",
            "`Node` may hold an absence",
        );
        fails_with(
            "main() { a as ~int = 7; xs as List<~int> = [a];
                fortis_print(\"{xs}\"); }",
            "`List<~i64>` may hold an absence",
        );
    }

    #[test]
    fn a_type_parameter_may_stand_for_an_absence() {
        fails_with(
            "same<T>(a as T) { fortis_print(\"{a}\"); }
             main() { same(1); }",
            "`T` has no printed form",
        );
    }

    #[test]
    fn a_value_goes_into_an_optional_by_itself() {
        ok("main() { a as ~string = \"текст\";
            b as string = a.or(\"\"); }");
        fails_with(
            "main() { a as ~int = \"текст\"; }",
            "declared type `~i64`, but the value has type `string`",
        );
        ok("main() { a as ~i8 = 1; b as i8 = a.or(0); }");
        fails_with(
            "main() { a as ~i8 = 300; }",
            "300 does not fit in `i8`",
        );
        fails_with(
            "main() { n as int = 1; a as ~i8 = n; }",
            "declared type `~i8`, but the value has type `i64`",
        );
    }

    #[test]
    fn optionals_nest() {
        ok("main() { a as ~int = 1;
            b as ~(~int) = a; }");
        fails_with(
            "main() { a as ~int = 1; b as ~(~int) = a;
                    c as ~int = b; }",
            "`~(~i64)` may be absent where `~i64` is required",
        );
    }

    #[test]
    fn a_value_goes_into_an_optional_place_with_one_layer() {
        ok("const N as ~int = 1;
            struct P { x as ~int; }
            f(a as ~int) as ~int { return 2; }
            main() {
                a as mut ~i8 = -5;
                a = 7;
                b as ~int = f(3);
                p as P = P { x = 4 };
                nothing as List<int> = [];
                xs as List<~int> = [1, nothing.first(), 3];
            }");
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first(); b as ~(~int) = a; }");
    }

    #[test]
    fn two_layers_at_once_are_not_added() {
        fails_with(
            "main() { a as ~(~int) = 5; }",
            "`i64` does not go into `~(~i64)`: only one `~` layer",
        );
        fails_with(
            "f(a as ~(~int)) { } main() { f(1); }",
            "only one `~` layer is added",
        );
    }

    #[test]
    fn match_arms_get_no_layer_of_their_own() {
        fails_with(
            "main() { n as int = 1; none as ~int = 6;
                x as ~int = match n { 1 => 5, _ => none }; }",
            "arms give different types",
        );
        ok("main() { n as int = 1;
            x as ~int = match n { 1 => 5, _ => 6 };
            y as int = x.or(0); }");
    }

    #[test]
    fn a_double_tilde_is_not_a_type() {
        fails_with("main() { a as ~~int = 1; }", "need brackets");
        ok("main() { a as ~((int)) = 1; b as ~int = a; }");
    }

    #[test]
    fn a_chain_obeys_the_same_rules_as_a_pair() {
        fails_with(
            "main() { a as bool = false < true; }",
            "`<` does not order `bool`",
        );
        fails_with(
            "main() { a as bool = false < true < true; }",
            "does not order `bool`",
        );
    }

    #[test]
    fn equality_works_but_order_does_not() {
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first(); b as ~int = 1;
            fortis_print(\"{a == b}\"); }");
        fails_with(
            "main() { a_from as List<int> = []; a as ~int =
             a_from.first(); b as ~int = 1;
                    fortis_print(\"{a < b}\"); }",
            "`<` does not order `~i64`",
        );
        fails_with(
            "main() { fortis_print(\"{true < false}\"); }",
            "`<` does not order `bool`",
        );
    }
}

mod handling_tests {
    use super::{fails_with, ok};

    #[test]
    fn or_return_leaves_with_the_same_absence() {
        ok("empty() as ~string { return ~; }
            g(x as ~string) as ~int { s as string = x.or_return();
                return s.len(); }
            main() { n as int = g(empty()).or(0); }");
        fails_with(
            "g(x as ~int) { x.or_return(); } main() { }",
            "but the function returns nothing",
        );
        fails_with(
            "f(x as int) as ~int { return x.or_return(); } main() { }",
            "`.or_return()` handles a value that may be absent",
        );
    }

    #[test]
    fn then_gives_exactly_one_layer() {
        ok("half(n as int) as ~int { return n / 2; }
            main() { a as ~int = 8;
                b as ~int = a.then { |v| v + 1 };
                c as ~int = a.then { |v| half(v) };
                d as ~(~int) = c; }");
        fails_with(
            "main() { a as ~int = 8; b as ~(~int) = a.then { |v| 1 }; \
             c as int = a.then { |v| 1 }; }",
            "may be absent where `i64` is required",
        );
    }

    #[test]
    fn generic_substitution_keeps_the_nesting() {
        ok("keep<T>(v as T) as ~T { return v; }
            main() { a as ~int = 5; b as ~(~int) = keep(a); }");
        fails_with(
            "keep<T>(v as T) as ~T { return v; }
             main() { a as ~int = 5; b as ~int = keep(a); }",
            "may be absent where `~i64` is required",
        );
    }

    #[test]
    fn a_step_has_a_fixed_form() {
        fails_with(
            "main() { a as ~int = 1;
                b as ~int = a.then { |x, y| x }; }",
            "`.then` with two parameters follows `.with(...)`",
        );
        fails_with(
            "main() { a as ~int = 1; b as ~int = a.with(a); }",
            "`.with(...)` is followed by `.then { |a, b| ... }`",
        );
        fails_with(
            "main() { a as ~int = 1;
                b as int = a.or_else { |p, q| 0 }; }",
            "`.or_else` takes a block without parameters",
        );
        ok("main() { a as ~int = 1; b as ~int = 2;
            c as ~int = a.with(b).then { |x, y| x + y }; }");
    }

    #[test]
    fn steps_of_absence_ask_an_optional() {
        fails_with(
            "main() { a as int = 1; b as int = a.or(2); }",
            "`.or` handles a value that may be absent, but `i64` is \
             always there",
        );
        fails_with(
            "main() { xs as List<int> = [1]; ys as List<int> = \
             xs.found(); }",
            "`.found` collects values that may be absent",
        );
        ok("main() { a as ~int = 1; nothing as List<int> = [];
            xs as List<~int> = [a, nothing.first()];
            ys as List<int> = xs.found();
            zs as ~List<int> = xs.all(); }");
    }

    #[test]
    fn a_reason_is_shown_not_compared() {
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first();
            b as int = a.or_else { fortis_print(\"{~}\"); 0 }; }");
        fails_with(
            "main() { a_from as List<int> = []; a as ~int =
             a_from.first();
                b as int = a.or_else { |w| 0 }; }",
            "`.or_else` takes a block without parameters",
        );
        fails_with(
            "same<T>(a as T, b as T) as bool { return a == b; }
             main() {}",
            "`T` cannot be compared",
        );
        ok("same<T: equatable>(a as T, b as T) as bool {
                return a == b; }
            main() {}");
        ok("struct Box<T> { value as T; }
            same<T: equatable>(a as Box<T>, b as Box<T>) as bool {
                return a == b; }
            main() {}");
        ok("struct Tag<T> { n as int; }
            same<T>(a as Tag<T>, b as Tag<T>) as bool {
                return a == b; }
            main() {}");
    }

    #[test]
    fn or_stop_takes_a_string() {
        ok("main() { a as ~int = 1;
            b as int = a.or_stop(\"none\"); }");
        ok("main() { a as ~int = 1; m as string = \"x\";
            b as int = a.or_stop(m); }");
        ok("main() { a as ~int = 1; id as int = 7;
            b as int = a.or_stop(\"нет {id}: {~}\"); }");
        fails_with(
            "main() { a as ~int = 1; b as int = a.or_stop(5); }",
            "`.or_stop` takes a string, but this is `i64`",
        );
    }

    #[test]
    fn steps_belong_to_the_function_effects() {
        fails_with(
            "g(a as ~int) as int (fs) { return a.or_stop(\"x\"); }
             main() { }",
            "effect `panic` is not declared",
        );
        ok("g(a as ~int) as int (fs) { return a.or(1); } main() { }");
        fails_with(
            "g(a as ~int) as ~int (fs) {
                 return a.then { |v| fortis_print(\"{v}\"); v }; }
             main() { }",
            "effect `io` is not declared",
        );
    }

    #[test]
    fn arithmetic_questions_keep_the_width() {
        ok("main() { a as i8 = 1; b as ~i8 = a.add(100); }");
        fails_with(
            "main() { a as i8 = 1; b as ~i8 = a.add(200); }",
            "does not fit",
        );
        fails_with(
            "main() { a as f64 = 1.0; b as ~f64 = a.shl(1); }",
            "`.shl` applies only to integers",
        );
        fails_with(
            "main() { a as u8 = 5; b as ~u8 = a.neg(); }",
            "`.neg` does not apply to `u8`",
        );
        ok("f(a as int, b as int) as ~int (fs) { return a.div(b); }
            main() { }");
    }

    #[test]
    fn a_method_of_the_value_is_reached_through_then() {
        fails_with(
            "main() { a as ~string = \"x\"; n as int = a.len(); }",
            "`~string` may be absent: `len` belongs to its value",
        );
    }
}

mod step_hint_tests {
    use super::diagnostics;
    use fortis_diagnostics::codes;

    fn help(src: &str) -> Vec<String> {
        diagnostics(src)
            .into_iter()
            .find(|d| d.code == codes::E4006)
            .expect("E4006 reported")
            .help
    }

    #[test]
    fn a_step_on_a_named_fault_suggests_only_a_usable_way_out() {
        let channel = help(
            "struct Short { missing as int; }
             take() as Short ~ Short { return ~Short { missing = 1 }; }
             outer() as int ~ Short {
                 x as Short ~ Short = take();
                 return x::missing;
             }
             main() { }",
        );
        assert!(
            channel.iter().any(|h| h.contains("x?::missing")),
            "{channel:?}"
        );

        let local = help(
            "struct Short { missing as int; }
             take() as Short ~ Short { return ~Short { missing = 1 }; }
             main() {
                 x as Short ~ Short = take();
                 y as int = x::missing;
                 fortis_print(\"{y}\");
             }",
        );
        assert!(
            local.iter().any(|h| h.contains("match")
                && h.contains(".or(...)")
                && h.contains(".or_else")),
            "{local:?}"
        );
        assert!(
            !local.iter().any(|h| h.contains("x?::missing")),
            "{local:?}"
        );

        let incompatible = help(
            "struct Short { missing as int; }
             struct Other { n as int; }
             take() as Short ~ Short { return ~Short { missing = 1 }; }
             outer() as int ~ Other {
                 x as Short ~ Short = take();
                 return x::missing;
             }
             main() { }",
        );
        assert!(
            incompatible.iter().any(|h| h.contains("match")),
            "{incompatible:?}"
        );
        assert!(
            !incompatible.iter().any(|h| h.contains("x?::missing")),
            "{incompatible:?}"
        );
    }
}

mod data_tests {
    use super::{fails_with, ok};

    const POINT: &str = "struct Point { x as mut int; y as int; }
                         ";

    #[test]
    fn a_literal_names_every_field() {
        ok(&format!(
            "{POINT}main() {{ p as Point = Point {{ x = 1, y = 2 }};
                     fortis_print(\"{{p::x}}\"); }}"
        ));
        ok(&format!(
            "{POINT}main() {{ p as Point = Point {{ y = 2, x = 1 }};
                     fortis_print(\"{{p::y}}\"); }}"
        ));
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{ x = 1 }}; }}"
            ),
            "unnamed fields: y",
        );
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{
                             x = 1, y = 2, z = 3 }}; }}"
            ),
            "has no field `z`",
        );
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{
                             x = 1, x = 2, y = 3 }}; }}"
            ),
            "is named twice",
        );
    }

    #[test]
    fn a_field_keeps_its_type() {
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{
                             x = \"раз\", y = 2 }}; }}"
            ),
            "is assigned `string`",
        );
    }

    #[test]
    fn writing_a_field_needs_mut_twice() {
        ok(&format!(
            "{POINT}main() {{ p as mut Point = Point {{
                     x = 1, y = 2 }};
                     p::x = 9; fortis_print(\"{{p::x}}\"); }}"
        ));
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{
                             x = 1, y = 2 }};
                            p::x = 9; }}"
            ),
            "`p` cannot be written",
        );
        fails_with(
            &format!(
                "{POINT}main() {{
                             p as mut Point = Point {{ x = 1, y = 2 }};
                            p::y = 9; }}"
            ),
            "field `y` cannot be written",
        );
    }

    #[test]
    fn a_name_that_is_a_type_is_not_a_value() {
        fails_with(
            &format!("{POINT}main() {{ fortis_print(\"{{Point::x}}\"); }}"),
            "`Point` is a type, not a value",
        );
        fails_with(
            "main() { p as int = 1; fortis_print(\"{p::x}\"); }",
            "`i64` has no fields",
        );
    }

    #[test]
    fn a_type_name_is_taken_once() {
        fails_with(
            "struct A { x as int; }
                    entity A { x as int; }
                    main() { }",
            "is already declared",
        );
        fails_with(
            "struct A { x as int; x as int; }
                    main() { }",
            "is already declared",
        );
    }

    #[test]
    fn a_built_in_type_name_is_taken() {
        fails_with(
            "struct int { v as i64; }
                    main() { }",
            "`int` is a built-in type",
        );
        fails_with(
            "entity List { v as int; }
                    main() { }",
            "`List` is a built-in type",
        );
        fails_with(
            "enum string { a }
                    main() { }",
            "`string` is a built-in type",
        );
        ok("main() { string as int = 1; fortis_print(\"{string}\"); }");
    }

    #[test]
    fn a_field_may_hold_another_type() {
        ok("struct Inner { n as int; }
            struct Outer { inner as Inner; }
            main() { o as Outer = Outer { inner = Inner { n = 1 } };
                     fortis_print(\"{o::inner::n}\"); }");
    }

    #[test]
    fn a_path_asks_permission_at_every_step() {
        const NEST: &str = "struct Inner { n as mut int; }
                            struct Outer { inner as mut Inner; }
                            ";
        ok(&format!(
            "{NEST}main() {{ o as mut Outer = Outer {{
                     inner = Inner {{ n = 1 }} }};
                     o::inner::n = 9; fortis_print(\"{{o::inner::n}}\"); }}"
        ));
        fails_with(
            "struct Inner { n as int; }
                    struct Outer { inner as mut Inner; }
                    main() { o as mut Outer = Outer { inner = Inner {
                    n = 1 } };
                             o::inner::n = 9; }",
            "field `n` cannot be written",
        );
        fails_with(
            "struct Inner { n as mut int; }
                    struct Outer { inner as Inner; }
                    main() { o as mut Outer = Outer { inner = Inner {
                    n = 1 } };
                             o::inner::n = 9; }",
            "field `inner` cannot be written",
        );
        fails_with(
            &format!(
                "{NEST}main() {{ o as mut Outer = Outer {{
                             inner = Inner {{ n = 1 }} }};
                            o::inner::missing = 9; }}"
            ),
            "has no field",
        );
    }

    #[test]
    fn a_type_does_not_lie_in_itself() {
        let ring = "lies in itself by value";
        fails_with("struct Node { next as Node; } main() { }", ring);
        fails_with(
            "struct A { b as B; } struct B { a as A; } main() { }",
            ring,
        );
        fails_with(
            "struct Box<T> { v as T; } struct Node { b as Box<Node>; }
             main() { }",
            ring,
        );
        fails_with("struct Node { next as ~Node; } main() { }", ring);
        ok("entity Node { next as ~Node; } main() { }");
        ok("struct Tree { kids as List<Tree>; } main() { }");
        ok("entity Item { next as ~Item; }
            struct Link { to as Item; } main() { }");
    }

    #[test]
    fn a_field_default_does_not_build_itself() {
        let ring = "builds itself again";
        fails_with(
            "entity Node { next as ~Node = Node {}; } main() { }",
            ring,
        );
        fails_with(
            "entity A { next as ~B = B {}; }
             entity B { next as ~A = A {}; } main() { }",
            ring,
        );
        fails_with(
            "entity Node { next as ~Node = match false {
                 true => Node {}, false => Node { next~ } }; }
             main() { }",
            ring,
        );
        // Building an `entity` takes a heap block.
        fails_with(
            "entity Node { next as ~Node = Node { next~ };
                tag as string = \"x\"; }
             main() { n as Node = Node {}; fortis_print(\"{n::tag}\"); }",
            "the default of field `next` allocates",
        );
        fails_with(
            "entity Node<T> { value as ~T; next as ~Node<T> =
                Node { value~, next~ }; }
             main() { }",
            "the default of field `next` allocates",
        );
        ok("struct Point { x as int = 1; }
            struct Shape { at as ~Point = Point {}; }
            main() { s as Shape = Shape {};
                n as int = s::at.then { |p| p::x }.or(0); fortis_print(\"{n}\"); }");
    }
}

mod method_tests {
    use super::{errors, fails_with, ok};

    const USER: &str = "entity User {
                            id as int;
                            name as mut string;
                            points as mut int = 0;
                            make(id as int, name as string) as State {
                                State { id = id, name = name } }
                            mut state.rename(name as string) {
                            state::name = name; }
                            state.shown() as string {
                                return state::name.copy(); } }
                        ";

    #[test]
    fn a_parameter_named_twice_is_refused() {
        fails_with(
            "f(x as int, x as string) as string { return x; }
             main() { fortis_print(\"{f(1, \"да\")}\"); }",
            "is named twice",
        );
        fails_with(
            "entity B { state.f(x as int, x as int) as int { return x; } }
             main() { b as B = B {}; fortis_print(\"{b.f(1, 2)}\"); }",
            "is named twice",
        );
    }

    #[test]
    fn an_unknown_type_in_a_method_signature_is_refused() {
        fails_with(
            "entity B { x as int = 0; state.f() as Missing {} }
             main() { b as B = B {}; b.f(); }",
            "unknown type",
        );
        fails_with(
            "entity B { x as int = 0; state.f(y as Missing) {} }
             main() { b as B = B {}; }",
            "unknown type",
        );
    }

    #[test]
    fn a_method_answer_may_be_absent() {
        fails_with(
            "entity B { n as int = 1; state.get() as ~int { nothing as
             List<int> = []; return nothing.first(); } }
             main() { b as B = B {}; n as int = b.get(); }",
            "may be absent where `i64` is required",
        );
        ok("entity B { n as int = 1; state.get() as ~int { nothing as
            List<int> = []; return nothing.first(); } }
            main() {
                b as B = B {};
                n as int = b.get().or(0);
                fortis_print(\"{n}\");
            }");
    }

    #[test]
    fn an_inexact_key_is_refused() {
        fails_with(
            "main() { m as mut Map<float, int> = Map(); }",
            "cannot be a map key",
        );
        fails_with(
            "main() { m as mut Map<List<float>, int> = Map(); }",
            "cannot be a map key",
        );
        fails_with(
            "test t { m as mut Map<float, int> = Map(); }
             main() { }",
            "cannot be a map key",
        );
        fails_with(
            "struct Box<T> { value as mut T; }
             main() {
                 item as mut Box<Map<float, int>> = Box {
                     value = Map()
                 };
             }",
            "cannot be a map key",
        );
        fails_with(
            "struct Box<T> { value as mut T; }
             struct DoubleBox<T> { outer as Box<T>; }
             main() {
                 item as DoubleBox<Map<float, int>> = DoubleBox {
                     outer = Box { value = Map() }
                 };
             }",
            "cannot be a map key",
        );
        fails_with(
            "struct Box<T> { value as mut T; }
             main() {
                 item as Box<Box<Map<float, int>>> = Box {
                     value = Box { value = Map() }
                 };
             }",
            "cannot be a map key",
        );
        fails_with(
            "struct Box<T> { value as mut T; }
             main() {
                 m as mut Map<Box<float>, int> = Map();
             }",
            "cannot be a map key",
        );
        ok(
            "struct Box<T> { value as mut T; }
             struct DoubleBox<T> { outer as Box<T>; }
             make<T>(v as T) as Box<T> {
                 return Box { value = v };
             }
             main() {
                 a as mut Box<Map<int, int>> = Box {
                     value = Map()
                 };
                 b as DoubleBox<Map<int, int>> = DoubleBox {
                     outer = Box { value = Map() }
                 };
                 c as mut Map<Box<int>, int> = Map();
                 e as mut Box<Map<decimal, int>> = Box {
                     value = Map()
                 };
                 d as Box<int> = make(3);
             }",
        );
        ok("entity K { n as int; }
            main() {
                m as mut Map<List<int>, int> = Map();
                m[[1]] = 3;
                o as mut Map<K, int> = Map();
                k as K = K { n = 1 };
                o[K { n = 1 }] = 4;
                fortis_print(\"{m[[1]]} {o[k]}\");
            }");
        ok("struct P { x as int; y as int; }
            main() {
                m as mut Map<P, int> = Map();
                m[P { x = 1, y = 2 }] = 7;
                fortis_print(\"{m.len()}\");
            }");
    }

    #[test]
    fn a_constructor_builds_and_a_method_reads() {
        ok(&format!(
            "{USER}main() {{ u as User = User(1, \"а\");
                     fortis_print(\"{{u.shown()}}\"); }}"
        ));
    }

    #[test]
    fn the_constructor_privilege_covers_its_own_receiver_only() {
        fails_with(
            "entity Box { n as int; }
             entity Maker {
                 tag as int = 0;
                 make(b as Box) as State {
                     other as mut Box = b;
                     other::n = 9;
                     State { }
                 }
             }
             main() {
                 b as Box = Box { n = 1 };
                 Maker(b)~;
                 fortis_print(\"{b::n}\");
             }",
            "field `n` cannot be written: declared without `mut`",
        );
    }

    #[test]
    fn a_constructor_fills_every_field() {
        fails_with(
            "entity Box { n as int; make() as State { State { } } }
             main() { b as Box = Box(); fortis_print(\"{b::n}\"); }",
            "unnamed fields: n",
        );
        ok("entity Box { n as int = 0; make() as State { State { } } }
            main() { b as Box = Box(); fortis_print(\"{b::n}\"); }");
    }

    #[test]
    fn a_default_is_checked_like_any_expression() {
        fails_with(
            "struct Box { n as int = \"нет \"; }
             main() { b as Box = Box {}; fortis_print(\"{b::n}\"); }",
            "field `n` is declared `i64`, but the default is `string`",
        );
        assert_eq!(
            super::errors(
                "probe() as ~int { return ~; }
                 struct S { x as int = probe().or_return(); }
                 main() { s as S = S {}; fortis_print(\"{s::x}\"); }"
            ),
            ["a field default cannot leave with `.or_return()`"]
        );
        ok("probe() as ~int { return ~; }
            struct S { x as int = probe().or(7); }
            main() { s as S = S {}; fortis_print(\"{s::x}\"); }");
    }

    #[test]
    fn a_method_returns_on_every_path() {
        fails_with(
            "entity Box { n as int = 1; state.get() as int {} }
             main() { b as Box = Box {}; fortis_print(\"{b.get()}\"); }",
            "method `get` does not return a value on every path",
        );
        fails_with(
            "entity Box {
                 n as int = 1;
                 state.get(f as bool) as int { if f { return 1; } }
             }
             main() { b as Box = Box {}; fortis_print(\"{b.get(true)}\"); }",
            "method `get` does not return a value on every path",
        );
    }

    #[test]
    fn a_field_without_mut_is_filled_in_make_only() {
        fails_with(
            &format!(
                "{USER}main() {{ u as mut User = User(1, \"а\");
                            u::id = 2; }}"
            ),
            "field `id` cannot be written",
        );
    }

    #[test]
    fn a_writing_method_needs_a_mut_receiver() {
        ok(&format!(
            "{USER}main() {{ u as mut User = User(1, \"а\");
                     u.rename(\"б\"); fortis_print(\"{{u.shown()}}\"); }}"
        ));
        fails_with(
            &format!(
                "{USER}main() {{ u as User = User(1, \"а\");
                            u.rename(\"б\"); }}"
            ),
            "`rename` changes its receiver, but `u` is declared \
             without `mut`",
        );
        fails_with(
            &format!(
                "{USER}
                 make_u() as User {{ return User(1, \"а\"); }}
                 main() {{ make_u().rename(\"б\"); }}"
            ),
            "`rename` changes its receiver, but a call result \
             has no cell",
        );
    }

    #[test]
    fn a_type_with_a_constructor_is_not_built_by_a_literal() {
        fails_with(
            &format!(
                "{USER}main() {{ u as User = User {{
                             id = 1, name = \"а\" }}; }}"
            ),
            "`User` has a constructor: it is not built with a literal",
        );
    }

    #[test]
    fn a_default_may_be_left_out() {
        ok("struct Point { x as int; y as int = 0; }
            main() { p as Point = Point { x = 1 }; fortis_print(\"{p::y}\");
            }");
        fails_with(
            "struct Point { x as int; y as int = 0; }
                    main() { p as Point = Point { y = 1 }; }",
            "unnamed fields: x",
        );
    }

    #[test]
    fn a_value_has_no_writing_methods() {
        let src = "struct Point { x as mut int;
                                   mut state.move() { state::x = 1; } }
                    main() { }";
        fails_with(
            src,
            "method `move` is marked `mut`, but `Point` is a value",
        );
        let notes: Vec<String> = super::diagnostics(src)
            .into_iter()
            .flat_map(|d| d.notes)
            .collect();
        assert!(
            notes.iter().any(|n| n.contains("only reads it")),
            "{notes:?}"
        );
        assert!(
            notes.iter().all(|n| !n.contains("copy")),
            "{notes:?}"
        );
    }

    #[test]
    fn a_ring_is_not_copied_even_by_parts() {
        const NODE: &str = "struct Node { n as int; next as List<Node>; }
            enum Chain { end, link(n as int, next as List<Chain>) }";
        for (body, said) in [
            (
                "a as Node = Node { n = 1, next = [] };
                 b as Node = a.copy();",
                "`Node` holds a `Node` inside",
            ),
            (
                "a as Chain = Chain::end; b as Chain = a.copy();",
                "`Chain` holds a `Chain` inside",
            ),
            (
                "a as List<Node> = []; b as List<Node> = a.copy();",
                "`List<Node>` holds `Node`, and `Node` holds",
            ),
        ] {
            let src = format!("{NODE} main() {{ {body} }}");
            fails_with(&src, said);
            let help: Vec<String> = super::diagnostics(&src)
                .into_iter()
                .flat_map(|d| d.help)
                .collect();
            assert!(
                help.iter().all(|h| !h.contains("strings")),
                "{help:?}"
            );
        }
        ok(&format!(
            "{NODE} main() {{
                 a as Node = Node {{ n = 1, next = [] }};
                 view as Ref<Node> = a.ref();
                 b as Node = Node {{ n = view::n, next = [] }};
                 fortis_print(\"{{b::n}}\");
             }}"
        ));
    }

    #[test]
    fn a_method_does_not_take_a_field_name() {
        fails_with(
            "struct P { x as int; state.x() as int { return state::x; } }
                    main() { }",
            "`P` has a field `x`",
        );
        ok("struct P { x as int; }
            struct Q { y as int; state.x() as int { return state::y; } }
            main() { }");
    }

    #[test]
    fn an_unknown_method_is_named_as_such() {
        fails_with(
            &format!(
                "{USER}main() {{
                             u as User = User(1, \"а\"); u.missing();
                             }}"
            ),
            "`User` has no method `missing`",
        );
        fails_with(
            "main() { a as int = 1; a.shown(); }",
            "`i64` has no method `shown`",
        );
    }

    #[test]
    fn a_reference_behind_a_type_argument_does_not_cross_either() {
        fails_with(
            "entity Shared { n as mut int; }
             struct Box<T> { x as T; }

             cell C {
                 k as mut int = 0;

                 make() as State {
                     State { k = 0 }
                 }

                 mut state.take(b as Box<Shared>) {
                     state::k = 1;
                 }
             }

             main() {
                 c as Cell<C> = create C();
                 b as Box<Shared> =
                     Box { x = Shared { n = 1 } };
                 c.post().take(b);
                 c.post().take(b);
                 c.drain();
             }",
            "value was moved; name still needed",
        );
        ok("entity Shared { n as mut int; }
            struct Box<T> { x as T; }

            cell C {
                k as mut int = 0;

                make() as State {
                    State { k = 0 }
                }

                mut state.take(b as Box<Shared>) {
                    state::k = 1;
                }
            }

            main() {
                c as Cell<C> = create C();
                b as Box<Shared> = Box { x = Shared { n = 1 } };
                c.post().take(b);
                c.drain();
            }");
    }

    #[test]
    fn a_list_shares_memory_and_does_not_cross() {
        fails_with(
            "cell C {
                 n as mut int = 0;

                 make() as State {
                     State { n = 0 }
                 }

                 mut state.take(items as List<int>) {
                     state::n = items.len();
                 }
             }

             main() {
                 c as Cell<C> = create C();
                 items as List<int> = [1, 2];
                 c.post().take(items);
                 c.post().take(items);
                 c.drain();
             }",
            "value was moved; name still needed",
        );
    }

    #[test]
    fn a_name_that_someone_else_holds_does_not_move() {
        let cell = "entity Shared { n as mut int;
                 make(n as int) as State { State { n = n } } }
             struct Holder { s as Shared; }
             cell C {
                 k as mut int = 0;
                 make() as State { State { k = 0 } }
                 mut state.take(s as Shared) { state::k = s::n; }
                 mut state.keep(h as Holder) { state::k = h::s::n; }
             }";
        for (body, said) in [
            (
                "main() {
                     c as Cell<C> = create C();
                     t as mut Shared = Shared(1);
                     s as Shared = t;
                     c.post().take(s);
                     t::n = 99;
                     c.drain();
                 }",
                "value was moved; name still needed",
            ),
            (
                "pass_on(t as Shared, c as Addr<C>) {
                     c.post().take(t);
                 }
                 main() {
                     c as Cell<C> = create C();
                     t as mut Shared = Shared(1);
                     pass_on(t, &c);
                     t::n = 99;
                     c.drain();
                 }",
                "value was moved; name still needed",
            ),
            (
                "main() {
                     c as Cell<C> = create C();
                     s as mut Shared = Shared(1);
                     h as Holder = Holder { s = s };
                     c.post().keep(h);
                     s::n = 77;
                     c.drain();
                 }",
                "value was moved; name still needed",
            ),
        ] {
            assert_eq!(
                super::errors(&format!("{cell} {body}")),
                [said],
                "{body}"
            );
        }
        ok(&format!(
            "{cell}
             main() {{
                 c as Cell<C> = create C();
                 h as Holder = Holder {{ s = Shared(1) }};
                 c.post().keep(h);
                 s as Shared = Shared(2);
                 c.post().take(s);
                 c.drain();
             }}"
        ));
    }

    #[test]
    fn a_cell_handle_crosses_freely() {
        ok("cell Other {
                k as mut int = 0;

                make() as State {
                    State { k = 0 }
                }
            }

            cell C {
                n as mut int = 0;

                make() as State {
                    State { n = 0 }
                }

                mut state.take(o as Addr<Other>) {
                    state::n = 1;
                }
            }

            main() {
                c as Cell<C> = create C();
                c.drain();
            }");
    }

    #[test]
    fn a_leaving_constructor_builds_an_optional() {
        fails_with(
            "entity User {
                 name as string;
                 make(name as string) as ~State {
                     n as ~string = name;
                     checked as ~string = n.when { |v| v != \"\" };
                     State { name = checked.or_return() }
                 }
             }
             main() { u as User = User(\"\"); fortis_print(\"{u::name}\"); }",
            "may be absent where `User` is required",
        );
        ok("entity User {
                name as string;
                make(name as string) as ~State {
                    n as ~string = name;
                    checked as ~string = n.when { |v| v != \"\" };
                    State { name = checked.or_return() }
                }
            }
            main() {
                shown as string =
                    User(\"\").then { |u| u::name }.or(\"безымянный\");
                fortis_print(\"{shown}\");
            }");
    }

    #[test]
    fn a_constructor_without_failures_is_unchanged() {
        ok("entity Point {
                x as int;
                make(x as int) as State { State { x = x } }
            }
            main() { p as Point = Point(1); fortis_print(\"{p::x}\"); }");
    }

    #[test]
    fn through_an_empty_value() {
        const NODE: &str = "entity N {
                                v as int;
                                next as mut ~N;
                                state.ping() as int { return 1; }
                            }";
        ok(&format!(
            "{NODE}
             none() as ~N {{ return ~; }}
             read(p as ~N) as ~int {{ return p?::v; }}
             read_next(p as ~N) as ~int {{
                 return p?::next?::v;
             }}
             ping(p as ~N) as ~int {{ return p?.ping(); }}
             main() {{ }}"
        ));
        fails_with(
            &format!(
                "{NODE} main() {{ p as N = N {{ v = 1, next~ }};
                         fortis_print(\"{{p?::v}}\"); }}"
            ),
            "`?` handles a value that may be absent, but `N` is \
             always there",
        );
        fails_with(
            &format!(
                "none() as ~N {{ return ~; }}
                 {NODE} main() {{ p as ~N = none();
                         p?.ping(); }}"
            ),
            "`?` leaves with a fault, but the function returns nothing",
        );
    }

    #[test]
    fn a_method_through_a_question_mark_takes_the_result() {
        let e = errors(
            "entity N { v as int; state.touch() as int { return 1; } }
             read(p as ~N) as ~int { return p?.touch(); }
             main() { }",
        );
        assert!(e.is_empty(), "{e:?}");
    }

    #[test]
    fn a_ring_is_not_copied_by_one_word() {
        for ring in [
            "struct Node { v as int; next as List<Node>; }
             main() { a as Node = Node { v = 1, next = [] };
                      b as Node = a.copy(); }",
            "enum E { x(n as List<E>), y }
             main() { a as E = E::y; b as E = a.copy(); }",
        ] {
            fails_with(ring, "one word would copy every link");
        }
        ok("struct P { x as int; y as ~int; }
            main() { a as P = P { x = 1, y~ };
                     b as P = a.copy(); fortis_print(\"{b::x}\"); }");
    }
}

mod variant_tests {
    use super::{fails_with, ok};

    const ANSWER: &str = "enum Answer { yes, no, later(days as int) }
                          ";

    #[test]
    fn a_variant_with_data_is_built_by_naming_its_fields() {
        ok(&format!(
            "{ANSWER}main() {{ a as Answer = \
             Answer::later {{ days = 3 }};
                     fortis_print(\"{{a}}\"); }}"
        ));
        fails_with(
            &format!(
                "{ANSWER}main() {{ a as Answer = \
                 Answer::later {{ }}; }}"
            ),
            "fields not named: days",
        );
        fails_with(
            &format!(
                "{ANSWER}main() {{
                             a as Answer = \
                             Answer::later {{ missing = 3 }};
                             }}"
            ),
            "has no field",
        );
        fails_with(
            &format!(
                "{ANSWER}main() {{
                             a as Answer = \
                             Answer::later {{ days = \"x\" }};
                             }}"
            ),
            "is assigned `string`",
        );
    }

    #[test]
    fn a_variant_is_named_with_a_path_not_a_dot() {
        fails_with(
            &format!("{ANSWER}main() {{ a as Answer = Answer.yes; }}"),
            "a field is read with `::`",
        );
        ok("struct P { x as int; }
             main() { p as P = P { x = 1 }; n as int = p::x; fortis_print(\"{n}\"); }");
    }

    #[test]
    fn a_variant_with_data_has_no_bare_name() {
        fails_with(
            &format!(
                "{ANSWER}main() {{ a as Answer = Answer::later; }}"
            ),
            "variant `later` needs data",
        );
        ok(&format!(
            "{ANSWER}main() {{ a as Answer = Answer::yes;
                     fortis_print(\"{{a}}\"); }}"
        ));
    }

    #[test]
    fn a_pattern_extracts_by_field_name() {
        ok(&format!(
            "{ANSWER}main() {{ a as Answer = \
             Answer::later {{ days = 3 }};
                     s as string = match a {{
                         Answer::yes => \"да\",
                         Answer::no => \"нет\",
                         Answer::later(days) => \"через {{days}}\",
                     }};
                     fortis_print(\"{{s}}\"); }}"
        ));
        fails_with(
            &format!(
                "{ANSWER}main() {{
                             a as Answer = Answer::yes;
                            s as string = match a {{
                                Answer::yes => \"да\", Answer::no =>
                                \"нет\",
                                Answer::later(d) => \"поздно\", }};
                            fortis_print(\"{{s}}\"); }}"
            ),
            "`later` has field `days` here",
        );
    }

    #[test]
    fn an_enum_is_exhaustive_without_a_wildcard() {
        fails_with(
            &format!(
                "{ANSWER}main() {{ a as Answer = Answer::yes;
                            s as string = match a {{
                                Answer::yes => \"да\",
                                Answer::later(days) => \"поздно\", }};
                            fortis_print(\"{{s}}\"); }}"
            ),
            "the match is incomplete: not covered no",
        );
        ok(&format!(
            "{ANSWER}main() {{ a as Answer = Answer::yes;
                     s as string = match a {{
                     Answer::yes => \"да\", _ => \"иначе\", }};
                     fortis_print(\"{{s}}\"); }}"
        ));
    }

    #[test]
    fn a_variant_does_not_hold_its_enum_by_value() {
        let ring = "lies in itself by value";
        fails_with("enum E { x(n as E), y } main() { }", ring);
        fails_with(
            "enum E { x(s as S), y } struct S { e as E; } main() { }",
            ring,
        );
        fails_with("enum E { x(n as ~E), y } main() { }", ring);
        ok("enum E { x(n as List<E>), y } main() { }");
    }
}

mod list_tests {
    use super::{fails_with, ok};

    #[test]
    fn a_list_holds_one_type() {
        ok("main() { a as List<int> = [1, 2, 3]; fortis_print(\"{a.len()}\");
            }");
        ok("main() { a as List<string> = [\"раз\", \"два\"];
            fortis_print(\"{a.len()}\"); }");
        fails_with(
            "main() { a as List<int> = [1, \"два\"]; }",
            "list holds `i64`, but this is `string`",
        );
    }

    #[test]
    fn an_empty_list_takes_its_type_from_the_declaration() {
        ok("main() { a as List<int> = []; fortis_print(\"{a.len()}\"); }");
        fails_with(
            "main() { fortis_print(\"{[]}\"); }",
            "an empty list has nowhere to take its type from",
        );
    }

    #[test]
    fn a_string_knows_its_length_in_characters() {
        ok("main() { s as string = \"привет\";
                     fortis_print(\"{s.len()}\"); }");
        fails_with(
            "main() { s as string = \"да\"; fortis_print(\"{s.upper()}\"); }",
            "`string` has no method `upper`",
        );
    }

    #[test]
    fn a_list_type_carries_its_content() {
        fails_with(
            "main() { a as List<int> = [1]; b as List<string> = a; }",
            "declared type `List<string>`, but the value has type \
             `List<i64>`",
        );
        ok("main() { a as List<List<int>> = [[1, 2], [3]];
            fortis_print(\"{a.len()}\"); }");
    }

    #[test]
    fn growing_a_list_needs_mut() {
        ok("main() { a as mut List<int> = []; a.push(1);
            fortis_print(\"{a.len()}\"); }");
        fails_with(
            "main() { a as List<int> = []; a.push(1); }",
            "`push` changes the list, but it is declared without \
             `mut`",
        );
        fails_with(
            "main() { a as mut List<int> = []; a.push(\"раз\"); }",
            "argument of type `string`, but `i64` is needed",
        );
    }

    #[test]
    fn a_list_has_only_the_methods_it_has() {
        fails_with(
            "main() { a as List<int> = [1]; fortis_print(\"{a.shuffle()}\");
             }",
            "list has no method `shuffle`",
        );
    }

    #[test]
    fn pop_asks_for_a_mutable_list_of_its_own() {
        fails_with(
            "main() { a as List<int> = [1]; p as ~int = a.pop(); }",
            "`pop` changes the list",
        );
        fails_with(
            "main() { a as mut List<int> = [1];
             v as Ref<List<int>> = a.ref(); p as ~int = v.pop(); }",
            "stays with its owner",
        );
        fails_with(
            "main() { a as mut List<int> = [1, 2];
             for x in a { p as ~int = a.pop(); fortis_print(\"{x}\"); } }",
            "is walked: its length does not change",
        );
        ok("main() { a as mut List<int> = [1, 2];
             p as ~int = a.pop(); fortis_print(\"{p.or(0)}\"); }");
    }

    #[test]
    fn a_copy_is_written_out() {
        ok("main() { a as mut List<int> = [1];
                     b as mut List<int> = a.copy();
                     b.push(2);
                     fortis_print(\"{a} {b}\"); }");
        ok("main() { a as List<int> = [1]; b as List<int> = a.copy();
                     fortis_print(\"{b}\"); }");
    }

    #[test]
    fn collecting_copies_like_copy() {
        ok("main() { nothing as List<int> = [];
                     a as List<~int> = [1, nothing.first()];
                     fortis_print(\"{a.found()} {a.all().or([])}\"); }");
        for step in ["found()", "all().or([])"] {
            fails_with(
                &format!(
                    "main() {{ a as List<~List<int>> = [[1]];
                     b as List<List<int>> = a.{step}; }}"
                ),
                "holds storage of its own",
            );
        }
        fails_with(
            "main() { a as List<~string> = [\"раз\"];
                     b as List<string> = a.found(); }",
            "holds storage of its own",
        );
    }

    #[test]
    fn a_list_is_walked_like_a_range() {
        ok("main() { a as List<int> = [1, 2];
                     for n in a { fortis_print(\"{n}\"); } }");
        fails_with(
            "main() { a as List<string> = [\"раз\"];
                             for s in a { n as int = s; } }",
            "declared type `i64`, but the value has type `string`",
        );
    }
}

mod ref_tests {
    use super::{diagnostics, fails_with, ok};

    const RECT: &str = "struct Rect {
            width as mut int;
            height as int;
        }
        area(r as Ref<Rect>) as int { return r::width * r::height; }
        grow(r as MutRef<Rect>) { r::width = r::width + 1; }
        ";

    fn rect_program(body: &str) -> String {
        [RECT, body].concat()
    }

    #[test]
    fn a_reference_reads_and_changes_the_place() {
        ok(&rect_program(
            "main() {
                 f as mut Rect = Rect { width = 2, height = 3 };
                 view as Ref<Rect> = f.ref();
                 fortis_print(\"{area(view)}\");
                 edit as MutRef<Rect> = f.mut_ref();
                 grow(edit);
             }",
        ));
    }

    #[test]
    fn a_reference_is_made_only_in_a_declaration() {
        fails_with(
            &rect_program(
                "main() {
                     f as Rect = Rect { width = 2, height = 3 };
                     fortis_print(\"{area(f.ref())}\");
                 }",
            ),
            "a reference is made only in a declaration",
        );
        let said = diagnostics(
            "main() {
                 m as mut Map<int, int> = Map();
                 fortis_print(\"{f(m.mut_ref())}\");
             }
             f(v as MutRef<Map<int, int>>) as int { return v.len(); }",
        );
        let d = said
            .iter()
            .find(|d| d.code == fortis_diagnostics::codes::E5017)
            .expect("E5017");
        assert!(
            d.help.iter().any(|h| {
                h.contains("view as MutRef<T> = place.mut_ref();")
            }),
            "{:?}",
            d.help
        );
        ok("main() {
                m as mut Map<int, int> = Map();
                view as MutRef<Map<int, int>> = m.mut_ref();
                fortis_print(\"{f(view)}\");
            }
            f(v as MutRef<Map<int, int>>) as int { return v.len(); }");
    }

    #[test]
    fn a_reference_is_not_kept() {
        ok(&rect_program(
            "struct Holder { view as Ref<Rect>; } main() {}",
        ));
        fails_with(
            &rect_program(
                "first(v as Ref<Rect>) as Ref<Rect> { return v; }
                 main() {}",
            ),
            "a reference does not leave its block",
        );
        fails_with(
            &rect_program(
                "main() {
                     f as Rect = Rect { width = 2, height = 3 };
                     views as List<Ref<Rect>> = [];
                 }",
            ),
            "a reference does not leave its block",
        );
        fails_with(
            &rect_program(
                "same<T>(v as T) as T { return v; }
                 main() {
                     f as Rect = Rect { width = 2, height = 3 };
                     view as Ref<Rect> = f.ref();
                     fortis_print(\"{same(view)::width}\");
                 }",
            ),
            "a reference does not go into `T`",
        );
    }

    #[test]
    fn a_reference_field_is_not_written() {
        fails_with(
            "struct ViewErr { text as mut Ref<string>; }
             f(line as Ref<string>) as int ~ ViewErr {
                 r as int ~ ViewErr = ~ViewErr { text = line };
                 return match r {
                     v as int => v,
                     ~e as ViewErr => { e::text = line; 0 },
                 };
             }
             main() {}",
            "cannot be written",
        );
    }

    #[test]
    fn a_reference_is_made_to_what_is_given_away() {
        fails_with(
            &rect_program(
                "main() { n as int = 1; view as Ref<int> = n.ref(); }",
            ),
            "`i64` is copied by reading",
        );
    }

    #[test]
    fn a_ref_only_reads() {
        fails_with(
            &rect_program(
                "main() {
                     f as mut Rect = Rect { width = 2, height = 3 };
                     view as Ref<Rect> = f.ref();
                     view::width = 5;
                 }",
            ),
            "a `Ref` only reads",
        );
        fails_with(
            &rect_program(
                "main() {
                     f as Rect = Rect { width = 2, height = 3 };
                     edit as MutRef<Rect> = f.mut_ref();
                 }",
            ),
            "but `f` is declared without `mut`",
        );
    }

    #[test]
    fn a_walk_through_a_reference_gives_references() {
        ok(&rect_program(
            "main() {
                 one as Rect = Rect { width = 1, height = 1 };
                 fs as mut List<Rect> = [one];
                 all as MutRef<List<Rect>> = fs.mut_ref();
                 for f in all {
                     grow(f);
                 }
             }",
        ));
    }

    #[test]
    fn a_step_and_a_match_look_through_a_reference() {
        ok(&rect_program(
            "enum Shape { box(frame as Rect), dot, }
             main() {
                 found as mut ~Rect = Rect { width = 2, height = 3 };
                 edit as MutRef<~Rect> = found.mut_ref();
                 edit.then { |r|
                     grow(r);
                 }~;
                 s as Shape = Shape::dot;
                 look as Ref<Shape> = s.ref();
                 w as int = match look {
                     Shape::box(frame) => area(frame),
                     Shape::dot => 0,
                 };
             }",
        ));
    }

    #[test]
    fn a_map_is_walked_through_a_reference() {
        ok("main() {
                m as mut Map<string, int> = Map();
                m.put(\"a\", 1);
                best as mut string = \"\";
                view as Ref<Map<string, int>> = m.ref();
                for key in view {
                    if key == \"a\" && view.get(key).or(0) > 0 {
                        best = key.copy();
                    }
                    if view.has(key) {
                        if \"a\" <= key < \"z\" {
                            fortis_print(\"{view[key]}\");
                        }
                    }
                }
                fortis_print(\"{best}\");
            }");
        fails_with(
            "main() {
                 m as mut Map<string, int> = Map();
                 view as Ref<Map<string, int>> = m.ref();
                 other as mut Map<string, int> = Map();
                 for key in view {
                     other[key] = 1;
                 }
             }",
            "the key here is `string`, but this is `Ref<string>`",
        );
        fails_with(
            "main() {
                 m as Map<string, int> = Map();
                 for key in m {
                     fortis_print(\"{key}\");
                 }
             }",
            "a range or a list can be walked",
        );
        fails_with(
            "main() {
                 m as Map<string, int> = Map();
                 fortis_print(\"{m.keys()}\");
             }",
            "`keys` would copy every `string` key",
        );
    }

    #[test]
    fn a_taking_step_does_not_go_behind_a_reference() {
        for step in ["view?::width", "view.or_return()::width"] {
            let src = format!(
                "{RECT} pick(f as ~Rect) as ~int {{
                     view as Ref<~Rect> = f.ref();
                     return {step};
                 }}
                 main() {{ }}"
            );
            fails_with(
                &src,
                "what is behind `view` stays with its owner",
            );
            let help: Vec<String> = super::diagnostics(&src)
                .into_iter()
                .flat_map(|d| d.help)
                .collect();
            assert!(
                help.iter().any(|h| h.contains("`view.copy()`")),
                "{help:?}"
            );
        }
        for step in ["view?::width", "view.or_return()::width"] {
            let src = format!(
                "{RECT} pick(f as mut ~Rect) as ~int {{
                     view as MutRef<~Rect> = f.mut_ref();
                     return {step};
                 }}
                 main() {{ }}"
            );
            fails_with(
                &src,
                "what is behind `view` stays with its owner",
            );
        }
        let src = "struct Bag { items as List<int>; }
            pick(f as ~Bag) as ~int {
                view as Ref<~Bag> = f.ref();
                n as int = view.or_return()::items.len();
                return n;
            }
            main() { }";
        let help: Vec<String> = super::diagnostics(src)
            .into_iter()
            .flat_map(|d| d.help)
            .collect();
        assert!(
            help.iter().any(|h| h.contains("`view.then")),
            "{help:?}"
        );
        ok(&rect_program(
            "pick(f as ~Rect) as ~int {
                 view as Ref<~Rect> = f.ref();
                 return view.copy()?::width;
             }
             main() { }",
        ));
    }

    #[test]
    fn a_step_does_not_give_the_reference_out() {
        fails_with(
            &rect_program(
                "main() {
                     found as ~Rect = Rect { width = 2, height = 3 };
                     view as Ref<~Rect> = found.ref();
                     view.then { |r| r }~;
                 }",
            ),
            "a reference does not leave its block",
        );
    }
}

mod index_tests {
    use super::{fails_with, ok};

    #[test]
    fn a_place_reads_and_writes() {
        ok("main() { nums as mut List<int> = [10, 20];
                     nums[1] = 25;
                     nums[0] = nums[0] + 5;
                     fortis_print(\"{nums[0]} {nums[1]}\"); }");
        fails_with(
            "main() { nums as List<int> = [1]; nums[0] = 2; }",
            "`nums` cannot be written",
        );
    }

    #[test]
    fn a_place_is_an_integer_and_a_list_is_on_the_left() {
        fails_with(
            "main() { nums as List<int> = [1];
                             bad as int = nums[\"раз\"]; }",
            "a place is an integer, but this is `string`",
        );
        fails_with(
            "main() { n as int = 1; fortis_print(\"{n[0]}\"); }",
            "indexing takes from a list or a map, but this is `i64`",
        );
    }

    #[test]
    fn a_view_has_no_places() {
        let src = "main() { arena(Resource::bytes(64), \"т\") { |a|
                         buf as MutSpan<int> = a.alloc_zeroed(2);
                         buf[1] = 7; }; }";
        fails_with(src, "but this is `MutSpan<i64>`");
        let all = super::diagnostics(src);
        assert!(
            all.iter().all(|d| !d.message.contains("`mut`")),
            "{:?}",
            all.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
        ok("main() { arena(Resource::bytes(64), \"т\") { |a|
                buf as MutSpan<int> = a.alloc_zeroed(2);
                buf.set(1, 7)~; }; }");
    }

    #[test]
    fn a_string_is_not_indexed() {
        fails_with(
            "main() { text as string = \"AЖ\";
                             c as char = text[0]; }",
            "indexing takes from a list or a map, but this is \
             `string`",
        );
    }

    #[test]
    fn has_asks_about_a_map_key() {
        ok("main() { m as mut Map<int, int> = Map(); m.put(1, 2);
                     if m.has(1) { fortis_print(\"{m[1]}\"); } }");
        fails_with(
            "main() { nums as List<int> = [1]; if nums.has(1) { } }",
            "list has no method `has`",
        );
    }

    #[test]
    fn a_list_knows_its_ends() {
        ok("main() { nums as List<int> = [1, 2];
                     a as ~int = nums.first(); b as ~int = nums.last();
                     fortis_print(\"{nums.at(9).or(0)}\"); }");
        fails_with(
            "main() { nums as List<int> = [1];
                             bad as int = nums.at(0).or(\"раз\"); }",
            "the replacement has type `string`, but `i64` is needed",
        );
        fails_with(
            "main() { nums as List<int> = [1];
                             bad as int = nums.get_or(0, 1); }",
            "list has no method `get_or`",
        );
    }

    #[test]
    fn a_place_goes_through_fields() {
        ok("struct Row { cells as mut List<int>; }
            main() { r as mut Row = Row { cells = [1, 2] };
                     r::cells[0] = 9;
                     fortis_print(\"{r::cells[0]}\"); }");
    }

    #[test]
    fn a_map_copy_is_written_out() {
        ok("main() { m as mut Map<int, int> = Map();
                     m.put(1, 1);
                     n as Map<int, int> = m.copy();
                     fortis_print(\"{n}\"); }");
        fails_with(
            "main() { m as Map<int, List<int>> = Map();
                      n as Map<int, List<int>> = m.copy(); }",
            "holds storage of its own",
        );
        fails_with(
            "main() { m as Map<string, int> = Map();
                      n as Map<string, int> = m.copy(); }",
            "holds storage of its own",
        );
    }
}

mod generic_tests {
    use super::{errors, fails_with, ok};

    const ID: &str = "identity<T>(value as T) as T { return value; }
                      ";

    #[test]
    fn one_body_serves_every_type() {
        ok(&format!(
            "{ID}main() {{ a as int = identity(1);
                     b as string = identity(\"раз\");
                     fortis_print(\"{{a}} {{b}}\"); }}"
        ));
    }

    #[test]
    fn the_answer_keeps_the_type_of_the_argument() {
        fails_with(
            &format!(
                "{ID}main() {{ a as string = identity(1);
                             }}"
            ),
            "declared type `string`, but the value has type `i64`",
        );
    }

    #[test]
    fn one_name_means_one_type_per_call() {
        fails_with(
            "pair<T>(a as T, b as T) as T { return a; }
                    main() { x as int = pair(1, \"два\"); }",
            "`T` is already inferred as `string`, but here it is \
             `i64`",
        );
    }

    #[test]
    fn a_parameter_is_inferred_through_a_declared_generic_type() {
        ok("struct Box<T> { v as T; }
            unbox<T>(b as Box<T>) as T { return b::v; }
            deep<U>(b as Box<Box<Box<U>>>) as U {
                return unbox(unbox(unbox(b)));
            }
            main() {
                b as Box<Box<Box<i8>>> =
                    Box { v = Box { v = Box { v = 7 } } };
                n as i8 = deep(b);
                fortis_print(\"{n}\");
            }");
        fails_with(
            "struct Box<T> { v as T; }
             same<T>(a as Box<T>, b as Box<T>) as T { return a::v; }
             main() {
                 x as Box<int> = Box { v = 1 };
                 y as Box<string> = Box { v = \"два\" };
                 same(x, y)~;
             }",
            "`T` is already inferred as `i64`, but here it is \
             `string`",
        );
    }

    #[test]
    fn a_literal_takes_its_type_from_the_other_arguments() {
        ok("same<T>(a as T, b as T) as T { return b; }
            pick<T>(a as ~T, d as T) as T { return a.or(d); }
            main() {
                x as i8 = 1;
                y as i8 = same(x, 2);
                z as i8 = same(2, x);
                small as ~i8 = 3;
                w as i8 = pick(small, 4);
                fortis_print(\"{y} {z} {w}\");
            }");
    }

    #[test]
    fn a_parameter_is_inferred_from_arguments_only() {
        fails_with(
            "default_value<T>() as ~T { nothing as List<T> = [];
             return nothing.first(); }
                    main() { x as ~int = default_value(); }",
            "nothing to infer `T` from",
        );
    }

    #[test]
    fn a_parameter_type_is_opaque() {
        fails_with(
            "twice<T>(v as T) as T { return v + v; }
                    main() { }",
            "`+` does not apply to `T`",
        );
        ok("hold<T>(v as T) as List<T> {
                result as mut List<T> = [];
                result.push(v);
                return result; }
            main() { got as List<int> = hold(1); fortis_print(\"{got}\"); }");
    }

    #[test]
    fn a_parameter_is_inferred_through_shape() {
        ok("first_of<T>(items as List<T>, fallback as T) as T {
                if items.len() == 0 { return fallback; }
                return items[0]; }
            main() { n as int = first_of([1, 2], 0); fortis_print(\"{n}\");
            }");
        fails_with(
            "first_of<T>(items as List<T>, fallback as T) as T {
                if items.len() == 0 { return fallback; }
                return items[0]; }
            main() { s as string = first_of([1, 2], \"x\"); fortis_print(\"{s}\"); }",
            "list holds `string`, but this is `i64`",
        );
    }

    #[test]
    fn a_type_name_lives_only_inside_its_function() {
        fails_with(
            "identity<T>(value as T) as T { return value; }
                    main() { x as T = 1; }",
            "unknown type `T`",
        );
    }

    #[test]
    fn a_type_may_be_generic_too() {
        ok("struct Box<T> { value as T; }
            main() { b as Box<int> = Box { value = 1 };
                     w as Box<string> = Box { value = \"раз\" };
                     fortis_print(\"{b::value} {w::value}\"); }");
    }

    #[test]
    fn a_generic_type_needs_its_arguments() {
        fails_with(
            "struct Box<T> { value as T; }
                    main() { b as Box = Box { value = 1 }; }",
            "unknown type `Box`",
        );
        fails_with(
            "struct Box<T> { value as T; }
                    main() { b as Box<int, string> = Box { value = 1
                    }; }",
            "unknown type `Box<int, string>`",
        );
    }

    #[test]
    fn a_field_of_a_generic_keeps_the_argument() {
        fails_with(
            "struct Box<T> { value as T; }
                    main() { b as Box<int> = Box { value = 1 };
                             s as string = b::value; }",
            "declared type `string`, but the value has type `i64`",
        );
    }

    #[test]
    fn a_generic_entity_builds_and_answers() {
        ok("entity Holder<T> {
                value as mut T;
                make(value as T) as State { State { value = value } }
                mut state.replace(value as T) { state::value = value; } }
            main() { c as mut Holder<int> = Holder(7);
                     c.replace(9);
                     fortis_print(\"{c::value}\"); }");
        fails_with(
            "entity Holder<T> {
                        value as mut T;
                        make(value as T) as State { State { value =
                        value } } }
                    main() { c as Holder<int> = Holder(\"раз\"); }",
            "declared type `Holder<i64>`, but the value has type \
             `Holder<string>`",
        );
    }

    #[test]
    fn a_type_parameter_does_not_hide_a_type() {
        fails_with(
            "struct Item { n as int; }
                    keep<Item>(value as Item) as Item { return value; }
                    main() { }",
            "type parameter `Item` hides the type `Item`",
        );
        fails_with(
            "keep<int>(value as int) as int { return value; }
                    main() { }",
            "type parameter `int` hides the type `int`",
        );
        fails_with(
            "struct Box<Box> { value as Box; }
                    main() { }",
            "type parameter `Box` hides the type `Box`",
        );
        ok("keep<Item>(value as Item) as Item { return value; }
            main() { fortis_print(\"{keep(1)}\"); }");
    }

    #[test]
    fn one_mistake_in_a_call_is_one_message() {
        let pair = "pair<T>(a as T, b as T) as T { return a; }
                    struct Two<T> { a as T; b as T; }
                    entity Held<T> { a as T; b as T;
                        make(a as T, b as T) as State {
                            State { a = a, b = b } } }";
        let cases = [
            (
                "x as int = pair(nope, 1);",
                "name `nope` is not declared",
            ),
            (
                "x as int = pair(1, \"два\");",
                "`T` is already inferred as `string`, but here it is \
                 `i64`",
            ),
            (
                "h as Held<int> = Held(nope, 1);",
                "name `nope` is not declared",
            ),
            (
                "h as Held<int> = Held(1, \"два\");",
                "`T` is already inferred as `string`, but here it is \
                 `i64`",
            ),
            (
                "x as Two<int> = pair(Two { a = nope, b = 1 },
                                      Two { a = 1, b = 2 });",
                "name `nope` is not declared",
            ),
        ];
        for (line, only) in cases {
            assert_eq!(
                errors(&format!("{pair} main() {{ {line} }}")),
                [only],
                "{line}"
            );
        }
    }

    #[test]
    fn an_empty_constructor_takes_the_parameter_from_the_place() {
        ok("entity Box<T> {
                filled as mut bool;
                make() as State { State { filled = false } }
                mut state.fill(_v as T) { state::filled = true; }
                state.ready() as bool { return state::filled; }
            }
            boxed() as Box<int> { return Box(); }
            main() {
                p as mut Box<int> = Box();
                p.fill(1);
                fortis_print(\"{p.ready()}\");
                q as mut Box<int> = boxed();
                q.fill(2);
                fortis_print(\"{q.ready()}\");
            }");
    }

    #[test]
    fn a_partially_inferred_constructor_takes_the_rest_from_the_place() {
        ok("entity Box<T, U> {
                first as mut ~T;
                second as mut ~U;
                make(a as T) as State { State { first = a, second~ } }
            }
            main() {
                p as Box<int, string> = Box(1);
                fortis_print(\"{p::first.or(0)}\");
            }");
    }

    #[test]
    fn a_place_does_not_save_a_constructor_from_nothing_to_infer() {
        fails_with(
            "entity Box<T> {
                filled as mut bool;
                make() as State { State { filled = false } }
             }
             main() { Box(); }",
            "nothing to infer `T` from",
        );
    }

    #[test]
    fn a_place_and_an_argument_must_mean_one_type() {
        fails_with(
            "entity Pair<T> {
                value as mut ~T;
                make(v as T) as State { State { value = v } }
             }
             main() { wrong as Pair<string> = Pair(1); }",
            "declared type `Pair<string>`, but the value has type \
             `Pair<i64>`",
        );
    }
}

mod cost_tests {
    use crate::spending;
    use super::fails_with;
    use fortis_diagnostics::{Sink, SourceFile};
    use fortis_lexer::Lexer;

    /// Returns the list of cost/allocation categories recorded for `src` without spans.
    fn spent(src: &str) -> Vec<&'static str> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = fortis_parser::parse(tokens, &mut sink);
        spending(&program).iter().map(|s| s.what).collect()
    }

    #[test]
    fn scalars_ask_for_nothing() {
        assert!(spent(
            "main() { a as mut int = 1;
                                while a < 10 { a = a + 1; }
                                if a > 5 { a = 0; } }"
        )
        .is_empty());
    }

    #[test]
    fn brackets_are_the_place() {
        assert_eq!(
            spent("main() { a as List<int> = [1, 2]; }"),
            vec!["list"]
        );
    }

    #[test]
    fn an_undone_write_of_an_atomic_handler_allocates_nothing() {
        assert!(
            spent(
                "cell C {
                     n as mut int = 0;
                     atomic mut state.try_set() as ~int {
                         old as int = state::n;
                         state::n = 7;
                         ~{ state::n = old; }
                         return state::n.div(1);
                     }
                 }
                 main() {}"
            )
            .iter()
            .all(|what| *what == "indirection")
        );
    }

    #[test]
    fn a_value_costs_nothing_and_a_reference_costs() {
        assert!(spent(
            "struct Point { x as int; }
                       main() { p as Point = Point { x = 1 }; }"
        )
        .is_empty());
        assert_eq!(
            spent(
                "entity Box { value as int; }
                          main() { b as Box = Box { value = 1 }; }"
            ),
            vec!["reference"]
        );
    }

    #[test]
    fn substitution_builds_a_string() {
        assert_eq!(
            spent("main() { a as int = 1; s = \"{a}\"; }"),
            vec!["string"]
        );
        assert!(
            spent("main() { a as int = 1; fortis_print(\"{a}\"); }")
                .is_empty()
        );
        assert!(spent("main() { fortis_print(\"раз\"); }").is_empty());
    }

    #[test]
    fn printed_substitution_spends_its_parts() {
        assert_eq!(
            spent(
                "main() {
                     xs as List<int> = [1];
                     fortis_print(\"{xs.copy()}\");
                 }"
            ),
            vec!["list", "copy", "indirection"]
        );
    }

    #[test]
    fn growth_is_a_place_too() {
        assert_eq!(
            spent(
                "main() { a as mut List<int> = [];
                                   a.push(1); }"
            ),
            vec!["list", "growth", "indirection"]
        );
    }

    #[test]
    fn a_default_is_a_place_too() {
        assert_eq!(
            spent(
                "struct Box { xs as List<int> = [1]; }
                   main() { b as Box = Box {}; }"
            ),
            vec!["list"]
        );
        assert_eq!(
            spent(
                "struct Box { xs as List<int> = [1]; }
                   main() { b as Box = Box { xs = [2] }; }"
            ),
            vec!["list"]
        );
    }

    #[test]
    fn places_come_in_the_order_of_the_text() {
        assert_eq!(
            spent(
                "main() { a as List<int> = [1];
                                   b as List<int> = [2];
                                   fortis_print(\"{a} {b}\"); }"
            ),
            vec![
                "list",
                "list",
                "indirection",
                "indirection"
            ]
        );
    }

    #[test]
    fn a_pure_body_may_not_write_through_a_list() {
        fails_with(
            "f(xs as MutRef<List<int>>) (pure) { xs[0] = 9; }

             main() {
                 xs as mut List<int> = [1];
                 edit as MutRef<List<int>> = xs.mut_ref();
                 f(edit);
                 fortis_print(\"{xs[0]}\");
             }",
            "pure",
        );
    }

    #[test]
    fn a_pure_body_may_not_write_through_a_field_holding_a_list() {
        fails_with(
            "struct P { items as mut List<int>; }

             f(p as MutRef<P>) (pure) { p::items[0] = p::items[0] + 1; }

             main() {
                 p as mut P = P { items = [1] };
                 edit as MutRef<P> = p.mut_ref();
                 f(edit);
                 fortis_print(\"{p::items[0]}\");
             }",
            "pure",
        );
    }

    #[test]
    fn a_contract_sees_through_a_call() {
        fails_with(
            "noisy() as int {
                 fortis_print(\"шум\");
                 return 1;
             }

             quiet() as int (pure) {
                 return noisy();
             }

             main() { fortis_print(\"{quiet()}\"); }",
            "pure",
        );
    }

    #[test]
    fn an_arena_a_realm_and_an_ask_are_all_spending() {
        let said = spent(
            "cell W {
                 n as mut int = 0;

                 make() as State {
                     State { n = 0 }
                 }

                 state.ping() as int {
                     return state::n;
                 }
             }

             main() {
                 got as int = arena(Resource::bytes(64), \"т\") {
                     |a| a.alloc_zeroed(4)::len
                 };
                 w as Cell<W> = create W();
                 w.ask().ping()~;
                 got~;
             }",
        );
        assert!(said.contains(&"arena"), "{said:?}");
        assert!(said.contains(&"cell"), "{said:?}");
        assert!(said.contains(&"request"), "{said:?}");
    }
}

mod effect_tests {
    use crate::covers;
    use super::{errors, fails_with, ok};

    #[test]
    fn a_kept_contract_is_silence() {
        ok("add(a as int, b as int) as int (pure, no_alloc, panic)
            { return a + b; }
            main() { fortis_print(\"add\"); }");
    }

    #[test]
    fn no_alloc_sees_the_brackets() {
        assert_eq!(
            errors(
                "f() (no_alloc) { a as List<int> = [1]; }
                    main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn no_alloc_sees_the_substitution() {
        assert_eq!(
            errors(
                "g(a as int) as string (no_alloc) { return \"{a}\"; }
                 main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn no_alloc_lets_printing_through() {
        ok("f(a as int) (no_alloc) { fortis_print(\"{a}\"); } main() {}");
    }

    #[test]
    fn a_compound_assignment_can_panic() {
        assert_eq!(
            errors(
                "add_mut(x as i8) as i8 (alloc) {
                     y as mut i8 = x;
                     y += 100;
                     return y;
                 }
                 main() { fortis_print(\"{add_mut(1)}\"); }"
            ),
            ["effect `panic` is not declared"]
        );
        ok("add_mut(x as i8) as i8 (alloc, panic) {
                y as mut i8 = x;
                y += 100;
                return y;
            }
            main() { fortis_print(\"{add_mut(1)}\"); }");
    }

    #[test]
    fn arithmetic_asks_for_nothing() {
        ok("f(a as int) as int (no_alloc)
            { b as mut int = a; while b < 10 { b = b + 1; }
              return b; }
            main() { fortis_print(\"f\"); }");
    }

    #[test]
    fn pure_forbids_printing() {
        assert_eq!(
            errors("f() (pure) { fortis_print(\"раз\"); } main() {}"),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn printing_inside_a_branch_counts_too() {
        assert_eq!(
            errors(
                "f(a as int) (pure)
                    { if a > 0 { fortis_print(\"да\"); } }
                    main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn idempotent_and_parallel_both_watch_the_trail() {
        assert_eq!(
            errors("f() (idempotent) { fortis_print(\"раз\"); } main() {}"),
            vec!["contract `idempotent`: call leaves a trace"]
        );
        assert_eq!(
            errors("f() (parallel) { fortis_print(\"раз\"); } main() {}"),
            vec!["contract `parallel`: call order is observable"]
        );
    }

    #[test]
    fn two_words_two_complaints() {
        assert_eq!(
            errors(
                "f() (pure, no_alloc)
                     { a as List<int> = [1]; fortis_print(\"да\"); }
                    main() {}"
            )
            .len(),
            2
        );
    }

    #[test]
    fn an_unknown_word_is_not_a_contract() {
        assert_eq!(
            errors("f() (fast) {} main() {}"),
            vec!["the word `fast` is not allowed in the list"]
        );
    }

    #[test]
    fn the_same_contract_word_twice_is_a_slip() {
        assert_eq!(
            errors("f() (pure, pure) {} main() {}"),
            vec!["`pure` is already in the list"]
        );
    }

    #[test]
    fn an_effect_is_an_upper_bound() {
        assert_eq!(
            errors("f() (alloc) { fortis_print(\"плохо\"); } main() {}"),
            vec!["effect `io` is not declared"]
        );
        ok("f() (io, alloc) { a as int = 1; fortis_print(\"{a}\"); }
            main() { f(); }");
    }

    #[test]
    fn a_wider_effect_covers_a_narrower_one() {
        assert!(covers("io", "fs"));
        assert!(covers("ffi", "fs"));
        assert!(covers("asm", "alloc"));
        assert!(covers("io", "io"));
        assert!(!covers("fs", "io"));
        assert!(!covers("alloc", "io"));
    }

    #[test]
    fn saying_nothing_binds_nothing() {
        ok("f() { fortis_print(\"раз\"); } main() { f(); }");
        ok("f() (stateless) { fortis_print(\"раз\"); } main() { f(); }");
    }

    #[test]
    fn a_contract_and_an_effect_can_contradict() {
        assert_eq!(
            errors("f() (pure, io) { fortis_print(\"раз\"); } main() {}"),
            vec!["`pure` and `io` contradict"]
        );
        assert_eq!(
            errors("f() (no_alloc, alloc) { } main() {}"),
            vec!["`no_alloc` and `alloc` contradict"]
        );
    }

    #[test]
    fn pure_implies_no_alloc() {
        assert_eq!(
            errors(
                "f() as List<int> (pure) { return [1]; }
                    main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn main_takes_no_list_at_all() {
        assert_eq!(
            errors("main() (io) { fortis_print(\"раз\"); }"),
            vec![
                "`main` has one signature: `main() { ... }`",
            ]
        );
    }

    #[test]
    fn a_write_through_a_reference_is_a_trail() {
        assert_eq!(
            errors(
                "entity Box { n as mut int; }
                    bump(b as MutRef<Box>) (idempotent) {
                        b::n = b::n + 1;
                    }
                    main() {}"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
    }

    #[test]
    fn a_write_into_an_owned_argument_stays_at_home() {
        ok("struct Point { x as mut int; }
            bump(p as mut Point) (idempotent, alloc, panic)
            { p::x = p::x + 1; }
            main() { q as mut Point = Point { x = 1 }; bump(q); }");
        ok("entity Box { n as mut int; }
            own(b as mut Box) (idempotent) { b::n = b::n + 1; }
            main() {}");
    }

    #[test]
    fn a_reference_made_from_a_reference_writes_just_as_much() {
        assert_eq!(
            errors(
                "entity Inner { n as mut int; }
                    entity Outer { inner as mut Inner; }
                    reach(o as MutRef<Outer>) (idempotent) {
                        i as MutRef<Inner> = o::inner.mut_ref();
                        i::n = i::n + 1;
                    }
                    main() {}"
            )
            .len(),
            1
        );
    }

    #[test]
    fn a_contextual_literal_does_not_convert_an_integer_variable() {
        assert!(!errors(
            "main() { a as float = 1.5; b as int = 1;
                      fortis_print(\"{a + b}\"); }"
        )
        .is_empty());
    }

    #[test]
    fn a_fresh_object_is_nobody_elses() {
        ok("entity Box { n as mut int; }
            fresh() as int (idempotent) {
                c as mut Box = Box { n = 1 };
                c::n = c::n + 1;
                return c::n;
            }
            main() { fortis_print(\"{fresh()}\"); }");
    }

    #[test]
    fn a_fresh_list_of_plain_values_is_nobody_elses() {
        ok("build() as List<int> (idempotent) {
                xs as mut List<int> = [1];
                xs[0] = 5;
                xs.push(6);
                return xs;
            }
            main() { fortis_print(\"{build().len()}\"); }");
    }

    #[test]
    fn growing_someone_elses_list_is_a_trail() {
        assert_eq!(
            errors(
                "grow(xs as MutRef<List<int>>) (idempotent) {
                     xs.push(9);
                 }
                 main() { }"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
        assert_eq!(
            errors(
                "fill(m as MutRef<Map<string, int>>) (parallel) {
                     m.put(\"a\", 1);
                 }
                 main() { }"
            ),
            vec!["contract `parallel`: call order is observable"]
        );
    }

    #[test]
    fn writing_through_someone_elses_view_is_a_trail() {
        assert_eq!(
            errors(
                "fill(w as MutSpan<int>) (pure) {
                     w.set(0, 7)~;
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(
                "bump(w as MutSpan<int>) (idempotent) {
                     v as MutSpan<int> = w;
                     v.set(0, 1)~;
                 }
                 main() { }"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
    }

    #[test]
    fn a_write_cannot_be_declared() {
        assert_eq!(
            errors("f() (write) {} main() {}"),
            vec!["the word `write` is not allowed in the list"]
        );
    }

    /// Returns the error message codes/text targeting `word` when it is the sole rejection.
    fn list_rejection(src: &str, word: &str) -> Vec<String> {
        use fortis_diagnostics::{Severity, codes};
        let errors: Vec<_> = super::diagnostics(src)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert_eq!(errors.len(), 1, "{src}: {errors:?}");
        let d = &errors[0];
        assert_eq!(d.code, codes::E6001);
        assert_eq!(
            d.message,
            format!("the word `{word}` is not allowed in the list")
        );
        let at = d.span().expect("отказ указывает на слово");
        assert_eq!(at.file, 0);
        assert_eq!(&src[at.start as usize..at.end as usize], word);
        d.notes.clone()
    }

    fn assert_write_rejection(src: &str) {
        assert_eq!(
            list_rejection(src, "write"),
            vec![
                "there are behaviour contracts and catalogue effects",
                "`write` is a trace fact, not a catalogue effect",
                "mutation permission is expressed by the signature: \
                 `MutRef<T>`, `MutSpan<T>`, \
                 `as mut`, or a `mut` method",
            ]
        );
    }

    #[test]
    fn the_write_rejection_says_why_it_is_not_an_effect() {
        assert_write_rejection("f() (write) {} main() {}");
    }

    #[test]
    fn the_write_rejection_speaks_in_every_list() {
        for src in [
            "entity B { n as mut int = 0;
                 mut state.bump() (write) { state::n += 1; } }
             main() { }",
            "cell C { n as mut int = 0;
                 mut state.bump() (write) { state::n += 1; } }
             main() { }",
            "cell C { n as mut int = 0;
                 make() as State (write) { State { } } }
             main() { }",
            "struct B { n as int = 0;
                 make() as B (write) { B { n = 0 } } }
             main() { }",
        ] {
            assert_write_rejection(src);
        }
    }

    #[test]
    fn an_unknown_word_gets_no_write_note() {
        assert_eq!(
            list_rejection("f() (fast) {} main() {}", "fast"),
            vec!["there are behaviour contracts and catalogue effects"]
        );
    }

    #[test]
    fn the_catalogue_stays_without_write() {
        assert_eq!(crate::OBSERVABLE.len(), 20);
        assert_eq!(crate::CONTRACT_WORDS.len(), 7);
        assert!(!crate::OBSERVABLE.contains(&crate::WRITE));
    }

    #[test]
    fn a_write_without_allocation_passes_no_alloc() {
        ok("struct B { n as mut int; }
            set(b as MutRef<B>) (no_alloc) { b::n = 9; }
            main() { }");
    }

    #[test]
    fn print_needs_io_even_under_alloc() {
        fails_with(
            "f() (alloc) { fortis_print(\"{1}\"); } main() {}",
            "io",
        );
    }

    #[test]
    fn panic_composes_with_declared_contracts() {
        ok("f() (pure, panic) {} main() {}");
        fails_with(
            "struct B { n as mut int; }
             set(b as MutRef<B>) (parallel, panic) { b::n = 9; }
             main() { }",
            "contract `parallel`: call order is observable",
        );
    }

    #[test]
    fn a_generic_reference_is_still_a_reference() {
        assert_eq!(
            errors(
                "entity Box<T> { n as mut int = 0; v as T; }
                 set<T>(b as MutRef<Box<T>>) (pure) { b::n = 9; }
                 main() { }"
            ),
            ["contract `pure`: body touches the outside world"]
        );
        ok("entity Box<T> { n as mut int = 0; v as T; }
            set<T>(b as mut Box<T>) as int (pure) {
                b::n = 9;
                return b::n;
            }
            main() { }");
    }

    #[test]
    fn a_message_to_a_cell_is_an_action() {
        let cell = "cell C {
                        x as mut int = 0;
                        make() as State { State { } }
                        mut state.add() { state::x = state::x + 1; }
                    }";
        for body in [
            "f(c as Addr<C>) as int (pure) {
                 c.post().add(); return 1; }",
        ] {
            assert_eq!(
                errors(&format!("{cell} {body} main() {{ }}")),
                [
                    "contract `no_alloc`: body allocates memory",
                    "contract `pure`: body touches the outside world",
                ],
                "{body}"
            );
        }
        let said = errors(&format!(
            "{cell} f() as int (pure) {{
                 c as Cell<C> = create C();
                 c.drain();
                 return 1;
             }} main() {{ }}"
        ));
        assert!(
            said.iter().any(|m| m.contains("contract `no_alloc`")),
            "{said:?}"
        );
        assert!(
            said.iter().any(|m| m.contains("contract `pure`")),
            "{said:?}"
        );
        ok(&format!(
            "{cell} f(c as Addr<C>) as int (pure) {{ return 1; }}
             main() {{ }}"
        ));
    }

    #[test]
    fn contract_words_stay_ordinary_names() {
        ok("main() { pure as int = 1; fortis_print(\"{pure}\"); }");
    }
}

mod requires_argument_tests {
    use super::{diagnostics, ok};
    use fortis_diagnostics::codes;

    #[test]
    fn a_field_of_a_parameter_is_taken_by_the_condition() {
        let said = diagnostics(
            r#"struct Person { name as string; }
               count(s as string) as int { return s.len(); }
               greet(p as Person) as ~string
                   requires count(p::name) > 0 {
                   return p::name;
               }
               main() {
                   p as Person = Person { name = "Анна" };
                   fortis_print("{greet(p).or("нет")}");
               }"#,
        );
        assert!(
            said.iter().any(|d| d.code == codes::E6019),
            "{said:?}"
        );
        assert!(
            said.iter().filter(|d| d.code == codes::E6019).all(|d| d
                .help
                .iter()
                .all(|h| !h.contains(".ref()"))),
            "{said:?}"
        );
    }

    #[test]
    fn an_optional_argument_is_taken_by_the_condition() {
        let said = diagnostics(
            r#"consume(xs as ~List<int>) as bool {
                   return xs.then { |v| v.len() > 0 }.or(false);
               }
               guard(xs as ~List<int>) as ~int requires consume(xs)
               {
                   return xs.then { |v| v.len() };
               }
               load(n as int) as ~List<int> { return [n]; }
               main() { fortis_print("{guard(load(2)).or(0)}"); }"#,
        );
        assert!(
            said.iter().any(|d| d.code == codes::E6019),
            "{said:?}"
        );
    }

    #[test]
    fn an_optional_field_is_taken_through_a_fallback() {
        for expr in [
            r#"o.then { |record| record::s }.or("")"#,
            r#"o.then { |record| record::s }.or_else { "" }"#,
            r#"o.then { |record| record::s }.or_stop("s")"#,
        ] {
            let src = format!(
                "struct Box {{ s as string; }}
                 take(x as string) as bool {{ return x.len() > 0; }}
                 f(o as ~Box) as ~int requires take({expr}) {{
                     return o.then {{ |b| b::s.len() }}.or(0);
                 }}
                 main() {{
                     o as ~Box = Box {{ s = \"hi\" }};
                     fortis_print(\"{{f(o).or(0)}}\");
                 }}"
            );
            let said = diagnostics(&src);
            assert!(
                said.iter().any(|d| d.code == codes::E6019),
                "{expr}: {said:?}"
            );
        }
    }

    #[test]
    fn a_copy_of_a_literal_is_not_taken() {
        let said = diagnostics(
            r#"count(s as string) as int { return s.len(); }
               f(p as string) as ~int
                   requires count(p.copy()) > 0 {
                   return 1;
               }
               main() { fortis_print("{f("a").or(0)}"); }"#,
        );
        assert!(
            !said.iter().any(|d| d.code == codes::E6019),
            "{said:?}"
        );
    }

    #[test]
    fn a_literal_takes_the_parts_it_is_made_of() {
        let said = diagnostics(
            r#"eat(xs as List<string>) as bool {
                   return xs.len() > 0;
               }
               f(s as string) as ~int requires eat([s]) {
                   return 1;
               }
               main() { fortis_print("{f("a").or(0)}"); }"#,
        );
        assert!(
            said.iter().any(|d| d.code == codes::E6019),
            "{said:?}"
        );
    }

    #[test]
    fn the_advice_is_executable() {
        let said = diagnostics(
            r#"count(s as string) as int { return s.len(); }
               f(s as string) as ~int requires count(s) > 0 {
                   return 1;
               }
               main() { fortis_print("{f("a").or(0)}"); }"#,
        );
        let advice: Vec<&String> = said
            .iter()
            .filter(|d| d.code == codes::E6019)
            .flat_map(|d| d.help.iter())
            .collect();
        assert!(!advice.is_empty(), "{said:?}");
        assert!(
            advice.iter().all(|h| !h.contains(".ref()")),
            "{advice:?}"
        );
        assert!(
            advice.iter().any(|h| h.contains(".when")),
            "{advice:?}"
        );
    }

    #[test]
    fn a_value_and_a_step_take_their_parts() {
        for src in [
            r#"struct Box { value as string; }
               wrap(b as Box) as bool { return b::value.len() > 0; }
               f(s as string) as ~int
                   requires wrap(Box { value = s }) {
                   return 1;
               }
               main() { fortis_print("{f("a").or(0)}"); }"#,
            r#"count(s as string) as int { return s.len(); }
               f(s as ~string) as ~int
                   requires (s.then { |v| count(v) > 0 }.or(false)) {
                   return 1;
               }
               main() { fortis_print("{f("a").or(0)}"); }"#,
        ] {
            let said = diagnostics(src);
            assert!(
                said.iter().any(|d| d.code == codes::E6019),
                "{said:?}"
            );
        }
    }

    #[test]
    fn reading_a_field_passes() {
        ok(r#"struct Person { name as string; }
              greet(p as Person) as ~string
                  requires p::name.len() > 0 {
                  return p::name;
              }
              main() {
                  p as Person = Person { name = "Анна" };
                  fortis_print("{greet(p).or("нет")}");
              }"#);
    }
}

mod reach_tests {
    use super::{errors, ok};

    #[test]
    fn a_call_brings_its_effect_along() {
        assert_eq!(
            errors(
                "inner() as List<int> { return [1]; }
                    outer() (no_alloc) { inner()~; }
                    main() { outer(); }"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn the_chain_can_be_any_length() {
        assert_eq!(
            errors(
                "deep() as List<int> { return [1]; }
                    mid() as List<int> { return deep(); }
                    top() (no_alloc) { mid()~; }
                    main() { top(); }"
            )
            .len(),
            1
        );
    }

    #[test]
    fn a_field_default_acts_where_the_value_is_built() {
        let errs = errors(
            "loud() as List<int> { fortis_print(\"loud\"); return [1]; }
             struct S { xs as List<int> = loud(); }
             f() as int (pure) { s as S = S {}; return 1; }
             main() { fortis_print(\"{f()}\"); }",
        );
        assert!(
            errs.iter().any(|e| e.contains("touches the outside")),
            "{errs:?}"
        );
        assert_eq!(
            errors(
                "struct S { x as int = 1 / 0; }
                 f() as int (alloc) { s as S = S {}; return s::x; }
                 main() { fortis_print(\"{f()}\"); }"
            ),
            ["effect `panic` is not declared"]
        );
        ok("loud() as int { fortis_print(\"loud\"); return 1; }
            struct S { n as int = loud(); m as int = 4; }
            f() as int (pure) {
                s as S = S { n = 3 };
                return s::m;
            }
            main() { fortis_print(\"{f()}\"); }");
    }

    #[test]
    fn create_runs_make_and_brings_its_trace() {
        let errs = errors(
            "cell C { x as mut int = 0;
                      make(n as int) as State {
                          fortis_print(\"made\");
                          State { x = n }
                      } }
             f(n as int) as int (alloc, conc, wait, panic) {
                 c as Cell<C> = create C(n);
                 return 1;
             }
             main() { fortis_print(\"{f(7)}\"); }",
        );
        assert_eq!(errs, ["effect `io` is not declared"]);
        ok("cell C { make() as ~State { e_from as List<int> = []; e as
            ~int = e_from.first();
                              e.or_return()~; State { } } }
            f() as ~int {
                c as Cell<C> = (create C()).or_return();
                return 1;
            }
            main() { fortis_print(\"{f().or(2)}\"); }");
    }

    #[test]
    fn a_call_in_the_index_on_the_left_is_a_call() {
        let errs = errors(
            "probe() as int { fortis_print(\"index\"); return 0; }
             grow() as int (alloc, panic) {
                 xs as mut List<int> = [1, 2];
                 xs[probe()] = 9;
                 return xs[0];
             }
             main() { fortis_print(\"{grow()}\"); }",
        );
        assert_eq!(errs, ["effect `io` is not declared"]);
        ok("boom() as ~int { nothing as List<int> = []; return
            nothing.first(); }
            g() as ~int {
                xs as mut List<int> = [1];
                xs[boom().or_return()] = 9;
                return xs[0];
            }
            main() { fortis_print(\"{g().or(2)}\"); }");
    }

    #[test]
    fn a_method_and_make_carry_their_contract() {
        ok("entity E {
                make() as State (idempotent) { State { } }
                state.inner() as int (idempotent) { return 1; }
            }
            f() as int (alloc, idempotent) {
                e as E = E();
                return e.inner();
            }
            main() { fortis_print(\"{f()}\"); }");
        assert_eq!(
            errors(
                "entity E { n as mut int = 0;
                            mut state.bump() (pure) {
                                state::n = state::n + 1;
                            } }
                 main() { e as mut E = E {}; e.bump(); }"
            ),
            ["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn a_ring_of_calls_settles() {
        ok("ping(n as int) as int (no_alloc) {
                if n <= 0 { return 0; }
                return pong(n - 1);
            }
            pong(n as int) as int (no_alloc) {
                if n <= 0 { return 1; }
                return ping(n - 1);
            }
            main() { fortis_print(\"{ping(4)}\"); }");
    }

    #[test]
    fn a_ring_that_spends_is_caught_everywhere() {
        assert_eq!(
            errors(
                "ping(n as int) as int (no_alloc) {
                        if n <= 0 { return 0; }
                        return pong(n - 1);
                    }
                    pong(n as int) as int (no_alloc) {
                        list as List<int> = [n];
                        return ping(list.len());
                    }
                    main() { fortis_print(\"{ping(4)}\"); }"
            )
            .len(),
            2
        );
    }

    #[test]
    fn a_silent_callee_breaks_the_word() {
        assert_eq!(
            errors(
                "plain(v as int) as int { return v + 1; }
                    steady(v as int) as int (stateless) {
                        return plain(v);
                    }
                    main() { fortis_print(\"{steady(1)}\"); }"
            ),
            vec!["callee lacks contract `stateless`"]
        );
    }

    #[test]
    fn carrying_the_word_is_enough() {
        ok("plain(v as int) as int (stateless) { return v + 1; }
            steady(v as int) as int (stateless) {
                return plain(v);
            }
            main() { fortis_print(\"{steady(1)}\"); }");
    }

    #[test]
    fn a_builtin_is_judged_by_its_effect() {
        ok("loud(v as int) as int (stateless) {
                fortis_print(\"шум\");
                return v;
            }
            main() { fortis_print(\"{loud(1)}\"); }");
    }

    #[test]
    fn a_method_is_a_body_too() {
        assert_eq!(
            errors(
                "entity Thing {
                        n as int;
                        state.items() as List<int> { return [1]; }
                    }
                    outer(t as Thing) as int (no_alloc) {
                        return t.items().len();
                    }
                    main() { t as Thing = Thing { n = 1 };
                             fortis_print(\"{outer(t)}\"); }"
            )
            .len(),
            1
        );
    }

    #[test]
    fn a_constructor_is_a_body_too() {
        assert_eq!(
            errors(
                "entity Bag {
                        xs as List<int>;
                        make() as State { State { xs = [1] } }
                    }
                    build() as Bag (no_alloc) { return Bag(); }
                    main() { b as Bag = build();
                    fortis_print(\"{b::xs.len()}\"); }"
            )
            .len(),
            1
        );
    }

    #[test]
    fn a_builtin_method_is_not_a_user_body() {
        ok("count(xs as List<int>) as int (no_alloc) {
                return xs.len();
            }
            main() { fortis_print(\"{count([1, 2])}\"); }");
    }

    #[test]
    fn a_word_not_on_the_list_needs_no_carrier() {
        ok("quiet(v as int) as int { return v + 1; }
            outer(v as int) as int (no_alloc) { return quiet(v); }
            main() { fortis_print(\"{outer(1)}\"); }");
    }

    #[test]
    fn parallel_and_panic_are_compatible() {
        ok("step(n as int) as int (parallel, panic) { return n + 1; }
            main() { fortis_print(\"{step(4)}\"); }");
    }

    #[test]
    fn requires_forbids_exits_blocks_and_leaks_panic_to_caller() {
        for bad in [
            "f(x as ~int) as ~int requires x.or_return() > 0 { return 1; }
             main() {}",
            "f(x as ~int) as ~int requires x.or_stop(\"no\") > 0 { return 1; }
             main() {}",
            "f(n as int) as ~int requires arena(Resource::bytes(8), \"s\") {
             |a| true } { return 1; }
             main() {}",
            "f(x as ~int) as ~int requires (x.then { |v| v > 0 }.or(false)) {
                 return 1;
             }
             main() {}",
        ] {
            let said = super::diagnostics(bad);
            assert!(
                said.iter().any(|d| d.code == fortis_diagnostics::codes::E6020),
                "{said:?}"
            );
        }
        let caller = super::diagnostics(
            "accept(d as int) as ~int requires 3 / d > 0 { return
             d; }
             call(d as int) as int (io) { return accept(d).or(-1); }
             main() { fortis_print(\"{call(1)}\"); }",
        );
        assert!(
            caller.iter().any(|d| {
                d.code == fortis_diagnostics::codes::E6001
                    && d.message.contains("panic")
            }),
            "{caller:?}"
        );
        ok("accept(d as int) as ~int requires 3 / d > 0 { return d;
            }
            call(d as int) as int (io, panic) { return
            accept(d).or(-1); }
            main() { fortis_print(\"{call(1)}\"); }");
    }

    #[test]
    fn cell_messages_and_drain_require_panic() {
        for bad in [
            "cell C {
                 state.tick() {}
             }
             go(c as Addr<C>) (conc, alloc) { c.post().tick(); }
             main() { c as Cell<C> = create C(); go(&c); }",
            "cell C {
                 state.val() as int { return 1; }
             }
             go(c as Addr<C>) as int (conc, wait, alloc) { return
             c.ask().val(); }
             main() { c as Cell<C> = create C(); fortis_print(\"{go(&c)}\"); }",
            "cell C {
                 state.tick() {}
             }
             go() (conc, wait, alloc) {
                 c as Cell<C> = create C();
                 c.drain();
             }
             main() { go(); }",
        ] {
            let said = super::diagnostics(bad);
            assert!(
                said.iter().any(|d| {
                    d.code == fortis_diagnostics::codes::E6001
                        && d.message.contains("panic")
                }),
                "{said:?}"
            );
        }
        ok("cell C {
                state.tick() {}
                state.val() as int { return 1; }
            }
            go(c as Addr<C>) as int (conc, wait, alloc, panic) {
                c.post().tick();
                v as int = c.ask().val();
                return v;
            }
            main() {
                c as Cell<C> = create C();
                fortis_print(\"{go(&c)}\");
                c.drain();
            }");
    }
}

mod write_analysis_tests {
    use super::{diagnostics, errors, fails_with, ok};
    use fortis_diagnostics::codes;

    #[test]
    fn r01_r02_direct_writes_fail_pure() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0;
                              mut state.bump() (pure) { state::n = state::n +
                              1; } }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 bump(b as MutRef<Box>) (pure) { b::n = b::n + 1; }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn list_pop_on_mutref_breaks_pure() {
        assert_eq!(
            errors(
                "f(xs as MutRef<List<int>>) (pure) {
                     n as ~int = xs.pop();
                     n~;
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        ok(
            "f(xs as mut List<int>) as int (pure) {
                 n as ~int = xs.pop();
                 return n.or(0);
             }
             main() { }"
        );
    }

    #[test]
    fn r03_return_match_mutates_mutref() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 f(b as MutRef<Box>, flag as bool) as int (pure) {
                     return match flag {
                         true => { b::n = 1; 1 },
                         false => 0,
                     };
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn r04_helper_mutating_mutref_breaks_pure() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 helper(b as MutRef<Box>) { b::n = b::n + 1; }
                 outer(b as MutRef<Box>) (pure) { helper(b); }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn a_nondeterministic_primitive_is_not_pure() {
        assert_eq!(
            errors(
                "f() as u64 (pure) { return fortis_pool_next_id(); }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(
                "f() as u64 (stateless) { return fortis_pool_next_id(); }
                 main() { }"
            ),
            vec!["contract `stateless`: body reads external state"]
        );
        assert_eq!(
            errors(
                "f() as u64 (alloc) { return fortis_pool_next_id(); }
                 main() { }"
            ),
            vec!["effect `nondet` is not declared"]
        );
        ok("f() as u64 (alloc, nondet) { return fortis_pool_next_id(); }
            main() { }");
        ok("f() as u64 (thread_safe) { return fortis_pool_next_id(); }
            main() { }");
        ok("f() as u64 (reentrant) { return fortis_pool_next_id(); }
            main() { }");
        ok("entity Pool { n as mut u64 = 0;
                make() as State { State { n = fortis_pool_next_id() } }
                state.gen() as u64 { return fortis_pool_next_id(); } }
            main() { }");
    }

    #[test]
    fn r05_idempotent_and_parallel_catch_match_writes() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 f(b as MutRef<Box>, flag as bool) as int (idempotent)
                 {
                     return match flag {
                         true => { b::n = 1; 1 },
                         false => 0,
                     };
                 }
                 main() { }"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 f(b as MutRef<Box>, flag as bool) as int (parallel) {
                     return match flag {
                         true => { b::n = 1; 1 },
                         false => 0,
                     };
                 }
                 main() { }"
            ),
            vec!["contract `parallel`: call order is observable"]
        );
    }

    #[test]
    fn r06_requires_helper_mutating_mutref_is_refused() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 bump(b as MutRef<Box>) as bool { b::n = b::n + 1;
                 return true; }
                 f(b as MutRef<Box>) as ~int requires bump(b) {
                 return 1; }
                 main() { }"
            ),
            vec!["the condition of `requires` must be pure"]
        );
    }

    #[test]
    fn r07_when_helper_mutating_mutref_is_refused() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 bump(b as MutRef<Box>) as bool { b::n = b::n + 1;
                 return true; }
                 f(b as MutRef<Box>, v as ~int) as ~int {
                     return v.when { |n| bump(b) };
                 }
                 main() { }"
            ),
            vec!["the condition of `.when` must be pure"]
        );
    }

    #[test]
    fn r08_requires_direct_block_keeps_e6020_without_duplicate_e6002() {
        let said = diagnostics(
            "f(x as ~int) as ~int requires (x.then { |v| v > 0 }.or(false)) {
                 return 1;
             }
             main() {}",
        );
        assert!(said.iter().any(|d| d.code == codes::E6020), "{said:?}");
        assert!(!said.iter().any(|d| d.code == codes::E6002), "{said:?}");
    }

    #[test]
    fn r09_shadow_over_external_mutref_is_pure() {
        ok("entity Box { n as mut int = 0; }
            f(out as MutRef<Box>) as int (pure) {
                shadow out as mut int = 0;
                out = out + 1;
                return out;
            }
            main() { }");
    }

    #[test]
    fn r10_owned_entity_mut_method_stays_local() {
        ok("entity Box { n as mut int = 0;
                        mut state.bump() { state::n = state::n + 1; } }
            touch(b as mut Box) as int (pure) {
                b.bump();
                return b::n;
            }
            main() { }");
    }

    #[test]
    fn r11_r12_readonly_and_local_mutref_stay_pure() {
        ok("struct Box { n as mut int; }
            read_only(b as MutRef<Box>) as int (pure) { return b::n; }
            main() { }");
        ok("struct Box { n as mut int; }
            bump(b as MutRef<Box>) { b::n = b::n + 1; }
            local_only() as int (pure) {
                x as mut Box = Box { n = 0 };
                rx as MutRef<Box> = x.mut_ref();
                bump(rx);
                return x::n;
            }
            main() { }");
    }

    #[test]
    fn r13_write_keyword_and_panic_contracts_unchanged() {
        assert_eq!(
            errors("f() (write) {} main() {}"),
            vec!["the word `write` is not allowed in the list"]
        );
        ok("step(n as int) as int (pure, panic) { return n + 1; }
            par(n as int) as int (parallel, panic) { return n + 1; }
            main() { }");
    }

    #[test]
    fn all_ast_forms_report_external_writes() {
        let bx = "struct Box { n as mut int; opt as mut ~int; }
                  bump(b as MutRef<Box>) as int { b::n = b::n + 1;
                  return b::n; }";
        let cases = [
            "in_if_cond(b as MutRef<Box>) (pure) { if bump(b) > 0 { }
             }",
            "in_while_body(b as MutRef<Box>, k as int) (pure) {
                 i as mut int = 0; while i < k { b::n = i; i = i + 1; }
             }",
            "in_for_body(b as MutRef<Box>) (pure) {
                 for i in 0..2 { b::n = i; }
             }",
            "in_undo(b as MutRef<Box>) as ~int (pure) {
                 ~{ b::n = 1; } return 1;
             }",
            "in_reset(b as MutRef<Box>) (pure) { b::opt~; }",
            "in_search(b as MutRef<Box>, xs as Ref<List<int>>) as bool
             (pure) {
                 return xs.any[v](bump(b) > v);
             }",
            "in_then(b as MutRef<Box>, x as ~int) as ~int (pure) {
                 return x.then { |v| b::n = v; v };
             }",
            "in_match_alias(b as MutRef<Box>, flag as bool) (pure) {
                 l as mut Box = Box { n = 0, opt~ };
                 lr as MutRef<Box> = l.mut_ref();
                 t as MutRef<Box> = match flag { true => b, false =>
                 lr };
                 t::n = 2;
             }",
        ];
        for c in cases {
            let said = diagnostics(&format!("{bx} {c} main() {{}}"));
            assert!(
                said.iter().any(|d| d.code == codes::E6002),
                "{c}: {said:?}"
            );
        }
    }

    #[test]
    fn param_selection_methods_and_paths_are_exact() {
        ok("struct Box { n as mut int; }
            swap_first(a as MutRef<Box>, b as MutRef<Box>) as int {
                a::n = a::n + 1;
                return b::n;
            }
            safe(ext as MutRef<Box>) as int (pure) {
                loc as mut Box = Box { n = 0 };
                lr as MutRef<Box> = loc.mut_ref();
                return swap_first(lr, ext);
            }
            main() {}");
        let said = diagnostics(
            "struct Box { n as mut int; }
             leaf(b as MutRef<Box>) { b::n = b::n + 1; }
             mid(b as MutRef<Box>) { leaf(b); }
             top(b as MutRef<Box>) (pure) { mid(b); }
             main() {}",
        );
        assert!(
            said.iter().any(|d| d.code == codes::E6002),
            "{said:?}"
        );
        let notes = format!("{said:?}");
        assert!(notes.contains("top → mid → leaf"), "{notes}");

        ok("struct Box { n as mut int; }
            p(b as MutRef<Box>, n as int) as int (pure) {
                if n <= 0 { return b::n; }
                return q(b, n - 1);
            }
            q(b as MutRef<Box>, n as int) as int (pure) {
                if n <= 0 { return 0; }
                return p(b, n - 1);
            }
            main() {}");
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 p(b as MutRef<Box>, n as int) (pure) {
                     if n > 0 { q(b, n - 1); }
                 }
                 q(b as MutRef<Box>, n as int) (pure) {
                     if n <= 0 { b::n = 1; return; }
                     p(b, n - 1);
                 }
                 main() {}"
            ),
            vec![
                "contract `pure`: body touches the outside world",
                "contract `pure`: body touches the outside world",
            ]
        );
    }

    #[test]
    fn arena_local_span_is_pure_from_write_while_external_span_fails() {
        ok("fill_local() as int (alloc, panic, idempotent) {
                arena(Resource::bytes(64), \"s\") { |a|
                    w as MutSpan<int> = a.alloc_zeroed(4);
                    w.set(0, 42)~;
                };
                return 1;
            }
            main() {}");
        assert_eq!(
            errors(
                "fill_ext(w as MutSpan<int>) (idempotent) {
                     v as MutSpan<int> = w;
                     v.set(0, 7)~;
                 }
                 main() {}"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
    }

    #[test]
    fn when_allows_own_local_and_forbids_enclosing_local() {
        ok("f(v as ~int) as ~int {
                return v.when { |n|
                    t as mut int = n;
                    t = t + 1;
                    t > 0
                };
            }
            main() {}");
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 bump(b as MutRef<Box>) as bool {
                     b::n = b::n + 1;
                     return true;
                 }
                 f(v as ~int) as ~int {
                     b as mut Box = Box { n = 0 };
                     rb as MutRef<Box> = b.mut_ref();
                     return v.when { |n| bump(rb) };
                 }
                 main() {}"
            ),
            vec!["the condition of `.when` must be pure"]
        );
    }

    #[test]
    fn mut_method_receiver_helper_undoable_push_and_empty_mut() {
        let said = diagnostics(
            "entity Box {
                 n as mut int = 0;
                 mut state.bump() (pure) {
                     sr as MutRef<Box> = state.mut_ref();
                     inc(sr);
                 }
             }
             inc(b as MutRef<Box>) { b::n = b::n + 1; }
             main() {}",
        );
        assert!(said.iter().any(|d| d.code == codes::E6002), "{said:?}");
        assert!(format!("{said:?}").contains("Box.bump → inc"), "{said:?}");

        assert_eq!(
            errors(
                "entity Box {
                     n as mut int = 0;
                     mut state.bump() { state::n = state::n + 1; }
                 }
                 via_mut_ref(b as MutRef<Box>) (pure) { b.bump(); }
                 main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );

        ok("entity Box { n as mut int = 0; mut state.touch() (pure) { } }
            main() {}");

        for code in [
            "add(xs as MutRef<List<int>>) as ~int (alloc, idempotent) {
                 xs.push~(1);
                 return 1;
             }
             main() {}",
            "put_it(m as MutRef<Map<string, int>>) as ~int (alloc,
             idempotent) {
                 m.put~(\"a\", 1);
                 return 1;
             }
             main() {}",
        ] {
            let said = diagnostics(code);
            assert!(
                said.iter().any(|d| d.code == codes::E6002),
                "{code}: {said:?}"
            );
        }
    }

    #[test]
    fn metamorphic_direct_branch_match_and_helper_agree() {
        let base = "struct Box { n as mut int; }";
        let variants = [
            "w(b as MutRef<Box>) (pure) { b::n = 1; }",
            "w(b as MutRef<Box>) (pure) { if true { b::n = 1; } }",
            "w(b as MutRef<Box>) as int (pure) {
                 return match true { true => { b::n = 1; 1 }, false =>
                 0 };
             }",
            "h(b as MutRef<Box>) { b::n = 1; }
             w(b as MutRef<Box>) (pure) { h(b); }",
        ];
        for v in variants {
            let said = diagnostics(&format!("{base} {v} main() {{}}"));
            assert!(
                said.iter().any(|d| d.code == codes::E6002),
                "{v}: {said:?}"
            );
        }
    }

    #[test]
    fn for_over_foreign_mutref_reports_writes() {
        let base = "struct Box { n as mut int; }";
        assert_eq!(
            errors(&format!(
                "{base}
                 change(xs as MutRef<List<Box>>) (pure) {{
                     for item in xs {{
                         item::n = 9;
                     }}
                 }}
                 main() {{}}"
            )),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(&format!(
                "{base}
                 write_item(b as MutRef<Box>) {{ b::n = 9; }}
                 change(xs as MutRef<List<Box>>) (pure) {{
                     for item in xs {{
                         write_item(item);
                     }}
                 }}
                 main() {{}}"
            )),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn for_readonly_and_owned_elements_stay_pure() {
        let base = "struct Box { n as mut int; }";
        ok(&format!(
            "{base}
             read(xs as MutRef<List<Box>>) as int (pure) {{
                 total as mut int = 0;
                 for item in xs {{
                     total = total + item::n;
                 }}
                 return total;
             }}
             count(view as Ref<List<Box>>) as int (pure) {{
                 total as mut int = 0;
                 for item in view {{
                     total = total + item::n;
                 }}
                 return total;
             }}
             sum() as int (pure) {{
                 total as mut int = 0;
                 for i in 0..10 {{
                     total = total + i;
                 }}
                 return total;
             }}
             main() {{}}"
        ));
    }

    #[test]
    fn cell_handler_writes_state_under_contracts() {
        for (contract, expected) in [
            ("pure", "contract `pure`: body touches the outside world"),
            ("idempotent", "contract `idempotent`: call leaves a trace"),
            ("parallel", "contract `parallel`: call order is observable"),
        ] {
            assert_eq!(
                errors(&format!(
                    "cell C {{
                         n as mut int = 0;
                         mut state.bump() ({contract}) {{ state::n += 1; }}
                     }}
                     main() {{}}"
                )),
                vec![expected],
                "state::n += 1 under {contract}"
            );
            assert_eq!(
                errors(&format!(
                    "cell C {{
                         n as mut int = 0;
                         mut state.set_it() ({contract}) {{ state::n = 9; }}
                     }}
                     main() {{}}"
                )),
                vec![expected],
                "state::n = 9 under {contract}"
            );
            assert_eq!(
                errors(&format!(
                    "cell C {{
                         n as mut int = 0;
                         atomic mut state.tx() ({contract}) {{ state::n = 9;
                         }}
                     }}
                     main() {{}}"
                )),
                vec![expected],
                "atomic under {contract}"
            );
        }

        assert_eq!(
            errors(
                "cell C {
                     xs as mut List<int> = [];
                     mut state.add() (alloc, idempotent) { state::xs.push(1);
                     }
                 }
                 main() {}"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 leaf(b as MutRef<Box>) { b::n = 9; }
                 mid(b as MutRef<Box>) { leaf(b); }
                 cell C {
                     bx as mut Box = Box { n = 0 };
                     mut state.via_helper() (pure) {
                         r as MutRef<Box> = state::bx.mut_ref();
                         mid(r);
                     }
                 }
                 main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(
                "cell C {
                     n as mut int = 0;
                     mut state.inc() { state::n = state::n + 1; }
                     mut state.via_method() (pure) { state.inc(); }
                 }
                 main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn an_atomic_handler_that_may_fail_undoes_its_writes() {
        fails_with(
            "cell C {
                 n as mut int = 0;
                 atomic mut state.try_set() as ~int {
                     state::n = 7;
                     return state::n.div(1);
                 }
             }
             main() {}",
            "`state` changes here, and a later fault does not undo it",
        );
        ok("cell C {
                n as mut int = 0;
                xs as mut List<int> = [];
                atomic state.read() as ~int (no_alloc) {
                    return state::n.div(1);
                }
                atomic mut state.set() (no_alloc) { state::n = 7; }
                atomic mut state.undo() as ~int (no_alloc) {
                    old as int = state::n;
                    state::n = 7;
                    ~{ state::n = old; }
                    return state::n.div(1);
                }
                atomic mut state.write_last(d as int) as ~int (no_alloc) {
                    got as int = state::n.div(d)?;
                    state::n = got;
                    return got;
                }
                atomic mut state.take(d as int) as ~int {
                    got as int = state::xs.pop()?;
                    ~{ state::xs.push(got); }
                    return got.div(d);
                }
            }
            main() {}");
    }

    #[test]
    fn cell_reads_noop_mut_make_and_owned_stay_pure() {
        ok("struct Box { n as mut int; }
            cell C {
                n as mut int = 0;
                make() as State (alloc, idempotent) { return State { n
                = 0 }; }
                state.get() as int (pure) { return state::n; }
                state.get_idem() as int (idempotent) { return state::n; }
                state.get_par() as int (parallel) { return state::n; }
                mut state.noop_mut() (pure) { }
                mut state.noop_idem() (idempotent) { }
                state.local_work() as int (pure) {
                    x as mut int = 1;
                    x = x + 2;
                    return x;
                }
                state.poke(b as mut Box) as int (pure) {
                    b::n = 9;
                    return b::n;
                }
            }
            main() {}");
        assert_eq!(
            errors(
                "cell C {
                     n as mut int = 0;
                     make() as State (pure) { return State { n = 0 }; }
                 }
                 main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
        ok("cell Bag {
                xs as List<int>;
                make() as State (alloc, idempotent) {
                    return State { xs = [1] };
                }
            }
            main() {}");
    }

    #[test]
    fn shortest_write_path_is_chosen_deterministically() {
        let said = diagnostics(
            "struct Box { n as mut int; }
             leaf(b as MutRef<Box>) { b::n = 1; }
             medium(b as MutRef<Box>) { leaf(b); }
             long_way(b as MutRef<Box>) { medium(b); }
             short_way(b as MutRef<Box>) { leaf(b); }
             top(b as MutRef<Box>) (pure) {
                 long_way(b);
                 short_way(b);
             }
             main() {}",
        );
        let e = said
            .iter()
            .find(|d| d.code == codes::E6002)
            .expect("диагностика записи");
        assert!(
            e.notes
                .iter()
                .any(|n| n.contains("top → short_way → leaf")),
            "путь: {:?}",
            e.notes
        );
    }

    #[test]
    fn self_recursion_permuting_arguments_is_caught() {
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 rotate(a as MutRef<Box>, b as MutRef<Box>,
                        flag as bool) {
                     if flag {
                         a::n = 9;
                     } else {
                         rotate(b, a, true);
                     }
                 }
                 top(out as MutRef<Box>) (pure) {
                     local as mut Box = Box { n = 0 };
                     lv as MutRef<Box> = local.mut_ref();
                     rotate(lv, out, false);
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn self_recursion_and_mutual_recursion_with_own_arguments_stay_pure() {
        ok(
            "struct Box { n as mut int; }
             swap_ok(a as MutRef<Box>, b as MutRef<Box>,
                     flag as bool) {
                 if flag {
                     a::n = 9;
                 } else {
                     swap_ok(b, a, true);
                 }
             }
             even(a as MutRef<Box>, depth as int) {
                 if depth <= 0 {
                     a::n = 9;
                 } else {
                     odd(a, depth - 1);
                 }
             }
             odd(a as MutRef<Box>, depth as int) {
                 even(a, depth - 1);
             }
             main_ok() (pure) {
                 p as mut Box = Box { n = 0 };
                 q as mut Box = Box { n = 0 };
                 pv as MutRef<Box> = p.mut_ref();
                 qv as MutRef<Box> = q.mut_ref();
                 swap_ok(pv, qv, false);
                 even(pv, 4);
             }
             main() { main_ok(); }",
        );
    }

    #[test]
    fn mutual_recursion_reaching_foreign_argument_is_caught() {
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 even(a as MutRef<Box>, depth as int) {
                     if depth <= 0 {
                         a::n = 9;
                     } else {
                         odd(a, depth - 1);
                     }
                 }
                 odd(a as MutRef<Box>, depth as int) {
                     even(a, depth - 1);
                 }
                 top(out as MutRef<Box>) (pure) {
                     odd(out, 4);
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn three_way_mutual_recursion_and_equal_length_tiebreak_hold() {
        let said = diagnostics(
            "struct Box { n as mut int; }
             f1(a as MutRef<Box>, b as MutRef<Box>,
                c as MutRef<Box>, k as int) {
                 if k > 0 { f2(b, c, a, k - 1); }
             }
             f2(a as MutRef<Box>, b as MutRef<Box>,
                c as MutRef<Box>, k as int) {
                 f3(b, c, a, k);
             }
             f3(a as MutRef<Box>, b as MutRef<Box>,
                c as MutRef<Box>, k as int) {
                 if k == 0 { c::n = 7; return; }
                 f1(a, b, c, k - 1);
             }
             caller(ext as MutRef<Box>) (pure) {
                 l1 as mut Box = Box { n = 0 };
                 l2 as mut Box = Box { n = 0 };
                 r1 as MutRef<Box> = l1.mut_ref();
                 r2 as MutRef<Box> = l2.mut_ref();
                 f1(r1, ext, r2, 3);
             }
             main() {}",
        );
        let e = said
            .iter()
            .find(|d| d.code == codes::E6002)
            .expect("диагностика записи");
        assert!(
            e.notes.iter().any(|n| n.contains("caller → f1 → f2 → \
                                               f3")),
            "путь: {:?}",
            e.notes
        );

        let tie = diagnostics(
            "struct Box { n as mut int; }
             leaf_a(b as MutRef<Box>) { b::n = 1; }
             leaf_b(b as MutRef<Box>) { b::n = 2; }
             top(b as MutRef<Box>) (pure) {
                 leaf_b(b);
                 leaf_a(b);
             }
             main() {}",
        );
        let te = tie
            .iter()
            .find(|d| d.code == codes::E6002)
            .expect("диагностика равных путей");
        assert!(
            te.notes.iter().any(|n| n.contains("top → leaf_a")),
            "путь: {:?}",
            te.notes
        );
    }

    #[test]
    fn mir_cfg_branches_loops_methods_defaults_closures_and_forwarded_mutref() {
        // Conditional write inside CFG branch and loop back-edge.
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 branch_write(b as MutRef<Box>, flag as bool) (pure) {
                     if flag {
                         r as MutRef<Box> = b;
                         r::n = 1;
                     }
                 }
                 loop_forward(b as MutRef<Box>, limit as int) (pure) {
                     i as mut int = 0;
                     while i < limit {
                         tmp as MutRef<Box> = b;
                         if i == 2 {
                             tmp::n = i;
                         }
                         i = i + 1;
                     }
                 }
                 main() {}"
            ),
            vec![
                "contract `pure`: body touches the outside world",
                "contract `pure`: body touches the outside world",
            ]
        );

        // MutRef forwarded through multiple intermediate variables stays pure if never written.
        ok("struct Box { n as mut int; }
            read_fwd(b as MutRef<Box>) as int (pure) {
                r1 as MutRef<Box> = b;
                r2 as MutRef<Box> = r1;
                return r2::n;
            }
            main() {}");

        // Local MutRef forwarded through .then stays pure on own memory.
        ok("struct Box { n as mut int; }
            bump(b as MutRef<Box>) { b::n = b::n + 1; }
            local_then(y as ~int) as int (pure) {
                x as mut Box = Box { n = 0 };
                y.then { |v|
                    rx as MutRef<Box> = x.mut_ref();
                    bump(rx);
                    v
                }~;
                return x::n;
            }
            main() {}");

        // Constructor `make` owns its state (pure), method mutates state (E6002).
        ok("entity Counter {
                n as mut int = 0;
                make(start as int) as State (alloc, idempotent) {
                    return State { n = start };
                }
                mut state.bump() { state::n = state::n + 1; }
            }
            main() {}");
        assert_eq!(
            errors(
                "entity Counter {
                     n as mut int = 0;
                     mut state.bump() (pure) {
                         r as MutRef<Counter> = state.mut_ref();
                         r::n = r::n + 1;
                     }
                 }
                 main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );

        // Field default calling a mutating helper is caught through Op::Record.
        let default_diags = diagnostics(
            "pass(x as int) as int { return x; }
             unknown_writer() as int {
                 cb as (int) as int = pass;
                 return cb(1);
             }
             struct WithDefault { x as int = unknown_writer(); }
             build() as int (pure) {
                 w as WithDefault = WithDefault {};
                 return w::x;
             }
             main() {}",
        );
        assert!(
            default_diags.iter().any(|d| d.code == codes::E6002
                && d.message.contains("pure")
                && d.notes.iter().any(|n| n.contains("`write`"))),
            "{default_diags:?}"
        );

        // Nested function and closure forwarding MutRef.
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 outer(b as MutRef<Box>) (pure) {
                     inner(x as MutRef<Box>) {
                         y as MutRef<Box> = x;
                         y::n = 7;
                     }
                     inner(b);
                 }
                 main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );

        // Closure capture copy calling a mutating `copy()` method is caught via MIR.
        let copy_diags = diagnostics(
            "pass(x as int) as int { return x; }
             unknown_writer() as int {
                 cb as (int) as int = pass;
                 return cb(1);
             }
             struct Item {
                 n as int = 0;
                 state.copy() as Item {
                     v as int = unknown_writer();
                     return Item { n = state::n + v - v };
                 }
             }
             wrap(it as Item) as (() as int) (alloc, idempotent) {
                 return capture(it.copy()) () as int { return 1; };
             }
             main() {}",
        );
        assert!(
            copy_diags.iter().any(|d| d.code == codes::E6002
                && d.message.contains("idempotent")
                && d.notes.iter().any(|n| n.contains("`write`"))),
            "{copy_diags:?}"
        );
    }
}

mod arena_tests {
    use super::{fails_with, ok};

    #[test]
    fn an_arena_holds_and_reads() {
        ok("main() {
                arena(Resource::bytes(64), \"т\") { |a|
                    s as Span<int> = a.alloc(1);
                    v as ~int = s.get(0);
                    v.then { |x| fortis_print(\"{x}\"); }~;
                };
            }");
    }

    #[test]
    fn capacity_is_measured_in_bytes() {
        fails_with(
            "main() { arena(64, \"т\") { |a| }; }",
            "capacity has type `Resource`, not `i64`",
        );
        fails_with(
            "main() { arena(Resource::bytes(64), 1) { |a| }; }",
            "the site label is a string, but here it is `i64`",
        );
    }

    #[test]
    fn zeroed_takes_its_type_from_the_declaration() {
        ok("main() {
                arena(Resource::bytes(64), \"т\") { |a|
                    buf as MutSpan<u8> = a.alloc_zeroed(4);
                    buf.set(0, 1)~;
                };
            }");
        fails_with(
            "main() {
                 arena(Resource::bytes(64), \"т\") { |a|
                     a.alloc_zeroed(4)~;
                 };
             }",
            "zeros have nowhere to take their type from",
        );
    }

    #[test]
    fn a_read_only_view_refuses_writing() {
        fails_with(
            "main() {
                 arena(Resource::bytes(64), \"т\") { |a|
                     s as Span<int> = a.alloc(1);
                     s.set(0, 2)~;
                 };
             }",
            "`Span` cannot be written",
        );
    }

    #[test]
    fn a_view_has_no_text_form() {
        fails_with(
            "main() {
                 arena(Resource::bytes(64), \"т\") { |a|
                     s as Span<int> = a.alloc(1);
                     fortis_print(\"{s}\");
                 };
             }",
            "`Span<i64>` cannot be inserted into a string",
        );
    }

    #[test]
    fn the_arena_name_lives_only_in_its_body() {
        fails_with(
            "main() {
                 arena(Resource::bytes(64), \"т\") { |a| };
                 a.alloc(1)~;
             }",
            "is not declared",
        );
    }

    #[test]
    fn an_arena_value_frees_only_its_own_block() {
        for ty in ["List<int>", "Map<string, int>"] {
            let init =
                if ty.starts_with("Map") { "Map()" } else { "[]" };
            fails_with(
                &format!(
                    "main() {{
                         v as mut {ty} = {init};
                         arena(Resource::bytes(64), \"т\") {{ |a|
                             s as Span<{ty}> = a.alloc(v);
                         }};
                     }}"
                ),
                "an arena value holds heap memory",
            );
        }
        fails_with(
            "struct S<T> { fs as List<T>; }
             main() {
                 arena(Resource::bytes(64), \"т\") { |a|
                     s as Span<S<int>> = a.alloc(S { fs = [1] });
                 };
             }",
            "an arena value holds heap memory",
        );
        fails_with(
            "struct S { text as string; }
             main() {
                 arena(Resource::bytes(64), \"т\") { |a|
                     s as Span<S> = a.alloc(S { text = \"т\" });
                 };
             }",
            "an arena value holds heap memory",
        );
        fails_with(
            "main() {
                 n as int = 1;
                 f as (int) as int =
                     capture(n) (x as int) as int { x + n };
                 arena(Resource::bytes(64), \"т\") { |a|
                     s as Span<List<(int) as int>>
                         = a.alloc([f]);
                 };
             }",
            "an arena value holds a function that may capture",
        );
    }

    #[test]
    fn an_arena_takes_flat_values_and_strings() {
        ok("struct P { a as int; b as u8; }
            main() {
                opt as ~string = \"\";
                arena(Resource::bytes(128), \"т\") { |a|
                    n as Span<int> = a.alloc(42);
                    p as Span<P> = a.alloc(P { a = 1, b = 2 });
                    s as Span<string> = a.alloc(\"x\");
                    q as Span<~string> = a.alloc(opt);
                    g as Span<() as int (no_capture)> =
                        a.alloc(() as int { 1 });
                };
            }");
    }
}

mod escape_tests {
    use super::{fails_with, ok};
    use crate::{carries_view, HashMap, IntWidth, Tables, Ty};

    #[test]
    fn a_scalar_leaves_freely() {
        ok("main() {
                n as int = arena(Resource::bytes(64), \"т\") { |a|
                    b as MutSpan<int> = a.alloc_zeroed(4);
                    b::len
                };
                fortis_print(\"{n}\");
            }");
    }

    #[test]
    fn a_view_does_not() {
        fails_with(
            "main() {
                 s as Span<int> =
                     arena(Resource::bytes(64), \"т\") {
                         |a| a.alloc(1)
                     };
             }",
            "does not outlive the arena",
        );
    }

    #[test]
    fn a_view_hidden_in_a_wrapper_does_not_either() {
        let none = HashMap::new();
        let nothing = crate::Payloads::new();
        let empty = HashMap::new();
        let tables = Tables {
            enums: &empty,
            types: &none,
            payloads: &nothing,
        };
        let view = |t: &Ty| carries_view(t, &tables);
        assert!(view(&Ty::Span(Box::new(Ty::Bool))));
        assert!(view(&Ty::optional(Ty::MutSpan(Box::new(
            Ty::Int(IntWidth::signed(64))
        )))));
        assert!(view(&Ty::List(Box::new(Ty::Span(Box::new(
            Ty::Bool
        ))))));
        assert!(view(&Ty::Arena));
        assert!(!view(&Ty::Bool));
    }

    #[test]
    fn a_view_hidden_in_a_field_does_not_either() {
        fails_with(
            "struct Keeper {
                 seen as Span<int>;
             }

             main() {
                 k as Keeper =
                     arena(Resource::bytes(64), \"т\") {
                         |a| Keeper { seen = a.alloc(1) }
                     };
             }",
            "`Keeper` does not outlive the arena",
        );
    }

    #[test]
    fn a_struct_without_a_view_leaves_freely() {
        ok("struct Count {
                n as int;
            }

            main() {
                c as Count = arena(Resource::bytes(64), \"т\") {
                    |a| b as MutSpan<int> = a.alloc_zeroed(4);
                        Count { n = b::len }
                };
                fortis_print(\"{c::n}\");
            }");
    }

    #[test]
    fn a_cell_handle_is_not_a_view() {
        ok("cell Worker {
                n as mut int;

                make() as State {
                    State { n = 0 }
                }
            }

            main() {
                w as Cell<Worker> = create Worker();
                w.drain();
            }");
    }

    #[test]
    fn a_view_behind_a_type_argument_does_not_leave_either() {
        fails_with(
            "struct Box<T> { x as T; }

             main() {
                 b as Box<Span<int>> =
                     arena(Resource::bytes(64), \"т\") {
                         |a| Box { x = a.alloc(1) }
                     };
             }",
            "`Box<Span<i64>>` does not outlive the arena",
        );
    }

    #[test]
    fn a_view_in_a_variant_payload_does_not_leave_either() {
        fails_with(
            "enum E { x(s as Span<int>) }

             main() {
                 e as E = arena(Resource::bytes(64), \"т\") {
                     |a| E::x { s = a.alloc(1) }
                 };
             }",
            "`E` does not outlive the arena",
        );
    }

    #[test]
    fn a_view_written_into_a_place_from_outside_is_an_escape() {
        fails_with(
            "main() {
                 xs as mut List<Span<int>> = [];
                 arena(Resource::bytes(64), \"т\") { |a|
                     xs.push(a.alloc(1));
                 };
             }",
            "`Span<i64>` does not outlive the arena: place `xs` is \
             declared outside",
        );
        fails_with(
            "main() {
                 m as mut Map<string, Span<int>> = Map();
                 arena(Resource::bytes(64), \"т\") { |a|
                     m.put(\"x\", a.alloc(1));
                 };
             }",
            "`Span<i64>` does not outlive the arena: place `m` is \
             declared outside",
        );
    }

    #[test]
    fn a_return_inside_the_arena_returns_and_takes_no_view_out() {
        ok("first() as int {
                arena(Resource::bytes(16), \"т\") { |a|
                    s as Span<int> = a.alloc(7);
                    return s.get(0).or(0);
                };
            }
            main() { fortis_print(\"{first()}\"); }");
        fails_with(
            "take(fallback as Span<int>) as Span<int> {
                 arena(Resource::bytes(16), \"т\") { |a| return a.alloc(7); };
                 return fallback;
             }
             main() { }",
            "`Span<i64>` does not outlive the arena: `return` takes \
             it outside",
        );
    }

    #[test]
    fn a_view_written_into_a_place_from_inside_is_fine() {
        ok("main() {
                arena(Resource::bytes(64), \"т\") { |a|
                    ys as mut List<Span<int>> = [];
                    ys.push(a.alloc(1));
                    fortis_print(\"{ys.len()}\");
                };
            }");
    }

    #[test]
    fn a_ring_in_a_type_answers_instead_of_falling() {
        ok("enum E { x(n as List<E>) }

            cell C {
                n as mut int = 0;

                make() as State {
                    State { n = 0 }
                }

                mut state.take(e as E) {
                    state::n = 1;
                }
            }

            main() {
                c as Cell<C> = create C();
                c.drain();
            }");
    }
}

mod cell_tests {
    use super::{fails_with, ok};

    const CELL: &str = "cell Counter {
                            count as mut int = 0;
                            make(start as int) as State {
                                State { count = start }
                            }
                            state.current() as int {
                                return state::count;
                            }
                        }
                       ";

    #[test]
    fn an_area_is_built_by_word() {
        ok(&format!(
            "{CELL}main() {{
                 c as Cell<Counter> = create Counter(5);
                 fortis_print(\"есть\");
             }}"
        ));
    }

    #[test]
    fn a_field_stays_inside() {
        fails_with(
            &format!(
                "{CELL}main() {{
                     c as Cell<Counter> = create Counter(1);
                     fortis_print(\"{{c::count}}\");
                 }}"
            ),
            "field `count` lives inside `Counter`",
        );
    }

    #[test]
    fn a_handler_is_not_called_from_outside() {
        fails_with(
            &format!(
                "{CELL}main() {{
                     c as Cell<Counter> = create Counter(1);
                     fortis_print(\"{{c.current()}}\");
                 }}"
            ),
            "`current` is a handler of `Counter`",
        );
    }

    #[test]
    fn an_object_crosses_the_border_by_move() {
        fails_with(
            "entity Shared { n as mut int; }
             cell Worker {
                 seen as mut int = 0;
                 mut state.take(s as Shared) { state::seen = 1; }
             }
             main() {
                 w as Cell<Worker> = create Worker();
                 s as Shared = Shared { n = 1 };
                 w.post().take(s);
                 w.post().take(s);
                 w.drain();
             }",
            "value was moved; name still needed",
        );
        ok("entity Shared { n as mut int; }
            cell Worker {
                seen as mut int = 0;
                mut state.take(s as Shared) { state::seen = 1; }
            }
            main() {
                w as Cell<Worker> = create Worker();
                s as Shared = Shared { n = 1 };
                w.post().take(s);
                w.drain();
            }");
        ok("struct Point { x as int; }
            cell Worker {
                seen as mut int = 0;
                mut state.take(p as Point) { state::seen = p::x; }
            }
            main() { w as Cell<Worker> = create Worker(); }");
    }

    #[test]
    fn a_reference_does_not_cross_into_a_cell() {
        let src = "entity Shared { n as mut int; }
             cell Worker {
                 seen as mut int = 0;
                 mut state.take(s as Ref<Shared>) { state::seen = s::n; }
             }
             main() { }";
        fails_with(src, "a reference does not cross into a cell");
        let notes: Vec<String> = super::diagnostics(src)
            .into_iter()
            .flat_map(|d| d.notes)
            .collect();
        assert!(
            notes.iter().any(|n| n.contains("parameter `Shared`")),
            "{notes:?}"
        );
    }

    #[test]
    fn a_constructor_argument_also_crosses_by_move() {
        fails_with(
            "entity Shared { n as mut int; }
             cell Worker {
                 keep as Shared;
                 make(s as Shared) as State { State { keep = s } }
             }
             main() {
                 x as Shared = Shared { n = 1 };
                 w as Cell<Worker> = create Worker(x);
                 fortis_print(\"{x::n}\");
                 w.drain();
             }",
            "value was moved; name still needed",
        );
        ok("entity Shared { n as mut int; }
            cell Worker {
                keep as Shared;
                make(s as Shared) as State { State { keep = s } }
            }
            main() {
                x as Shared = Shared { n = 1 };
                w as Cell<Worker> = create Worker(x);
                w.drain();
            }");
    }

    #[test]
    fn create_builds_areas_only() {
        fails_with(
            "entity Box {
                 n as int;
                 make(n as int) as State { State { n = n } }
             }
             main() { b as Cell<Box> = create Box(1); }",
            "unknown type",
        );
    }

    #[test]
    fn a_leaving_make_makes_create_optional() {
        fails_with(
            "cell Account {
                 money as mut int;
                 make(start as int) as ~State {
                     s as ~int = start;
                     checked as ~int = s.when { |v| v >= 0 };
                     State { money = checked.or_return() }
                 }
             }
             main() {
                 a as Cell<Account> = create Account(-1);
                 fortis_print(\"готово\");
             }",
            "may be absent where `Cell<Account>` is required",
        );
    }
}

mod message_tests {
    use super::{fails_with, ok};

    const COUNTER: &str = "cell Counter {
                             count as mut int = 0;
                             make(start as int) as State {
                                 State { count = start } }
                             mut state.bump(n as int) {
                                 state::count =
                                     state::count + n; }
                             state.current() as int {
                                 return state::count; } }
                          ";

    #[test]
    fn a_message_goes_and_an_answer_comes_back() {
        ok(&format!(
            "{COUNTER}main() {{
                 c as Cell<Counter> = create Counter(5);
                 c.post().bump(3);
                 n as int = c.ask().current();
                 fortis_print(\"{{n}}\");
             }}"
        ));
    }

    #[test]
    fn writing_into_a_cell_says_the_truth() {
        for handle in ["Cell<Counter>", "mut Cell<Counter>"] {
            fails_with(
                &format!(
                    "{COUNTER}main() {{
                         c as {handle} = create Counter(5);
                         c::count = 9;
                     }}"
                ),
                "is changed by its cell",
            );
        }
    }

    #[test]
    fn a_post_refuses_an_answer() {
        fails_with(
            &format!(
                "{COUNTER}main() {{
                     c as Cell<Counter> = create Counter(5);
                     c.post().current();
                 }}"
            ),
            "`post` takes no answer, but handler `Counter.current` \
             gives one",
        );
    }

    #[test]
    fn an_ask_needs_one() {
        let said = super::errors(&format!(
            "{COUNTER}main() {{
                 c as Cell<Counter> = create Counter(5);
                 n as int = c.ask().bump(1);
             }}"
        ));
        assert_eq!(
            said,
            ["handler `Counter.bump` gives no answer, but `ask` \
              expects one"]
        );
    }

    #[test]
    fn a_post_refuses_an_answering_handler() {
        fails_with(
            "cell C { n as int = 0; make() as State { State { } }
                      state.beep() as ~int { nothing as List<int> = [];
                      return nothing.first(); } }
             main() { c as Cell<C> = create C(); c.post().beep(); }",
            "`post` takes no answer",
        );
    }

    #[test]
    fn an_ask_carries_the_absence_to_the_sender() {
        fails_with(
            "cell C { n as int = 0; make() as State { State { } }
                      state.get() as ~int { nothing as List<int> = [];
                      return nothing.first(); } }
             main() { c as Cell<C> = create C();
                      n as int = c.ask().get(); }",
            "may be absent where `i64` is required",
        );
    }

    #[test]
    fn a_message_needs_a_cell_and_a_handler() {
        fails_with(
            "main() { x as int = 1; x.post().bump(); }",
            "`post` takes a cell, but this is `i64`",
        );
        fails_with(
            &format!(
                "{COUNTER}main() {{
                     c as Cell<Counter> = create Counter(5);
                     c.post().nope();
                 }}"
            ),
            "`Counter` has no handler `nope`",
        );
        fails_with(
            "main() { x as int = 1; x.post(); }",
            "is sent to a cell handler",
        );
    }
}

mod drain_tests {
    use super::{fails_with, ok};

    #[test]
    fn only_a_cell_can_be_stopped() {
        fails_with(
            "main() { x as int = 1; x.drain(); }",
            "only a cell can be stopped, but this is `i64`",
        );
        ok("cell C { n as int = 0; make() as State { State { } } }
            main() { c as Cell<C> = create C(); c.drain(); }");
    }
}

mod atomic_tests {
    use crate::codes::{E6001, E6002, E6003, E6007};
    use super::{diagnostics, fails_with, ok};

    const LOG: &str = "cell Log {
        state.hit(n as int) { fortis_print(\"{n}\"); }
        state.tick() {}
        state.ready() as bool { return true; }
    }";

    fn in_transaction(body: &str) -> String {
        format!(
            "{LOG}
             cell Worker {{
                 atomic state.run(log as Addr<Log>) as ~int {{
                     {body}
                     return 1;
                 }}
             }}
             main() {{}}"
        )
    }

    fn in_match(body: &str) -> String {
        format!("match true {{ true => {{ {body} }}, false => {{}}
                 }};")
    }

    fn message_bodies(statement: &str) -> [String; 7] {
        [
            statement.to_string(),
            in_match(statement),
            format!("arena(Resource::bytes(8), \"s\") {{ |_a| {statement} }};"),
            format!("x as ~int = 1; x.then {{ |_v| {statement} }}~;"),
            format!("if true {{ {statement} }}"),
            format!("while false {{ {statement} }}"),
            format!("for _i in 0..1 {{ {statement} }}"),
        ]
    }

    #[test]
    fn immediate_messages_in_a_transaction_are_rejected_at_any_depth() {
        for (statement, effect) in [
            ("log.post().tick();", "`post`"),
            ("log.drain();", "`drain`"),
            ("if log.ask().ready() {}", "`ask`"),
        ] {
            for body in message_bodies(statement)
                .into_iter()
                .chain([format!("~{{ {statement} }}")])
            {
                let said = diagnostics(&in_transaction(&body));
                let code = if effect == "`ask`" { E6003 } else { E6007 };
                let message = format!("not allowed in a transaction: \
                                       {effect}");
                let count = said
                    .iter()
                    .filter(|d| d.code == code && d.message == message)
                    .count();
                assert_eq!(count, 1, "{body}: {said:?}");
            }
        }
    }

    #[test]
    fn message_effects_are_required_at_any_depth() {
        for (statement, facts) in [
            ("log.post().tick();", &["conc", "panic"][..]),
            ("log.drain();", &["conc", "wait", "panic"][..]),
        ] {
            for body in message_bodies(statement)
                .into_iter()
                .chain([format!("~{{ {statement} }}")])
            {
                let said = diagnostics(&format!(
                    "{LOG}
                     run(log as Addr<Log>) as ~int () {{
                         {body}
                         return 1;
                     }}
                     main() {{}}"
                ));
                for fact in facts {
                    let message = format!("effect `{fact}` is not \
                                           declared");
                    let count = said
                        .iter()
                        .filter(|d| d.code == E6001 && d.message == message)
                        .count();
                    assert_eq!(count, 1, "{body} / {fact}: {said:?}");
                }
            }
        }
    }

    #[test]
    fn an_emit_requires_alloc_in_its_declared_effects() {
        let said = diagnostics(&format!(
            "{LOG}
             run(a as Addr<Log>) (conc, panic) {{
                 emit a.hit(1);
             }}
             main() {{}}"
        ));
        assert!(
            said.iter().any(|d| d.code == E6001
                && d.message.contains("alloc")),
            "{said:?}"
        );
        let no_alloc = diagnostics(&format!(
            "{LOG}
             send(a as Addr<Log>) (no_alloc) {{
                 emit a.hit(1);
             }}
             main() {{}}"
        ));
        assert!(
            no_alloc.iter().any(|d| d.code == E6002),
            "{no_alloc:?}"
        );
    }

    #[test]
    fn deferred_handler_effects_are_allowed_at_any_depth() {
        for body in message_bodies("emit log.hit(1);") {
            ok(&in_transaction(&body));
        }
    }

    #[test]
    fn deferred_arguments_are_checked_inside_the_transaction() {
        let body = in_match("emit log.hit(next());");
        let said = diagnostics(&format!(
            "{} next() as int {{ fortis_print(\"{{1}}\"); return 1; }}",
            in_transaction(&body)
        ));
        assert_eq!(said.len(), 1, "{said:?}");
        assert_eq!(said[0].code, E6007);
        assert!(said[0].notes.iter().any(|n| n.contains("next")), "{said:?}");
    }

    #[test]
    fn uncalled_functions_have_their_own_message_effects() {
        let statements = "helper(log as Addr<Log>) {
                          log.post().tick(); }
             _unused as (Addr<Log>) as () =
                 (log as Addr<Log>) { log.post().tick(); };";
        for body in [statements.to_string(), in_match(statements)] {
            ok(&in_transaction(&body));
            ok(&format!("{LOG} run() () {{ {body} }} main() {{}}"));
        }
    }

    #[test]
    fn a_turn_leaves_no_trace_it_cannot_undo() {
        for (body, why) in [
            ("fortis_print(\"след\"); state::n = 1;", "an I/O call"),
            ("me.post().bump(); state::n = 1;", "`post`"),
            ("me.drain(); state::n = 1;", "`drain`"),
            (
                "me.ask().count().or(0)~; state::n = 1;",
                "`ask`",
            ),
        ] {
            fails_with(
                &format!(
                    "cell C {{ n as mut int = 0;
                               make() as State {{ State {{ }} }}
                               mut state.bump() {{ state::n = 2; }}
                               state.count() as ~int {{ return state::n; }}
                               atomic mut state.go(me as Addr<C>)
                                   {{ {body} }} }}
                     main() {{ c as Cell<C> = create C();
                               c.post().go(&c); }}"
                ),
                &format!("not allowed in a transaction: {why}"),
            );
        }
    }

    #[test]
    fn an_emit_belongs_to_a_turn() {
        fails_with(
            "cell C { n as mut int = 0;
                      make() as State { State { } }
                      mut state.bump() { state::n = 1; }
                      mut state.go(me as Addr<C>) { emit me.bump(); } }
             main() { c as Cell<C> = create C(); c.post().go(&c); }",
            "`emit` exists only inside a transaction",
        );
        ok("cell C { n as mut int = 0;
                    make() as State { State { } }
                    mut state.bump() { state::n = 1; }
                    atomic mut state.go(me as Addr<C>) { emit me.bump(); } }
            main() { c as Cell<C> = create C(); c.post().go(&c); }");
    }

    #[test]
    fn only_a_cell_makes_a_transaction() {
        for kind in ["entity", "struct"] {
            fails_with(
                &format!(
                    "{kind} T {{ n as mut int = 0;
                                 atomic mut state.go()
                                     {{ state::n = 1; }} }}
                     main() {{ }}"
                ),
                "a transaction belongs to a cell, but `T` is",
            );
        }
    }

    #[test]
    fn a_turn_leaves_no_trace_through_a_call_either() {
        fails_with(
            "cell Box { make() as State { State { } }
                        atomic state.tick() as int { return hidden(); } }
             hidden() as int { fortis_print(\"тут\"); return 1; }
             main() { b as Cell<Box> = create Box(); }",
            "not allowed in a transaction: a call leaves a trace",
        );
        ok("cell Log { make() as State { State { } } mut state.add() {
            fortis_print(\"запись\"); } }
            cell Box {
                log as Addr<Log>;
                make(l as Addr<Log>) as State { State { log = l } }
                atomic state.tick() as int { emit state::log.add();
                                       return 1; }
            }
            main() { l as Cell<Log> = create Log(); }");
    }

    #[test]
    fn an_ask_statement_is_an_action() {
        fails_with(
            "cell Counter {
                 n as mut int = 0;
                 mut state.bump() { state::n += 1; }
                 state.get() as int { return state::n; }
             }
             main() {
                 c as Cell<Counter> = create Counter();
                 c.ask().bump();
             }",
            "handler `Counter.bump` gives no answer, but `ask` expects one",
        );
        ok("cell Counter {
                n as mut int = 0;
                mut state.bump() { state::n += 1; }
                state.get() as int { return state::n; }
            }
            main() {
                c as Cell<Counter> = create Counter();
                c.ask().get();
            }");
        fails_with(
            "enum Closed { now }
             cell Counter {
                 state.take() as () ~ Closed { return ~Closed::now; }
             }
             main() {
                 c as Cell<Counter> = create Counter();
                 c.ask().take();
             }",
            "the absence is thrown away",
        );
    }

    #[test]
    fn a_question_in_a_header_is_named_once() {
        let said = super::errors(
            "cell O { make() as State { State { } } state.ready() as bool {
             return true; } }
             cell B { n as mut int = 0;
                      make() as State { State { } }
                      atomic mut state.go(o as Addr<O>) {
                          if o.ask().ready() { state::n = 1; }
                      } }
             main() { }",
        );
        assert_eq!(said, ["not allowed in a transaction: `ask`"]);
    }
}

mod proof_tests {
    use super::{fails_with, ok};

    #[test]
    fn a_condition_is_a_bool() {
        fails_with(
            "test t { assert 1; }",
            "`assert` checks a `bool`, but this is `i64`",
        );
        fails_with(
            "scenario s { invariant \"да\"; }",
            "`invariant` checks a `bool`, but this is `string`",
        );
    }

    #[test]
    fn an_invariant_needs_steps_after_it() {
        fails_with(
            "test t { c as int = 1; invariant c == 1; }",
            "`invariant` only appears in a scenario",
        );
        ok("scenario s { c as int = 1; invariant c == 1; }");
    }

    #[test]
    fn an_invariant_is_refused_at_any_depth() {
        fails_with(
            "test t { c as int = 1;
                      if c == 1 { invariant c == 1; } }",
            "`invariant` only appears in a scenario",
        );
    }

    #[test]
    fn a_file_of_proofs_needs_no_main() {
        ok("test t { assert 2 + 2 == 4; }");
        fails_with(
            "other() { }",
            "the program has no `main` function",
        );
    }

    #[test]
    fn two_proofs_do_not_share_a_name() {
        fails_with(
            "test t { assert true; }
             test t { assert true; }",
            "is taken in this scope",
        );
    }

    #[test]
    fn a_check_gives_no_result() {
        for kind in ["test", "scenario"] {
            let src = format!("{kind} t {{ return 1; }}");
            fails_with(&src, "a check gives no result");
            let notes: Vec<String> = super::diagnostics(&src)
                .into_iter()
                .flat_map(|d| d.notes)
                .collect();
            assert!(
                notes.iter().all(|n| !n.contains("`as`")),
                "{notes:?}"
            );
            ok(&format!("{kind} t {{ return; }}"));
        }
    }

    #[test]
    fn a_proof_body_is_an_ordinary_body() {
        fails_with(
            "test t { a as int = \"текст\"; }",
            "declared type `i64`, but the value has type `string`",
        );
        fails_with(
            "test t { assert nope(); }",
            "function `nope` is not declared",
        );
    }
}

mod constants {
    use super::{errors, fails_with, ok};

    #[test]
    fn a_constant_is_a_value_like_any_other() {
        ok("const MAX as int = 3;
            main() { fortis_print(\"{MAX}\"); }");
    }

    #[test]
    fn a_constant_may_lean_on_one_declared_above_it() {
        ok("const BASE as int = 10;
            const DOUBLE as int = BASE + BASE;
            main() { fortis_print(\"{DOUBLE}\"); }");
    }

    #[test]
    fn a_constant_may_not_lean_on_one_declared_below() {
        fails_with(
            "const A as int = B;
             const B as int = 1;
             main() { }",
            "`B` is not a constant declared above",
        );
    }

    #[test]
    fn a_constant_name_shouts() {
        fails_with(
            "const small as int = 1;
             main() { }",
            "written in capitals",
        );
    }

    #[test]
    fn a_constant_is_not_written_into() {
        assert!(!errors(
            "const MAX as int = 3;
                     main() { MAX = 4; }"
        )
        .is_empty());
    }

    #[test]
    fn only_a_declared_pure_function_is_called_before_the_run() {
        fails_with(
            "double(n as int) as int { return n * 2; }
             const TWICE as int = double(2);
             main() { }",
            "`double` is not declared `pure`",
        );
        ok("double(n as int) as int (pure) { return n * 2; }
            const TWICE as int = double(2);
            main() { fortis_print(\"{TWICE}\"); }");
    }

    #[test]
    fn a_direct_call_declares_pure() {
        fails_with(
            "noisy(n as int) as int { fortis_print(\"шум\"); return n; }
             const N as int = noisy(1); main() { }",
            "`noisy` is not declared `pure`",
        );
    }

    #[test]
    fn what_needs_the_world_is_not_a_constant() {
        fails_with(
            "const PLACES as List<int> = [1, 2];
             main() { }",
            "is not computed before run",
        );
    }
}

mod primitive_tests {
    use super::{errors, fails_with, ok};

    #[test]
    fn the_table_covers_the_nineteen_primitives() {
        let names = [
            "fortis_print",
            "fortis_write",
            "fortis_print_error",
            "fortis_write_error",
            "fortis_debug",
            "fortis_log",
            "fortis_read_line",
            "fortis_utf8_byte_len",
            "fortis_utf8_byte_at",
            "fortis_utf8_char_at",
            "fortis_utf8_from_bytes",
            "fortis_ieee_div_f64",
            "fortis_ieee_sqrt_f64",
            "fortis_parse_f64",
            "fortis_stdin_byte",
            "fortis_stdin_char",
            "fortis_resource_bytes",
            "fortis_pool_next_id",
            "fortis_stale_handle",
        ];
        for name in names {
            assert!(crate::primitive(name).is_some(), "{name}");
        }
        assert_eq!(crate::builtins().len(), 19);
    }

    #[test]
    fn a_flat_literal_is_a_static_view() {
        ok("takes(s as Ref<string>) as int { return s.len(); }
            main() { fortis_print(\"{takes(\"abc\")}\"); }");
    }

    #[test]
    fn a_flat_literal_fits_a_primitive() {
        ok("main() {
            n as int = fortis_utf8_byte_len(\"abc\");
            b as u8 = fortis_utf8_byte_at(\"abc\", 1).or(0);
            fortis_print(\"{n}\"); fortis_print(\"{b}\");
        }");
    }

    #[test]
    fn a_variable_is_not_a_primitive_view() {
        fails_with(
            "main() { s as string = \"abc\";
             n as int = fortis_utf8_byte_len(s); fortis_print(\"{n}\"); }",
            "argument of type `string`, but `Ref<string>` is needed",
        );
    }

    #[test]
    fn a_variable_is_not_a_static_view() {
        fails_with(
            "takes(s as Ref<string>) as int { return s.len(); }
             main() { a as string = \"abc\"; fortis_print(\"{takes(a)}\"); }",
            "argument of type `string`, parameter `Ref<string>`",
        );
    }

    #[test]
    fn an_interpolation_is_not_a_static_view() {
        fails_with(
            "takes(s as Ref<string>) as int { return s.len(); }
             main() { n as int = 7; fortis_print(\"{takes(\"n={n}\")}\"); }",
            "argument of type `string`, parameter `Ref<string>`",
        );
    }

    #[test]
    fn utf8_reading_is_pure_and_takes_no_memory() {
        ok("len(text as Ref<string>) as int (pure, no_alloc)
            { return fortis_utf8_byte_len(text); } main() {}");
    }

    #[test]
    fn from_bytes_allocates_and_says_so() {
        assert_eq!(
            errors(
                "make(xs as List<u8>) as ~string (no_alloc)
                 { return fortis_utf8_from_bytes(xs); } main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn alloc_is_the_word_for_primitive_memory() {
        ok("make(xs as List<u8>) as ~string (alloc)
            { return fortis_utf8_from_bytes(xs); } main() {}");
        ok("get(limit as Resource) as ~(~string) (io, alloc)
            { return fortis_read_line(limit); } main() {}");
    }

    #[test]
    fn reading_a_line_touches_the_world() {
        fails_with(
            "get(limit as Resource) as ~(~string) (pure)
             { return fortis_read_line(limit); } main() {}",
            "contract `pure`: body touches the outside world",
        );
    }

    #[test]
    fn from_bytes_takes_the_list() {
        fails_with(
            "main() {
                 xs as List<u8> = [65];
                 s as string = fortis_utf8_from_bytes(xs).or(\"\");
                 fortis_print(\"{xs.len()}\");
             }",
            "value was moved; name still needed",
        );
    }
}

mod capability_tests {
    use super::{errors, fails_with, ok};

    #[test]
    fn a_reference_to_a_substituted_function_is_refused() {
        fails_with(
            "inc(x as int) as int (pure) { x }
             peek<T>(x as T) {
                 view as Ref<T> = x.ref();
             }
             main() { f as (int) as int = inc; peek(f); }",
            "a reference to a function value is not allowed",
        );
    }

    #[test]
    fn a_reference_to_a_substituted_scalar_is_refused() {
        fails_with(
            "peek<T>(x as T) {
                 view as Ref<T> = x.ref();
             }
             main() { peek(1); }",
            "is copied by reading",
        );
    }

    #[test]
    fn a_mutable_reference_to_a_substituted_value_is_refused() {
        fails_with(
            "inc(x as int) as int (pure) { x }
             cur<T>(x as mut T) {
                 v as MutRef<T> = x.mut_ref();
             }
             main() {
                 f as (int) as int = inc;
                 cur(f);
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "cur<T>(x as mut T) {
                 v as MutRef<T> = x.mut_ref();
             }
             main() {
                 n as mut int = 1;
                 cur(n);
             }",
            "is copied by reading",
        );
    }

    #[test]
    fn a_mutable_pointer_to_a_substituted_function_is_refused() {
        fails_with(
            "ptr<T>(p as *mut T) {
             }
             main() {
                 f as () as int = () as int { 1 };
                 ptr(&mut f);
             }",
            "a pointer to a function value is not allowed",
        );
    }

    #[test]
    fn a_pointer_to_a_substituted_function_is_refused() {
        fails_with(
            "peek<T>(p as *T) {
             }
             main() {
                 f as () as int = () as int { 1 };
                 peek(&f);
             }",
            "a pointer to a function value is not allowed",
        );
        ok("peek<T>(p as *T) {
            }
            main() {
                n as int = 1;
                peek(&n);
            }");
    }

    #[test]
    fn an_element_reference_to_a_function_is_refused() {
        let said = errors(
            "inc(x as int) as int (pure) { x }
             main() {
                 f as (int) as int = inc;
                 xs as List<(int) as int> = [f];
                 view as Ref<List<(int) as int>> = xs.ref();
                 r as int = view.at(0).then { |g| g(1) }.or(0);
                 fortis_print(\"{r}\");
             }",
        );
        assert!(
            said.iter()
                .any(|m| m.contains(
                    "a reference to a function value is not allowed"
                )),
            "{said:?}"
        );
    }

    #[test]
    fn an_effect_is_not_a_contract_word_on_a_type() {
        let said = errors(
            "main() {
                 f as (int) as int (alloc) = (x as int) as int { x };
                 fortis_print(\"{f(1)}\");
             }",
        );
        assert!(
            said.iter()
                .any(|m| m.contains("`alloc` is an effect, not a")) ,
            "{said:?}"
        );
        assert!(
            said.iter().all(|m| !m.contains("unknown type")),
            "{said:?}"
        );
        fails_with(
            "main() {
                 f as (int) as int (nonsense) = (x as int) as int { x
                 };
                 fortis_print(\"{f(1)}\");
             }",
            "unknown contract word `nonsense`",
        );
    }

    #[test]
    fn presence_check_over_list_of_functions_is_refused() {
        fails_with(
            "inc(x as int) as int (pure) { x + 1 }
             main() {
                 f as (int) as int = inc;
                 xs as List<(int) as int> = [f];
                 view as Ref<List<(int) as int>> = xs.ref();
                 r as bool = view.at(0).then { |_g| true }.or(false);
                 fortis_print(\"{r}\");
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "inc(x as int) as int (pure) { x + 1 }
             has_first<T>(view as Ref<List<T>>) as bool {
                 return view.at(0).then { |_g| true }.or(false);
             }
             main() {
                 f as (int) as int = inc;
                 xs as List<(int) as int> = [f];
                 view as Ref<List<(int) as int>> = xs.ref();
                 fortis_print(\"{has_first(view)}\");
             }",
            "a reference to a function value is not allowed",
        );
    }

    #[test]
    fn optional_function_and_scalar_refs_agree_before_and_after_substitution() {
        fails_with(
            "main() {
                 k as int = 2;
                 f as ~(() as int) = capture(k) () as int { k };
                 r as Ref<~(() as int)> = f.ref();
                 shown as bool = r.then { |_v| true }.or(false);
                 fortis_print(\"{shown}\");
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "peek<T>(x as ~T) as bool {
                 r as Ref<~T> = x.ref();
                 return r.then { |_v| true }.or(false);
             }
             main() {
                 k as int = 2;
                 f as ~(() as int) = capture(k) () as int { k };
                 fortis_print(\"{peek(f)}\");
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "peek<T>(x as ~T) as bool {
                 r as Ref<~T> = x.ref();
                 return r.then { |_v| true }.or(false);
             }
             main() {
                 n as ~int = 5;
                 fortis_print(\"{peek(n)}\");
             }",
            "is copied by reading",
        );
    }

    #[test]
    fn uncalled_nested_or_anonymous_fn_in_atomic_is_allowed() {
        ok("cell C {
                n as mut int;
                make() as State { State { n = 0 } }
                atomic state.keep(x as int) as int {
                    helper(cb as () as int) as int { cb() }
                    _unused as ((() as int) as int) =
                        (cb as () as int) as int { cb() };
                    return state::n + x;
                }
            }
            main() {}");
    }

    #[test]
    fn contract_words_in_field_default_and_const_are_checked() {
        fails_with(
            "struct S {
                 f as () as int = () as int {
                     g as (int) as int (alloc) = (x as int) as int { x
                     };
                     g(1)
                 };
             }
             main() {}",
            "`alloc` is an effect, not a",
        );
        fails_with(
            "struct S {
                 f as () as int = () as int {
                     g as (int) as int (nonsense) = (x as int) as int
                     { x };
                     g(1)
                 };
             }
             main() {}",
            "unknown contract word `nonsense`",
        );
        fails_with(
            "const N as int = (() as int (pure) {
                 g as (int) as int (alloc) = (x as int) as int (pure)
                 { x };
                 g(1)
             })();
             main() {}",
            "`alloc` is an effect, not a",
        );
    }

    #[test]
    fn specialization_from_test_and_nested_fn_param_ref_are_checked() {
        fails_with(
            "peek<T>(x as T) {
                 v as Ref<T> = x.ref();
             }
             test from_test {
                 f as () as int = () as int { 1 };
                 peek(f);
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "use_cb<T>(_x as T) {
                 _cb as (Ref<T>) as int = (_r as Ref<T>) as int { 1 };
             }
             main() {
                 f as () as int = () as int { 1 };
                 use_cb(f);
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "use_cb<T>(_x as T) {
                 _cb as (Ref<T>) as int = (_r as Ref<T>) as int { 1 };
             }
             main() { use_cb(1); }",
            "is copied by reading",
        );
    }

    #[test]
    fn closure_env_cost_matches_packed_slot_layout() {
        use crate::Size;
        let env_size = |src: &str| -> Size {
            let file = fortis_diagnostics::SourceFile::new(0, "t.ft", src);
            let mut sink = fortis_diagnostics::Sink::new();
            let tokens = fortis_lexer::Lexer::new(&file, &mut sink).tokenize();
            let program = fortis_parser::parse(tokens, &mut sink);
            crate::check(&program, &mut sink);
            assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
            let spent = crate::cost::spending(&program);
            spent
                .into_iter()
                .find(|s| s.what == "closure")
                .expect("closure spend")
                .size
        };
        assert_eq!(
            env_size(
                "struct P { text as string; a as int; }
                 main() {
                     p as P = P { text = \"hi\", a = 1 };
                     f as () as int = capture(p) () as int { p::a };
                     fortis_print(\"{f()}\");
                 }"
            ),
            Size::Fixed(24)
        );
        assert_eq!(
            env_size(
                "struct P { text as string; a as int; }
                 main() {
                     p as ~P = P { text = \"hi\", a = 1 };
                     f as () as bool = capture(p) () as bool { true };
                     fortis_print(\"{f()}\");
                 }"
            ),
            Size::Fixed(25)
        );
        assert_eq!(
            env_size(
                "make<T>(x as T) as (() as int) {
                     return capture(x) () as int { 1 };
                 }
                 main() {
                     f as () as int = make(true);
                     fortis_print(\"{f()}\");
                 }"
            ),
            Size::Unknown
        );
    }
}

/// Every question about a whole value must look into its named faults too.
#[test]
fn view_type_predicates_follow_the_allowed_positions() {
    use crate::*;

    let src = "struct ViewErr { text as Ref<string>; }
               struct Plain { n as int; }
               struct Box<T> { value as T; }
               struct Phantom<T> { tag as int; }
               struct MutView { view as MutRef<string>; }
               enum Syntax { empty, not_number(text as Ref<string>) }
               enum PlainEnum { a, b }";
    let file = SourceFile::new(0, "view", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    let enums = collect_enums(&program, &mut sink);
    let types = collect_types(&program, &enums, &mut sink);
    let payloads = collect_payloads(&program, &enums, &types, &mut sink);
    assert!(sink.diagnostics().is_empty());
    let tables = Tables { enums: &enums, types: &types, payloads: &payloads };
    let generics = ["T".to_string()];
    let ty = |text: &str| {
        let written = fortis_tree::parse_canonical(text).unwrap();
        resolve_in(&written, &enums, &types, &generics, &[]).expect(text)
    };

    for (text, expected) in [
        ("Ref<string>", true),
        ("MutRef<string>", true),
        ("string", false),
        ("ViewErr", true),
        ("Syntax", true),
        ("MutView", true),
        ("Plain", false),
        ("PlainEnum", false),
        ("Box<ViewErr>", true),
        ("Box<string>", false),
        ("Phantom<ViewErr>", true),
        ("Phantom<string>", false),
        ("List<ViewErr>", true),
        ("Map<string, ViewErr>", true),
        ("TreeMap<string, ViewErr>", true),
        ("Ref<ViewErr>", true),
        ("int ~ ViewErr", true),
        ("int ~ Plain", false),
        ("string ~ Syntax | Plain", true),
        ("ViewErr ~ Plain", true),
    ] {
        assert_eq!(holds_ref(&ty(text), &tables), expected, "holds_ref({text})");
    }

    for (text, expected) in [
        ("ViewErr", true),
        ("Syntax", true),
        ("Plain", false),
        ("PlainEnum", false),
        ("Box<string>", false),
        ("Box<ViewErr>", false),
        ("List<ViewErr>", false),
        ("Ref<ViewErr>", false),
        ("int ~ ViewErr", false),
        ("ViewErr ~ Plain", false),
    ] {
        assert_eq!(is_view(&ty(text), &tables), expected, "is_view({text})");
    }

    for (text, expected) in [
        ("int ~ ViewErr", true),
        ("int ~ ViewErr | Plain", true),
        ("string ~ Syntax | Plain", true),
        ("int ~ Plain", false),
        ("ViewErr ~ Plain", false),
        ("int ~ Box<ViewErr>", false),
        ("int", false),
    ] {
        assert_eq!(
            is_fallible_view(&ty(text), &tables),
            expected,
            "is_fallible_view({text})",
        );
    }
}

#[test]
fn type_walks_enter_named_faults() {
    use crate::*;

    let src = "struct Flat { n as int; }
               struct Txt { s as string; }
               struct Bad<T> { value as T; }
               enum Card { declined(why as string), expired }
               enum Plain { a, b }";
    let file = SourceFile::new(0, "проба", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    let enums = collect_enums(&program, &mut sink);
    let types = collect_types(&program, &enums, &mut sink);
    let payloads = collect_payloads(&program, &enums, &types, &mut sink);
    assert!(sink.diagnostics().is_empty());
    let tables = Tables { enums: &enums, types: &types, payloads: &payloads };
    let generics = ["T".to_string()];
    let ty = |text: &str| {
        let written = fortis_tree::parse_canonical(text).unwrap();
        resolve_in(&written, &enums, &types, &generics, &[]).expect(text)
    };
    let bare = |_: &str| Caps::default();
    let has = |text, cap| capabilities::missing(&ty(text), cap, &bare, &tables).is_none();

    for (plain, heavy) in [
        ("int ~ Plain", "int ~ Card"),
        ("int ~ Plain | ~", "int ~ Txt | ~"),
        ("~int", "int ~ Bad<string>"),
    ] {
        assert!(!carries_owned(&ty(plain), &tables), "{plain}");
        assert!(carries_owned(&ty(heavy), &tables), "{heavy}");
    }
    assert!(!moves_whole(&ty("int ~ Plain"), &types, &payloads));
    assert!(moves_whole(&ty("int ~ Card"), &types, &payloads));
    assert!(moves_whole(&ty("int ~ Flat"), &types, &payloads));

    assert!(!Checker::holds_var(&ty("int ~ Bad<int>")));
    assert!(Checker::holds_var(&ty("int ~ Bad<T>")));
    assert!(!holds_ref(&ty("int ~ Bad<int>"), &tables));
    assert!(holds_ref(&ty("int ~ Bad<Ref<string>>"), &tables));
    assert!(holds_ptr(&ty("int ~ Bad<*int>")));
    assert!(capabilities::holds_fn(&ty("int ~ Bad<(int) as int>"), &tables));
    assert!(!capabilities::holds_fn(&ty("int ~ Bad<int>"), &tables));

    assert!(has("int ~ Bad<int>", Capability::Equatable));
    assert!(!has("int ~ Bad<T>", Capability::Equatable));
    assert!(!has("int ~ Bad<T>", Capability::Copyable));

    let grown = |prev: &str, now: &str| grown(&ty(prev), &ty(now));
    assert!(grown("Bad<int>", "Bad<int>"));
    assert!(grown("Bad<int>", "Bad<Bad<int>>"));
    assert!(grown("Bad<~int>", "Bad<List<~List<int>>>"));
    assert!(!grown("Bad<int>", "Bad<string>"));
    assert!(!grown("Bad<int>", "Bad<Bad<string>>"));
    assert!(!grown("Bad<Bad<int>>", "Bad<int>"));
}

/// Inference pairs a generic fault with the only actual fault of its name.
#[test]
fn generic_faults_pair_by_name() {
    use crate::*;

    let int = Ty::from_name("int").unwrap();
    let bad = |arg: &Ty| FaultAtom::Type(Ty::Data("Bad".into(), vec![arg.clone()]));
    let var = Ty::Var("T".into());
    let want = Faults::from_atoms([bad(&var), FaultAtom::Unnamed]);
    let pairs = |got: &Faults| {
        fault_pairs(&want, got)
            .map(|(a, b)| (a.name(), b.name()))
            .collect::<Vec<_>>()
    };
    let one = Faults::from_atoms([FaultAtom::Unnamed, bad(&int)]);
    assert_eq!(pairs(&one), [("Bad<T>".to_string(), "Bad<i64>".to_string())]);
    assert!(pairs(&Faults::from_atoms([bad(&int), bad(&Ty::Str)])).is_empty());
    assert!(pairs(&Faults::unnamed()).is_empty());
}

#[test]
fn generic_fault_pairs_cover_the_table() {
    use crate::*;

    let int = Ty::from_name("int").unwrap();
    let string = Ty::from_name("string").unwrap();
    let bad = |arg: &Ty| FaultAtom::Type(Ty::Data("Bad".into(), vec![arg.clone()]));
    let t = Ty::Var("T".into());
    let u = Ty::Var("U".into());
    let names = |want: &Faults, got: &Faults| {
        fault_pairs(want, got)
            .map(|(a, b)| (a.name(), b.name()))
            .collect::<Vec<_>>()
    };

    let both = Faults::from_atoms([bad(&t), bad(&int)]);
    let actual = Faults::from_atoms([bad(&string), bad(&int)]);
    assert_eq!(
        names(&both, &actual),
        [("Bad<T>".to_string(), "Bad<string>".to_string())]
    );

    let with_unnamed = Faults::from_atoms([bad(&t), FaultAtom::Unnamed]);
    let actual_unnamed = Faults::from_atoms([bad(&int), FaultAtom::Unnamed]);
    assert_eq!(
        names(&with_unnamed, &actual_unnamed),
        [("Bad<T>".to_string(), "Bad<i64>".to_string())]
    );

    let only_int = Faults::from_atoms([bad(&int)]);
    assert!(names(&both, &only_int).is_empty());

    let two_open = Faults::from_atoms([bad(&t), bad(&u)]);
    assert!(names(&two_open, &actual).is_empty());
}

mod named_fault_rules {
    use super::{diagnostics, fails_with, ok};
    use fortis_diagnostics::codes;

    fn has_code(src: &str, code: fortis_diagnostics::Code) -> bool {
        diagnostics(src).iter().any(|d| d.code == code)
    }

    #[test]
    fn valid_named_fault_programs_check() {
        for src in [
            r#"struct Short { missing as int; }
               take(have as int, need as int) as Short ~ Short {
                   if have < need {
                       return ~Short { missing = need - have };
                   }
                   return Short { missing = 0 };
               }
               show(r as Short ~ Short) as int {
                   return match r {
                       s as Short => s::missing,
                       ~s as Short => s::missing,
                   };
               }
               main() {
                   fortis_print("{show(take(5, 2))} {show(take(1, 4))}");
               }"#,
            r#"struct E1 { a as int; }
               struct E2 { b as int; }
               lift<T>(v as T) as T ~ E1 { return v; }
               outer(n as int) as (int ~ E2) ~ E1 {
                   inner as int ~ E2 = n;
                   return lift(inner);
               }
               main() { }"#,
            r#"struct Bad<T> { value as T; }
               make<T, U>(x as T) as T ~ Bad<T> | Bad<U> {
                   return ~Bad { value = x };
               }
               main() {
                   r as int ~ Bad<int> = make::<int, int>(5);
                   v as int = match r {
                       n as int => n,
                       ~Bad { value } => value,
                   };
                   fortis_print("{v}");
               }"#,
        ] {
            ok(src);
        }
    }

    #[test]
    fn each_named_fault_rule_reports_its_code() {
        let cases: &[(&str, fortis_diagnostics::Code)] = &[
            (r#"f(x as ~int ~ Card) { }"#, codes::E2006),
            (
                r#"struct Short { missing as int; }
                   f(x as int ~ Short | Short) { }
                   main() { }"#,
                codes::E3003,
            ),
            (
                r#"enum Card { expired }
                   struct Short { missing as int; }
                   f() as int ~ Short { return ~Card::expired; }
                   main() { }"#,
                codes::E4001,
            ),
            (
                r#"struct Short { missing as int; }
                   main() { ~Short { missing = 1 }; }"#,
                codes::E4001,
            ),
            (
                r#"struct Short { missing as int; }
                   f() as int ~ Short { return ~; }
                   main() { }"#,
                codes::E4001,
            ),
            (
                r#"struct Short { missing as int; }
                   take() as Short ~ Short { return ~Short { missing = 1 }; }
                   main() {
                       x as Short ~ Short = take();
                       y as int = x::missing;
                       fortis_print("{y}");
                   }"#,
                codes::E4006,
            ),
            (
                r#"struct Short { missing as int; }
                   f() as int ~ Short { return ~Short { missing = 1 }; }
                   main() {
                       r as ~bool = f().then { |v| v > 0 };
                       fortis_print("{r.or(false)}");
                   }"#,
                codes::E4006,
            ),
            (
                r#"struct Short { missing as int; }
                   f() as int ~ Short { return ~Short { missing = 1 }; }
                   main() {
                       r as ~int = f().when { |v| v > 0 };
                       fortis_print("{r.or(0)}");
                   }"#,
                codes::E4006,
            ),
            (
                r#"struct Short { missing as int; }
                   f() as int ~ Short { return ~Short { missing = 1 }; }
                   g() as int ~ Short { return ~Short { missing = 2 }; }
                   main() { f().with(g()).then { |a, b| a + b }; }"#,
                codes::E4006,
            ),
            (
                r#"struct Short { missing as int; }
                   f() as int ~ Short { return ~Short { missing = 1 }; }
                   main() {
                       x as int ~ Short = f();
                       y as ~int = x?::missing;
                       fortis_print("{y.or(0)}");
                   }"#,
                codes::E4006,
            ),
            (
                r#"struct Short { missing as int; }
                   inner() as int ~ Short { return ~Short { missing = 1 }; }
                   outer() as int ~ ~ { return inner().or_return(); }
                   main() { fortis_print("{outer().or(-1)}"); }"#,
                codes::E4006,
            ),
            (
                r#"struct Short { missing as int; }
                   go() as () ~ Short { return ~Short { missing = 1 }; }
                   main() { go().or(0); }"#,
                codes::E4007,
            ),
            (
                r#"enum Card { expired }
                   main() {
                       xs as List<int ~ Card> = [~Card::expired];
                       ys as List<int> = xs.found();
                       zs as ~List<int> = xs.all();
                       fortis_print("{ys.len()} {zs.len()}");
                   }"#,
                codes::E4006,
            ),
            (
                r#"struct Short { missing as int; }
                   pick(r as int ~ Short) as int {
                       return match r {
                           v as int => v,
                           ~Short { missing, .. } => missing,
                           ~ => 0,
                       };
                   }
                   main() { }"#,
                codes::E4035,
            ),
            (
                r#"struct Short { missing as int; }
                   pick(r as int ~ Short) as int {
                       return match r {
                           0 => 1,
                           v as int => v,
                           ~Short { missing, .. } => missing,
                       };
                   }
                   main() { }"#,
                codes::E4035,
            ),
            (
                r#"struct Short { missing as int; }
                   pick(r as Short ~ Short) as int {
                       return match r {
                           Short { missing, .. } => missing,
                           ~Short { missing, .. } => missing,
                           _ => 0,
                       };
                   }
                   main() { }"#,
                codes::E4035,
            ),
            (
                r#"struct Node { next as Node ~ Node; }
                   main() { }"#,
                codes::E4036,
            ),
            (
                r#"struct S { x as int ~ Card; }
                   enum Card { expired }
                   main() { s as S = S { x~ }; }"#,
                codes::E4039,
            ),
            (
                r#"struct Short { missing as int; }
                   struct S { x as int ~ Short; }
                   main() {
                       s as mut S = S { x = 1 };
                       s::x~;
                   }"#,
                codes::E4039,
            ),
            (
                r#"struct Point { x as int; }
                   f(r as int ~ Ref<Point>) { }
                   main() { }"#,
                codes::E5018,
            ),
            (
                r#"struct Short { missing as int; }
                   cell C {
                       make() as State { State {} }
                       state.value() as int ~ Short { return ~Short { missing = 1 }; }
                   }
                   main() {
                       c as Cell<C> = create C();
                       c.post().value();
                   }"#,
                codes::E6010,
            ),
            (
                r#"struct Short { missing as int; }
                   cell Worker {
                       make() as State { State {} }
                       state.value() as int ~ Short { return ~Short { missing = 1 }; }
                   }
                   cell Manager {
                       worker as Addr<Worker>;
                       make(w as Addr<Worker>) as State { State { worker = w } }
                       atomic mut state.run() { emit state::worker.value(); }
                   }
                   main() {
                       w as Cell<Worker> = create Worker();
                       m as Cell<Manager> = create Manager(&w);
                   }"#,
                codes::E6010,
            ),
            (
                r#"struct Short { missing as int; }
                   pick(r as int ~ Short | ~) as int {
                       return match r {
                           v as int => v,
                           ~Short { missing, .. } => missing,
                       };
                   }
                   main() { }"#,
                codes::E7001,
            ),
            (
                r#"struct Short { missing as int; }
                   pick(r as int ~ Short | ~) as int {
                       return match r {
                           v as int => v,
                           ~_ => 1,
                           ~ => 0,
                       };
                   }
                   main() { }"#,
                codes::E7002,
            ),
            (
                r#"struct Short { missing as int; }
                   make() as int ~ Short { return ~Short { missing = 1 }; }
                   main() { make(); }"#,
                codes::E7010,
            ),
            (
                r#"struct Short { missing as int; }
                   go() as () ~ Short { return ~Short { missing = 1 }; }
                   main() { go(); }"#,
                codes::E7010,
            ),
        ];
        for &(src, code) in cases {
            assert!(has_code(src, code), "{code} not found for:\n{src}\n{:?}", diagnostics(src));
        }
        ok(r#"entity Node { next as ~Node; } main() { }"#);
        ok(r#"struct Short { missing as int; }
              main() { x as mut int ~ Short = 1; x~; }"#);
    }

    #[test]
    fn a_try_exit_reads_a_field_under_a_declared_fault() {
        ok(r#"struct Short { missing as int; }
              make() as Short ~ Short {
                  return ~Short { missing = 1 };
              }
              pick() as int ~ Short {
                  x as Short ~ Short = make();
                  y as int = x?::missing;
                  return y;
              }
              main() { }"#);
    }

    #[test]
    fn named_fault_type_limit_counts_fields_and_specializations() {
        use crate::{NodeTable, Notes, check_typed};
        use fortis_diagnostics::{Sink, SourceFile};
        use fortis_lexer::Lexer;

        let src = r#"struct A { n as int; }
                       struct B { n as int; }
                       struct Holder { keep as int ~ A; }
                       struct Boxed<T> { value as T; }
                       wrap<T>(v as T) as T ~ Boxed<T> {
                           return ~Boxed { value = v };
                       }
                       main() {
                           h as Holder = Holder { keep = 1 };
                           x as int ~ Boxed<int> = wrap(1);
                           y as string ~ Boxed<string> = wrap("s");
                           z as string = y.or("z");
                           fortis_print("{h::keep.or(0)} {x.or(0)} {z}");
                       }"#;
        let check = |limit: usize| {
            let file = SourceFile::new(0, "faults", src);
            let mut sink = Sink::new();
            let tokens = Lexer::new(&file, &mut sink).tokenize();
            let program = fortis_parser::parse(tokens, &mut sink);
            let mut typed = NodeTable::new();
            let mut notes = Notes::default();
            notes.fault_limit = Some(limit);
            check_typed(&program, &mut sink, &mut typed, &mut notes, true, false);
            sink.diagnostics()
                .iter()
                .filter(|d| d.code == codes::E9014)
                .count()
        };
        assert_eq!(check(2), 1);
        assert_eq!(check(3), 0);
        fails_with(
            "struct Node { next as Node ~ Node; } main() { }",
            "lies in itself by value",
        );
    }

    #[test]
    fn named_fault_type_limit_counts_nested_function_signatures() {
        use crate::{NodeTable, Notes, check_typed};
        use fortis_diagnostics::{Sink, SourceFile};
        use fortis_lexer::Lexer;

        let src = r#"struct A0 { n as int; }
                       struct A1 { n as int; }
                       main() {
                           f0(_x as int ~ A0) {}
                           g as (int ~ A1) as int =
                               (x as int ~ A1) as int { return x.or(0); };
                       }"#;
        let check = |limit: usize| {
            let file = SourceFile::new(0, "faults", src);
            let mut sink = Sink::new();
            let tokens = Lexer::new(&file, &mut sink).tokenize();
            let program = fortis_parser::parse(tokens, &mut sink);
            let mut typed = NodeTable::new();
            let mut notes = Notes::default();
            notes.fault_limit = Some(limit);
            check_typed(&program, &mut sink, &mut typed, &mut notes, true, false);
            sink.diagnostics()
                .iter()
                .filter(|d| d.code == codes::E9014)
                .count()
        };
        assert_eq!(check(1), 1);
        assert_eq!(check(2), 0);
    }

    #[test]
    fn named_fault_type_limit_counts_uninstantiated_generic_signatures() {
        use crate::{NodeTable, Notes, check_typed};
        use fortis_diagnostics::{Sink, SourceFile};
        use fortis_lexer::Lexer;

        let src = r#"struct A0 { n as int; }
                       struct A1 { n as int; }
                       f0<T>(_x as int ~ A0, _y as T) { }
                       f1<T>(_x as int ~ A1, _y as T) { }
                       main() { }"#;
        let check = |limit: usize| {
            let file = SourceFile::new(0, "faults", src);
            let mut sink = Sink::new();
            let tokens = Lexer::new(&file, &mut sink).tokenize();
            let program = fortis_parser::parse(tokens, &mut sink);
            let mut typed = NodeTable::new();
            let mut notes = Notes::default();
            notes.fault_limit = Some(limit);
            check_typed(&program, &mut sink, &mut typed, &mut notes, true, false);
            sink.diagnostics()
                .iter()
                .filter(|d| d.code == codes::E9014)
                .count()
        };
        assert_eq!(check(1), 1);
        assert_eq!(check(2), 0);
    }

    #[test]
    fn recursive_generic_types_do_not_unfold_forever() {
        let endless = "holds itself with a growing type";
        fails_with("entity N<T> { next as ~N<List<T>>; }
            f(x as N<int>) { }
            main() { }", endless);
        fails_with("struct N<T> { next as List<N<List<T>>>; }
            f(x as N<int>) { }
            main() { }", endless);
    }

    #[test]
    fn ensures_match_handles_named_faults() {
        let complete = r#"struct Short { missing as int; }
            check(n as int) out as () ~ Short | ~
                ensures match out {
                    () => true,
                    ~Short { missing, .. } => missing > 0,
                    ~_ => true,
                }
            {
                if n == 0 { return; }
                if n == 1 { return ~; }
                return ~Short { missing = 2 };
            }
            main() { }"#;
        ok(complete);

        let missing_unnamed = r#"struct Short { missing as int; }
            check(n as int) out as () ~ Short | ~
                ensures match out {
                    () => true,
                    ~Short { missing, .. } => missing > 0,
                }
            {
                if n == 0 { return; }
                if n == 1 { return ~; }
                return ~Short { missing = 2 };
            }
            main() { }"#;
        assert!(has_code(missing_unnamed, codes::E7001));
        let missing_unit = r#"struct Short { missing as int; }
            check(n as int) out as () ~ Short
                ensures match out {
                    ~Short { missing, .. } => missing > 0,
                }
            {
                return ~Short { missing = 2 };
            }
            main() { }"#;
        assert!(has_code(missing_unit, codes::E7001));
        let dead_arm = r#"struct Short { missing as int; }
            check(n as int) out as () ~ Short | ~
                ensures match out {
                    () => true,
                    ~_ => true,
                    ~Short { missing, .. } => missing > 0,
                }
            {
                if n == 0 { return; }
                if n == 1 { return ~; }
                return ~Short { missing = 2 };
            }
            main() { }"#;
        assert!(has_code(dead_arm, codes::E7002));

    }
}
