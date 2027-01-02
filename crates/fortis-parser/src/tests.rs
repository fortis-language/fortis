//! Parser unit tests.
    use super::*;
    use fortis_diagnostics::SourceFile;
    use fortis_lexer::Lexer;

    /// Parses `src` on a thread with an explicit stack size matching the compiler
    /// binary so `MAX_NESTING` always triggers before the test runner's stack limit.
    pub(super) fn build(src: &str) -> (Program, usize) {
        const ROOM: usize = 64 * 1024 * 1024;
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(ROOM)
                .spawn_scoped(s, || {
                    let file = SourceFile::new(0, "проба", src);
                    let mut sink = Sink::new();
                    let tokens =
                        Lexer::new(&file, &mut sink).tokenize();
                    let program = parse(tokens, &mut sink);
                    (program, sink.error_count())
                })
                .expect("parse thread")
                .join()
                .expect("parsing does not panic")
        })
    }

    fn found_codes(src: &str) -> Vec<fortis_diagnostics::Code> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        parse(tokens, &mut sink);
        sink.diagnostics().iter().map(|d| d.code).collect()
    }

    #[test]
    fn every_syntax_failure_names_its_rule() {
        let deep = format!(
            "main() {{ a as bool = {}true; }}",
            "!".repeat(300)
        );
        let cases = [
            ("main() { return 1 }", codes::E2001),
            ("main() { mut as int = 1; }", codes::E2004),
            ("main() { if as int = 1; }", codes::E2004),
            ("main() { return as int = 1; }", codes::E2004),
            ("main() { shadow as int = 1; }", codes::E2004),
            ("main() { x.map { |v| v }; }", codes::E2005),
            ("main() { if p.or_else { 0 } > 5 { } }", codes::E2005),
            ("main() { f(x = 1); }", codes::E2008),
            ("main() { a as bool = b == c == d; }", codes::E2009),
            ("main() { a as bool = 0 < i > n; }", codes::E2010),
            ("main() { fortis_print(\"{}\"); }", codes::E2011),
            ("main() { fortis_print(\"{a b}\"); }", codes::E2012),
            (deep.as_str(), codes::E2013),
            ("main() { n as int = f()? ~{ }; }", codes::E2001),
            ("main() { x as int = try f(); }", codes::E2015),
            (
                "const double(n as int) as int (pure) { return n * \
                 2; } main() {}",
                codes::E2016,
            ),
            (
                "entity Pair { x as int; make() as State { State { x =
                 1 } } \
                 make() as State { State { x = 2 } } }",
                codes::E2017,
            ),
        ];
        for (src, wanted) in cases {
            let found = found_codes(src);
            assert!(
                found.contains(&wanted),
                "{src:?} дал {found:?}, а не {wanted}"
            );
        }
    }

    #[test]
    fn question_builds_try_and_keeps_postfixes() {
        let (program, errors) =
            build("main() { x as int = p?::field; }");
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("expected a declaration")
        };
        let ExprKind::Member { base, name, .. } = &l.value.kind else {
            panic!("expected a member access: {:?}", l.value);
        };
        assert_eq!(name, "field");
        assert!(matches!(base.kind, ExprKind::Try { .. }));

        let (program, errors) =
            build("main() { p?.m(1); f()? ~err; }");
        assert_eq!(errors, 0);
        assert!(matches!(
            program.functions[0].body.statements[0],
            Stmt::Expr(Expr { kind: ExprKind::MethodCall { .. }, .. })
        ));
        assert!(matches!(
            program.functions[0].body.statements[1],
            Stmt::Expr(Expr {
                kind: ExprKind::Try { fault: Some(_), .. },
                ..
            })
        ));
    }

    #[test]
    fn a_qualified_fault_call_points_at_the_open_paren() {
        let src = "main() { x as int = f()? ~E::No(; }";
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        parse(tokens, &mut sink);
        let said = sink
            .diagnostics()
            .iter()
            .find(|d| d.code == codes::E2001)
            .expect("E2001 reported");
        let span = said.primary.as_ref().expect("primary span").span;
        let open = src.find("No(").expect("call syntax") + 2;
        assert_eq!(
            (span.start as usize, span.end as usize),
            (open, open + 1)
        );
    }

    /// Extracts the first statement of `main` as an [`AssignStmt`].
    fn assigned(src: &str) -> AssignStmt {
        let (program, errors) = build(&format!("main() {{ {src} }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        match &program.functions[0].body.statements[0] {
            Stmt::Assign(a) => a.clone(),
            other => panic!("ожидалось присваивание: {other:?}"),
        }
    }

    #[test]
    fn compound_assignment_keeps_its_operation() {
        let a = assigned("x += 1;");
        assert_eq!(a.op, Some(BinOp::Add));
        assert!(a.path.is_empty());
        assert!(a.ends.is_empty());
        assert!(matches!(&a.value.kind, ExprKind::Int(v) if v == "1"));

        let a = assigned("xs[i]::n <<= 2;");
        assert_eq!(a.path.len(), 2);
        assert_eq!(a.ends.len(), 2);
        assert_eq!(a.op, Some(BinOp::Shl));

        let a = assigned("x = 1;");
        assert_eq!(a.op, None);

        let (_, errors) = build("main() { a = b += 1; }");
        assert!(errors > 0);
    }

    #[test]
    fn a_call_of_a_returned_function_is_not_a_declaration() {
        let (program, errors) = build("main() { maker()(5); }");
        assert_eq!(errors, 0, "не разобралось");
        let statements = &program.functions[0].body.statements;
        assert_eq!(statements.len(), 1, "{statements:?}");
        let Stmt::Expr(e) = &statements[0] else {
            panic!("ожидалась инструкция-вызов: {statements:?}");
        };
        assert!(
            matches!(e.kind, ExprKind::CallValue { .. }),
            "{:?}",
            e.kind
        );

        let (program, errors) = build("main() { give()(); }");
        assert_eq!(errors, 0, "не разобралось");
        let Stmt::Expr(e) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалась инструкция-вызов");
        };
        assert!(
            matches!(e.kind, ExprKind::CallValue { .. }),
            "{:?}",
            e.kind
        );

        let (program, errors) = build(
            "main() { f(x as int) as int (pure) { return x; } }",
        );
        assert_eq!(errors, 0, "не разобралось");
        assert!(matches!(
            program.functions[0].body.statements[0],
            Stmt::Fn(_)
        ));
    }

    #[test]
    fn a_place_step_ends_at_the_closing_bracket() {
        let src = "main() {\n    m[\"x\"] += 1;\n}";
        let (program, errors) = build(src);
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Assign(a) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось присваивание");
        };
        assert_eq!(
            a.ends[0].end,
            (src.find(']').unwrap() + 1) as u32
        );

        let src = "main() {\n    a::b[i]::c += 1;\n}";
        let (program, errors) = build(src);
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Assign(a) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось присваивание");
        };
        assert_eq!(a.ends.len(), a.path.len());
        let last = a.ends.last().expect("шаги есть");
        assert_eq!(last.end, (src.find("::c").unwrap() + 3) as u32);
    }

    /// Formats an expression AST with explicit parentheses to reveal precedence.
    pub(super) fn shape(src: &str) -> String {
        let (program, errors) =
            build(&format!("main() {{ x as int = {src}; }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        render(&l.value)
    }

    fn render(e: &Expr) -> String {
        match &e.kind {
            ExprKind::Int(v) => v.clone(),
            ExprKind::Name(v) => v.clone(),
            ExprKind::Unary { op, value } => {
                let s = match op {
                    UnOp::Neg => "-",
                    UnOp::Not => "!",
                    UnOp::Addr => "&",
                    UnOp::AddrMut => "&mut",
                    UnOp::Deref => "*",
                };
                format!("({s} {})", render(value))
            }
            ExprKind::Binary { op, left, right } => {
                format!(
                    "({} {} {})",
                    op.name(),
                    render(left),
                    render(right)
                )
            }
            ExprKind::Chain { first, rest } => {
                let mut s = format!("({} {}", "цепь", render(first));
                for (op, e) in rest {
                    s.push_str(&format!(
                        " {} {}",
                        op.name(),
                        render(e)
                    ));
                }
                s + ")"
            }
            other => format!("{other:?}"),
        }
    }

    #[test]
    fn hello_builds_tree() {
        let (program, errors) = build("main() { fortis_print(\"Привет\"); }");
        assert_eq!(errors, 0);
        assert_eq!(program.functions.len(), 1);
        assert_eq!(program.functions[0].name, "main");
    }

    #[test]
    fn missing_semicolon_reported() {
        let (_, errors) = build("main() { fortis_print(\"a\") }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn parsing_continues_after_error() {
        let (_, errors) =
            build("main() { fortis_print(\"a\") fortis_print(\"b\") }");
        assert_eq!(errors, 2);
    }

    #[test]
    fn broken_function_does_not_block_next() {
        let (program, errors) =
            build("broken( { } main() { fortis_print(\"a\"); }");
        assert!(errors > 0);
        assert!(program.functions.iter().any(|f| f.name == "main"));
    }

    #[test]
    fn a_break_inside_braces_stays_inside() {
        let (program, errors) = build(
            "main() { x as int = match 1 { 1 => , }; fortis_print(\"a\"); }
             other() { }",
        );
        assert_eq!(errors, 1);
        assert_eq!(program.functions[0].body.statements.len(), 1);
        assert!(program.functions.iter().any(|f| f.name == "other"));
    }

    #[test]
    fn a_broken_branch_keeps_the_next_statement() {
        let (program, errors) =
            build("main() { if a b { fortis_print(\"x\"); } y as int = 1; }");
        assert_eq!(errors, 1);
        assert_eq!(program.functions[0].body.statements.len(), 1);
    }

    #[test]
    fn the_rest_of_a_statement_is_not_a_new_one() {
        let (program, errors) =
            build("main() { x as int = 1.; fortis_print(\"a\"); }");
        assert_eq!(errors, 1);
        assert_eq!(program.functions[0].body.statements.len(), 2);
    }

    #[test]
    fn a_trailing_comma_closes_a_call_too() {
        let (_, errors) = build("main() { f(1, 2,); }");
        assert_eq!(errors, 0);
        let (_, errors) = build("main() { f(,); }");
        assert_eq!(errors, 1);
    }

    /// Extracts the initializer expression from the first statement `x as int = src;`.
    fn value_of(src: &str) -> Expr {
        let (program, errors) =
            build(&format!("main() {{ x as int = {src}; }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        l.value.clone()
    }

    /// Extracts a chain step's operator and block parameter names.
    fn step(e: &Expr) -> (ChainOp, Vec<String>) {
        let ExprKind::ChainCall { op, block, .. } = &e.kind else {
            panic!("ожидался шаг: {e:?}");
        };
        let names = block.params.iter().map(|(n, _)| n.clone());
        (*op, names.collect())
    }

    #[test]
    fn three_names_take_a_block() {
        let e = value_of("p.then { |v| v * 2 }");
        assert_eq!(step(&e), (ChainOp::Then, vec!["v".into()]));
        let e = value_of("p.when { |v| v > 0 }");
        assert_eq!(step(&e).0, ChainOp::When);
        let e = value_of("p.or_else { 0 }");
        assert_eq!(step(&e), (ChainOp::OrElse, vec![]));
        let e = value_of("a.with(b).then { |x, y| x + y }");
        assert_eq!(step(&e).1, ["x", "y"]);
    }

    #[test]
    fn a_block_body_has_statements_and_an_answer() {
        let e = value_of("p.then { |v| w as int = v + 1; w * 2 }");
        let ExprKind::ChainCall { block, .. } = &e.kind else {
            panic!("ожидался шаг");
        };
        assert_eq!(block.body.statements.len(), 2);
    }

    #[test]
    fn steps_chain_one_after_another() {
        let e = value_of("p.then { |v| v + 1 }.or_else { 0 }");
        let ExprKind::ChainCall { base, op, .. } = &e.kind else {
            panic!("ожидался шаг");
        };
        assert_eq!(*op, ChainOp::OrElse);
        assert_eq!(step(base).0, ChainOp::Then);
    }

    #[test]
    fn brackets_let_a_block_into_a_header() {
        let (_, errors) =
            build("main() { if (p.or_else { 0 }) > 5 { } }");
        assert_eq!(errors, 0);
        let src = "main() { while (xs.find[x](x > 0).or(1)) < 9 {
            } }";
        let (_, errors) = build(src);
        assert_eq!(errors, 0);
        let (_, errors) = build("main() { if f(p.or_else { 0 }) {}}");
        assert_eq!(errors, 0);
    }

    #[test]
    fn a_header_block_is_reported_once_and_parsed() {
        let src = "main() { if p.or_else { 0 } > 5 { } }";
        let found = found_codes(src);
        assert_eq!(found, [codes::E2005]);
    }

    #[test]
    fn a_block_is_not_written_inside_a_substitution() {
        let src = "main() { a as ~int = 7;
                    fortis_print(\"{a.then { |v| v * 2 }.or(0)}\"); }";
        let found = found_codes(src);
        assert_eq!(found, [codes::E2005]);
        let lit = "struct Rect { width as int; }
                   main() { fortis_print(\"{Rect { width = 1 }}\"); }";
        assert_eq!(found_codes(lit), [codes::E2005]);
        let var = "enum Shape { circle(r as int) }
                   main() { fortis_print(\"{Shape::circle { r = 1 }}\"); }";
        assert_eq!(found_codes(var), [codes::E2005]);
    }

    #[test]
    fn calls_without_blocks_still_fit_a_substitution() {
        let src = "main() { xs as List<int> = [1, 2];
                    a as ~int = 7;
                    fortis_print(\"{xs.len()} {a.or(0)}\");
                    fortis_print(\"{xs.any(10..)} {xs.find[v](v > 1).or(-1)}\");
                    }";
        let (_, errors) = build(src);
        assert_eq!(errors, 0);
    }

    #[test]
    fn another_name_with_a_block_is_one_error() {
        let found = found_codes("main() { x.map { |v| v * 2 }; }");
        assert_eq!(found, [codes::E2005]);
    }

    #[test]
    fn a_variant_with_data_is_still_a_literal() {
        let e = value_of("Shape::circle { r = 1 }");
        let literal = matches!(e.kind, ExprKind::VariantLit { .. });
        assert!(literal, "{e:?}");
    }

    #[test]
    fn every_anonymous_form_is_recognized_before_a_group() {
        let src = r#"main() {
            a as (int) as int = (x as int) as int { x + 1 };
            b as () as int = () as int { 42 };
            c as (int) as () = (x as int) { fortis_print("{x}"); };
            d as () as () = () (pure) { };
            e as int = ((x as int) as int { x + 1 })(5);
            f as int = (x as int) as int { x + 1 }(5);
            g as int = (x as int, y as int) as int {
                return x + y;
            }(1, 2);
        }"#;
        let (program, errors) = build(src);
        assert_eq!(errors, 0, "{program:#?}");
    }

    #[test]
    fn parentheses_without_a_body_stay_a_group() {
        let sum = value_of("(1 + 2) * 3");
        assert!(
            matches!(sum.kind, ExprKind::Binary { .. }),
            "{sum:?}"
        );
        let field = value_of("(s::cb)(3)");
        let ExprKind::CallValue { callee, .. } = &field.kind else {
            panic!("ожидался вызов значения: {field:?}");
        };
        assert!(matches!(callee.kind, ExprKind::Member { .. }));
        let made = value_of("(maker())(5)");
        let ExprKind::CallValue { callee, .. } = &made.kind else {
            panic!("ожидался вызов значения: {made:?}");
        };
        assert!(matches!(callee.kind, ExprKind::Call { .. }));
    }

    #[test]
    fn an_anonymous_expression_is_a_function_node() {
        let e = value_of("(x as int) as int { x + 1 }");
        let ExprKind::Fn(f) = &e.kind else {
            panic!("ожидалась анонимная функция: {e:?}");
        };
        assert_eq!(f.function.params.len(), 1);
        assert!(f.function.result.is_some());
        assert!(f.captures.is_empty());
    }

mod shape_tests {
    use super::{build, shape};
    use crate::*;

    #[test]
    fn multiplication_binds_tighter_than_addition() {
        assert_eq!(shape("1 + 2 * 3"), "(+ 1 (* 2 3))");
        assert_eq!(shape("1 * 2 + 3"), "(+ (* 1 2) 3)");
    }

    #[test]
    fn parentheses_override_precedence() {
        assert_eq!(shape("(1 + 2) * 3"), "(* (+ 1 2) 3)");
    }

    #[test]
    fn shift_binds_looser_than_addition() {
        assert_eq!(shape("1 + 2 << 3"), "(<< (+ 1 2) 3)");
    }

    #[test]
    fn same_level_goes_left_to_right() {
        assert_eq!(shape("1 - 2 - 3"), "(- (- 1 2) 3)");
    }

    #[test]
    fn comparison_chain_is_one_node() {
        assert_eq!(
            shape("0 <= 1 < 2"),
            format!("({} 0 <= 1 < 2)", "цепь")
        );
        assert_eq!(shape("0 <= 1"), "(<= 0 1)");
    }

    #[test]
    fn chain_directions_must_agree() {
        let (_, errors) = build("main() { x as bool = 0 < 1 > 2; }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn equality_does_not_chain() {
        let (_, errors) = build("main() { x as bool = 1 == 1 == 1; }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn declaration_is_told_from_expression_by_the_second_token() {
        let (program, errors) =
            build("main() { a as int = 1; fortis_print(\"{a}\"); }");
        assert_eq!(errors, 0);
        assert!(matches!(
            program.functions[0].body.statements[0],
            Stmt::Let(_)
        ));
        assert!(matches!(
            program.functions[0].body.statements[1],
            Stmt::Expr(_)
        ));
    }

    #[test]
    fn substitution_becomes_an_expression() {
        let (program, errors) =
            build("main() { fortis_print(\"итого: {1 + 2}\"); }");
        assert_eq!(errors, 0);
        let Stmt::Expr(e) = &program.functions[0].body.statements[0]
        else {
            panic!()
        };
        let ExprKind::Call { args, .. } = &e.kind else {
            panic!()
        };
        let ExprKind::Str(parts) = &args[0].kind else {
            panic!()
        };
        assert_eq!(parts.len(), 2);
        assert!(matches!(&parts[1], StrPart::Expr(_)));
    }

    #[test]
    fn an_empty_substitution_is_one_message() {
        let (_, errors) = build("main() { fortis_print(\"{}\"); }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn a_bracket_belongs_to_its_expression() {
        let src = "main() { x as i8 = -(-128); }";
        let (program, errors) = build(src);
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        let span = &l.value.span;
        let at = span.start as usize..span.end as usize;
        assert_eq!(&src[at], "-(-128)");
    }
}

mod range_tests {
    use super::build;
    use crate::*;

    /// Extracts the `(start, end)` bounds of a range in `x as int = src;`.
    fn bounds(src: &str) -> (Expr, Option<Expr>) {
        let (program, errors) =
            build(&format!("main() {{ x as int = {src}; }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        let ExprKind::Range { start: Some(start), end } = &l.value.kind else {
            panic!("ожидался диапазон: {src}");
        };
        (*start.clone(), end.as_ref().map(|e| *e.clone()))
    }

    #[test]
    fn a_range_binds_loosest() {
        let (start, end) = bounds("0..n + 1");
        assert_eq!(start.kind, ExprKind::Int("0".into()));
        let end = end.expect("правая граница");
        let ExprKind::Binary { op, .. } = &end.kind else {
            panic!("ожидалась сумма: {end:?}");
        };
        assert_eq!(*op, BinOp::Add);
    }

    #[test]
    fn an_open_range_has_no_end() {
        let (_, end) = bounds("low..");
        assert!(end.is_none());
        let (_, errors) = build("main() { for b in low.. { } }");
        assert_eq!(errors, 0);
    }

    #[test]
    fn ranges_do_not_chain() {
        let (_, errors) = build("main() { x as int = 0..1..2; }");
        assert_eq!(errors, 1);
    }
}

mod search_tests {
    use super::build;
    use crate::*;

    /// Extracts the `(SearchOp, SearchHead)` from a search in `x as int = src;`.
    fn search(src: &str) -> (SearchOp, SearchHead) {
        let (program, errors) =
            build(&format!("main() {{ x as int = {src}; }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        let ExprKind::SearchCall { op, head, .. } = l.value.kind.clone()
        else {
            panic!("ожидался поиск: {src}");
        };
        (op, *head)
    }

    #[test]
    fn a_slot_binds_the_element_name() {
        let (op, head) = search("xs.find[v](v > 3)");
        assert_eq!(op, SearchOp::Find);
        let SearchHead::Bind { pattern, .. } = head else {
            panic!("ожидался слот");
        };
        let Pattern::Bind { name, .. } = pattern else {
            panic!("ожидалось имя");
        };
        assert_eq!(name, "v");
    }

    #[test]
    fn a_rule_is_one_expression() {
        let (op, head) = search("xs.any(10..)");
        assert_eq!(op, SearchOp::Any);
        let SearchHead::Arg(arg) = head else {
            panic!("ожидалось правило");
        };
        assert!(matches!(arg.kind, ExprKind::Range { .. }));
    }

    #[test]
    fn count_takes_the_same_forms() {
        let (op, _) = search("xs.count[v](v % 2 == 0)");
        assert_eq!(op, SearchOp::Count);
    }

    #[test]
    fn a_field_named_find_still_indexes() {
        let (program, errors) = build(
            "main() { x as int = b::find[0]; }",
        );
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        assert!(matches!(l.value.kind, ExprKind::Index { .. }));
    }

    #[test]
    fn a_slot_without_a_name_is_refused() {
        let (_, errors) =
            build("main() { x as int = xs.find[_](true); }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn a_search_with_two_arguments_is_a_method_call() {
        let (program, errors) =
            build("main() { x as int = xs.find(1, 2); }");
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        assert!(matches!(l.value.kind, ExprKind::MethodCall { .. }));
    }

    #[test]
    fn empty_parens_stay_a_method_call() {
        let (program, errors) =
            build("main() { x as int = c.count(); }");
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        assert!(matches!(l.value.kind, ExprKind::MethodCall { .. }));
    }
}

mod nesting_tests {
    use super::{build, found_codes};

    #[test]
    fn too_deep_is_reported_not_crashed() {
        let deep = format!(
            "main() {{ a as int = {}1{}; }}",
            "(".repeat(2000),
            ")".repeat(2000)
        );
        let (_program, errors) = build(&deep);
        assert!(
            errors > 0,
            "глубокая вложенность обязана быть замечена"
        );
    }

    #[test]
    fn a_long_row_is_deep_too() {
        let row = format!(
            "main() {{ a as int = {}1; }}",
            "1 + ".repeat(5000)
        );
        let (_program, errors) = build(&row);
        assert!(errors > 0, "длинный ряд обязан быть замечен");
    }

    #[test]
    fn a_tower_of_nots_is_deep_too() {
        let tower = format!(
            "main() {{ a as bool = {}true; }}",
            "!".repeat(5000)
        );
        let (_program, errors) = build(&tower);
        assert!(errors > 0, "башня отрицаний обязана быть замечена");
    }

    #[test]
    fn nested_blocks_are_deep_too() {
        let blocks = format!(
            "main() {{ {} fortis_print(\"да\"); {} }}",
            "if true {".repeat(1000),
            "}".repeat(1000)
        );
        let (_program, errors) = build(&blocks);
        assert_eq!(errors, 1, "вложенные блоки обязаны быть замечены");
    }

    #[test]
    fn a_mixture_is_counted_as_one_tree() {
        let mut row = String::from("1");
        for _ in 0..50 {
            row = format!("({row}{})", " + 1".repeat(10));
        }
        let (_program, errors) =
            build(&format!("main() {{ a as int = {row}; }}"));
        assert!(
            errors > 0,
            "смесь скобок и ряда обязана быть \
                             замечена"
        );

        let chain = format!(
            "main() {{ a as int = {}a{}; }}",
            "(".repeat(50),
            ")::b::b::b::b::b::b".repeat(50)
        );
        let (_program, errors) = build(&chain);
        assert!(
            errors > 0,
            "смесь скобок и цепочки обязана быть \
                             замечена"
        );

        let layers = format!(
            "main() {{ a as {}int{} = []; }}",
            "List<~(".repeat(300),
            ")>".repeat(300)
        );
        let (_program, errors) = build(&layers);
        assert!(errors > 0, "слои внутри типа обязаны быть замечены");
        let brackets =
            format!("main() {{ a as ~{}int{} = 1; }}",
                "(".repeat(5000), ")".repeat(5000));
        let (_program, errors) = build(&brackets);
        assert!(errors > 0, "скобки типа обязаны быть замечены");
    }

    #[test]
    fn else_if_and_substitution_are_levels_too() {
        let chain = format!(
            "main() {{ if true {{ }}{} }}",
            " else if true { }".repeat(1000)
        );
        let (_program, errors) = build(&chain);
        assert!(errors > 0, "цепочка else if обязана быть замечена");

        let nested = format!(
            "main() {{ fortis_print(\"{{{}x{}}}\"); }}",
            "\"{".repeat(1000),
            "}\"".repeat(1000)
        );
        let (_program, errors) = build(&nested);
        assert!(
            errors > 0,
            "вложенные подстановки обязаны быть \
                             замечены"
        );
    }

    #[test]
    fn a_wide_row_is_not_deep() {
        let wide = format!(
            "main() {{ a as List<int> = [{}0]; }}",
            "p::x + q::y, ".repeat(300)
        );
        let (_program, errors) = build(&wide);
        assert_eq!(errors, 0);
    }

    #[test]
    fn a_row_of_reasonable_length_passes() {
        let row = format!(
            "main() {{ a as int = {}1; }}",
            "1 + ".repeat(249)
        );
        let (_program, errors) = build(&row);
        assert_eq!(errors, 0);
    }

    #[test]
    fn normal_nesting_passes() {
        let (_program, errors) =
            build("main() { a as int = ((1 + 2) * (3 - 4)); }");
        assert_eq!(errors, 0);
    }

    #[test]
    fn deep_patterns_hit_the_nesting_limit() {
        fn deep_codes(src: &str) -> Vec<fortis_diagnostics::Code> {
            const ROOM: usize = 64 * 1024 * 1024;
            std::thread::scope(|s| {
                std::thread::Builder::new()
                    .stack_size(ROOM)
                    .spawn_scoped(s, || found_codes(src))
                    .expect("parse thread")
                    .join()
                    .expect("parsing does not panic")
            })
        }
        let variant = format!(
            "enum E {{ a }}\nmain() {{ x as E = E::a; match x {{ {}_ {} => 1, _ => 0 }}; }}",
            "E::a(".repeat(300),
            ")".repeat(300)
        );
        let codes = deep_codes(&variant);
        assert!(codes.contains(&crate::codes::E2013), "{codes:?}");

        let record = format!(
            "struct S {{ a as int; }}\nmain() {{ x as int = 0; match x {{ {}_ {} => 1, _ => 0 }}; }}",
            "S { a = ".repeat(300),
            "}".repeat(300)
        );
        let codes = deep_codes(&record);
        assert!(codes.contains(&crate::codes::E2013), "{codes:?}");
    }
}

mod removed_tests {
    use crate::*;
    use fortis_diagnostics::SourceFile;
    use fortis_lexer::Lexer;

    /// Returns the message text of every parse diagnostic emitted for `src`.
    fn messages(src: &str) -> Vec<String> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        parse(tokens, &mut sink);
        sink.diagnostics()
            .iter()
            .map(|d| format!("{}: {}", d.code, d.message))
            .collect()
    }

    #[test]
    fn removed_forms_get_one_answer_each() {
        let cases = [
            ("f() { fail E::X; }", "`fail` was removed"),
            ("f() { fail \"no\"; }", "`fail` was removed"),
            ("f() { n as int = try { g() }; }", "`try` was removed"),
            ("f() { n as int = try g(); }", "`try` was removed"),
            (
                "f() { n as int = match e { fail E::X => 1 }; }",
                "this pattern was removed",
            ),
            (
                "f() { n as int = match e { E::X => fail E::Y }; }",
                "`fail` was removed",
            ),
            ("f() { post c.tick(); \
              }", "`post` before a call was removed"),
            ("f() { drain c; }", "`drain` before a cell was removed"),
            ("use shop.cart;", "`use a.b` was removed"),
            ("f() as Outcome<int ! E> { }", "`Outcome` was removed"),
            ("f() as Outcome<int, E> { }", "`Outcome` was removed"),
            (
                "f() { n as int = ask c.count(); }",
                "`ask` before a call was removed",
            ),
        ];
        for (src, wanted) in cases {
            let found = messages(src);
            assert_eq!(
                found,
                vec![format!("E2015: {wanted}")],
                "{src:?}"
            );
        }
    }

    #[test]
    fn fail_and_try_are_plain_names() {
        for src in [
            "f() { fail as int = 1; try as mut int = 2; }",
            "f() { try = fail + 1; fortis_print(\"{try} {fail}\"); }",
            "f() { fail(1); x = try::next; }",
            "f() { n as int = match k { fail => 1, _ => 2 }; }",
            "f() { while try { try = false; } }",
            "f() { if try && within { } }",
            "fail(n as int) as int { return n; }",
        ] {
            assert_eq!(messages(src), Vec::<String>::new(), "{src:?}");
        }
    }

    #[test]
    fn a_message_is_a_link_of_the_chain() {
        let tree = |src: &str| {
            let file = SourceFile::new(0, "проба", src);
            let mut sink = Sink::new();
            let tokens = Lexer::new(&file, &mut sink).tokenize();
            let program = parse(tokens, &mut sink);
            assert!(sink.diagnostics().is_empty(), "{src:?}");
            program.functions[0].body.statements.clone()
        };
        let said = tree("f() { c.post().tick(1); c.drain(); }");
        assert!(matches!(&said[0], Stmt::Post(e)
            if matches!(&e.kind, ExprKind::MethodCall { name, .. }
                if name == "tick")));
        assert!(matches!(&said[1], Stmt::Drain(_)));
        let said = tree("f() { n as int = c.ask().count().or(0); }");
        let Stmt::Let(decl) = &said[0] else {
            panic!("{said:?}");
        };
        let ExprKind::MethodCall { base, name, .. } = &decl.value.kind
        else {
            panic!("{decl:?}");
        };
        assert_eq!(name, "or");
        assert!(matches!(&base.kind, ExprKind::Ask(_)));
    }
}

mod qualified_tests {
    use super::build;
    use crate::*;

    /// Verifies `a::parse("z")` parses as a qualified call.
    #[test]
    fn a_module_call_is_a_call() {
        let (prog, errors) = build("use a; main() { a::parse(\"z\"); }");
        assert_eq!(errors, 0);
        let Stmt::Expr(e) = &prog.functions[0].body.statements[0]
        else {
            panic!("ждали выражение");
        };
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            panic!("ждали вызов: {e:?}");
        };
        assert_eq!(callee, "a::parse");
        assert_eq!(args.len(), 1);
    }

    #[test]
    fn a_qualified_value_needs_no_parentheses() {
        assert_eq!(build("main() { x as int = a::f; }").1, 0);
        assert_eq!(build("main() { x as int = a::b::f; }").1, 0);
    }

    /// Verifies `Color::Red` parses as a variant path node.
    #[test]
    fn a_variant_is_named_with_a_path() {
        let (prog, errors) = build("main() { c as Color = Color::Red;
                                    }");
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &prog.functions[0].body.statements[0] else {
            panic!("ждали объявление");
        };
        let ExprKind::Member { name, path, .. } = &l.value.kind else {
            panic!("ждали обращение: {:?}", l.value);
        };
        assert_eq!((name.as_str(), *path), ("Red", true));
    }

    /// Verifies arbitrarily long module paths treat the final segment as the function.
    #[test]
    fn a_module_path_is_as_long_as_written() {
        let (prog, errors) = build("use a; main() { a::b::c::f(1); }");
        assert_eq!(errors, 0);
        let Stmt::Expr(e) = &prog.functions[0].body.statements[0]
        else {
            panic!("ждали выражение");
        };
        let ExprKind::Call { callee, .. } = &e.kind else {
            panic!("ждали вызов: {e:?}");
        };
        assert_eq!(callee, "a::b::c::f");
    }

    #[test]
    fn parsed_expr_ids_are_unique_and_dense() {
        let src = r#"
            enum Answer { yes, later(days as int) }
            show(x as ~Answer) as int {
                inner(n as int) as int { return n + 1; }
                f as (int) as int = (k as int) as int { return k * 2; };
                return match x {
                    empty => 0,
                    v as Answer => match v {
                        Answer::yes => inner(f(1)),
                        Answer::later(d) => {
                            fortis_print("d={d + 1}");
                            d
                        },
                    },
                };
            }
        "#;
        let (prog, errors) = build(src);
        assert_eq!(errors, 0);
        let count = fortis_tree::reassign_ids(&mut prog.clone());
        assert!(count > 0);
        let mut seen = std::collections::HashSet::new();
        fortis_tree::walk::expressions(&prog, &mut |e| {
            assert!(!e.id.is_dummy(), "dummy id on {:?}", e.kind);
            assert!(
                e.id.0 >= 1 && e.id.0 <= count,
                "id {:?} out of 1..={count}",
                e.id
            );
            assert!(seen.insert(e.id), "duplicate id {:?}", e.id);
        });
    }
}

/// Contract clauses before the body, and `requires`/`ensures` as plain names.
mod ensures {
    use super::*;

    fn clean(src: &str) -> Program {
        assert_eq!(found_codes(src), [], "{src}");
        build(src).0
    }

    #[test]
    fn the_header_names_the_result_only_before_as() {
        let prog = clean(
            "a() out as int ensures out > 0 { return 1; }",
        );
        let f = &prog.functions[0];
        assert_eq!(f.result_name.as_ref().unwrap().0, "out");
        assert!(f.result.is_some());
        assert_eq!(f.ensures.len(), 1);
        assert!(f.effects.is_none());
        let prog = clean(
            "b(xs as MutRef<List<int>>) (pure) ensures xs.len() > 0
             ensures 0 < xs.len() {
                xs.push(1);
            }",
        );
        let f = &prog.functions[0];
        assert!(f.result_name.is_none() && f.result.is_none());
        assert_eq!(f.ensures.len(), 2);
        assert_eq!(f.body.statements.len(), 1);
        assert_eq!(f.effects.as_ref().unwrap().len(), 1);
    }

    #[test]
    fn match_arms_of_a_clause_are_conditions() {
        let prog = clean(
            "c(xs as Ref<List<int>>, i as int) out as ~int
             requires i > 0
             ensures match out {
                 v as int => 0 <= v < xs.len(),
                 ~ => (xs.len() == 0),
             }
             ensures (i > 0) {
                xs.at(i)
            }",
        );
        let f = &prog.functions[0];
        assert_eq!((f.requires.len(), f.ensures.len()), (1, 2));
        let ExprKind::Match(m) = &f.ensures[0].condition.kind else {
            panic!("{:?}", f.ensures[0]);
        };
        assert_eq!(m.arms.len(), 2);
        assert!(matches!(
            m.arms[0].value.kind,
            ExprKind::Chain { .. }
        ));
        assert!(matches!(m.arms[0].pattern, Pattern::Typed { .. }));
        assert!(matches!(m.arms[1].pattern, Pattern::Absent(_)));
    }

    #[test]
    fn requires_comparison_and_multiple_clauses() {
        let prog = clean(
            "find(xs as Ref<List<int>>, i as int) as ~int
             requires i < xs.len()
             requires i >= 0
             ensures true {
                return xs.at(i).or_return();
            }",
        );
        let f = &prog.functions[0];
        assert_eq!(f.requires.len(), 2);
        assert!(matches!(
            f.requires[0].kind,
            ExprKind::Binary { op: BinOp::Lt, .. }
        ));
        assert_eq!(f.ensures.len(), 1);
    }

    #[test]
    fn comparison_chain_binds_tighter_than_logical_operators() {
        let prog = clean(
            "c(xs as Ref<List<int>>, i as int, flag as bool) as bool
             ensures 0 <= i < xs.len() || flag { return true; }",
        );
        let ExprKind::Binary { op, left, .. } =
            &prog.functions[0].ensures[0].condition.kind
        else {
            panic!("expected `||`");
        };
        assert_eq!(*op, fortis_tree::BinOp::Or);
        assert!(matches!(left.kind, ExprKind::Chain { .. }));
        let prog = clean(
            "d(xs as Ref<List<int>>, i as int, flag as bool) as bool
             ensures flag && 0 <= i < xs.len() { return true; }",
        );
        let ExprKind::Binary { op, right, .. } =
            &prog.functions[0].ensures[0].condition.kind
        else {
            panic!("expected `&&`");
        };
        assert_eq!(*op, fortis_tree::BinOp::And);
        assert!(matches!(right.kind, ExprKind::Chain { .. }));
    }

    #[test]
    fn requires_and_ensures_stay_ordinary_names() {
        clean(
            "ensures(n as int) as int { return n; }
             requires(n as int) as int { return n; }
             use_it() as int {
                 requires(5);
                 requires as mut int = 1;
                 requires = 2;
                 requires += 1;
                 ensures(5);
                 ensures as mut int = 1;
                 ensures = 2;
                 ensures += 1;
                 return requires - ensures - 1;
             }",
        );
        // A nested function of this name is not a clause.
        let prog = clean(
            "g() as int ensures true {
                ensures(n as int) as int { return n; }
                return ensures(1);
            }",
        );
        assert_eq!(prog.functions[0].ensures.len(), 1);
        assert_eq!(prog.functions[0].body.statements.len(), 2);
        clean(
            "g() as int ensures true {
                x as int = 1;
                ensures(n as int) as int { return n; }
                own() { ensures(2); }
                return ensures(x);
            }",
        );
    }

    #[test]
    fn clause_ids_are_dense_and_equality_ignores_them() {
        let (prog, _) = build(
            "a() out as int ensures out > 0 { return 1; }",
        );
        let mut again = prog.clone();
        let count = fortis_tree::reassign_ids(&mut again);
        assert!(again.functions[0].ensures[0].id.0 <= count);
        assert!(!again.functions[0].ensures[0].id.is_dummy());
        assert_eq!(prog.functions[0], again.functions[0]);
    }

    #[test]
    fn return_tilde_holds_an_empty_value() {
        let prog = clean(
            "half() as ~int { return ~; }",
        );
        let Stmt::Return(r) = &prog.functions[0].body.statements[0] else {
            panic!("{:?}", prog.functions[0].body.statements[0]);
        };
        let Some(value) = &r.value else { panic!("no value") };
        assert!(matches!(value.kind, ExprKind::Empty));
        assert_eq!(
            &"half() as ~int { return ~; }"
                [value.span.start as usize..value.span.end as usize],
            "return ~"
        );
    }

    #[test]
    fn misplaced_forms_are_refused() {
        let placement = [
            "a() out as int { return 1; }",
            "a() out as int (pure) { return 1; }",
            "struct S { n as int; state.f() as int ensures true { return 1; } }",
            "struct S { n as int; state.f() requires true { } }",
            "struct S { n as int; state.f() out as int { return 1; } }",
            "struct S { n as int; make() ensures true { } }",
            "struct S { n as int; make() out as S { return S { n = 1 }; } }",
            "main() { f() as int ensures true { return 1; } fortis_print(\"{f()}\"); }",
            "main() { f() as int requires true { return 1; } fortis_print(\"{f()}\"); }",
            "main() { f() out as int { return 1; } fortis_print(\"{f()}\"); }",
            "main() { f as () as int = () out as int { return 1; }; }",
            "main() { f as () as int = () as int ensures true { return 1; }; }",
            "main() { f as () as int = () as int requires true { return 1; }; }",
        ];
        for src in placement {
            assert_eq!(found_codes(src), [codes::E6024], "{src}");
        }
        let removed = [
            "a(n as int) as ~int (requires(n > 0)) { return n; }",
            "a() as int (ensures) { return 1; }",
            "a() out as int (ensures) { return 1; }",
            "a() as int (ensures(true)) { return 1; }",
            "a() as int { ensures true; return 1; }",
        ];
        for src in removed {
            assert_eq!(found_codes(src), [codes::E2015], "{src}");
        }
        for src in [
            "main() requires true { }",
            "main() ensures true { }",
            "main() out as int { return 1; }",
            "test t requires true { assert true; }",
            "test t ensures true { assert true; }",
            "test t out as int { assert true; }",
            "test t (ensures) { assert true; }",
            "scenario s requires true { assert true; }",
            "scenario s out as int { assert true; }",
        ] {
            assert_eq!(found_codes(src), [codes::E3008], "{src}");
        }
    }

    #[test]
    fn generic_cell_recovery_respects_declaration_boundaries() {
        for src in [
            "cell Box<T> { n as mut int = 0; }\nmain() { }",
            "cell Box<T: ordered> { n as mut int = 0; }\nmain() { }",
            "cell Box<> { n as mut int = 0; }\nmain() { }",
            "cell Box<T, List<int>> { n as mut int = 0; }\nmain() { }",
            "cell Box<struct> { n as mut int = 0; }\nmain() { }",
            "cell Box<T { n as mut int = 0; }\nmain() { }",
            "cell Box<T>\nmain() { fortis_print(\"ok\"); }",
            "cell Box<T\nmain() { fortis_print(\"ok\"); }",
            "cell Box<T> main() { fortis_print(\"ok\"); }",
            "cell Box<T",
            "public {\n    cell Box<T>\n}\nmain() { fortis_print(\"ok\"); }",
            "public {\n    cell Box<T\n}\nmain() { fortis_print(\"ok\"); }",
            "cell Box<T>\nstruct S { x as int; }\nmain() { }",
            "cell Box<T\nstruct S { x as int; }\nmain() { }",
        ] {
            assert_eq!(found_codes(src), [codes::E2001], "{src}");
        }
        for src in [
            "cell Box<T>\nmain() { fortis_print(\"{,}\"); }",
            "cell Box<T>\nhelper<U>() { fortis_print(\"{,}\"); }",
            "cell Box<T\nhelper<U>() { fortis_print(\"{,}\"); }",
            "cell Box<T>;\nhelper<U>() { fortis_print(\"{,}\"); }",
            "cell Box<T;\nhelper<U>() { fortis_print(\"{,}\"); }",
        ] {
            assert_eq!(found_codes(src), [codes::E2001, codes::E2001], "{src}");
        }
        for src in [
            "cell Box<T\npublic test t { assert true; }",
            "cell Box<T\npublic scenario s { assert true; }",
        ] {
            assert_eq!(found_codes(src), [codes::E2001, codes::E8015], "{src}");
        }
        let deep_unclosed =
            format!("cell Box<{}", "A<".repeat(4000));
        assert_eq!(found_codes(&deep_unclosed), [codes::E2001]);
        let (prog, errors) = build("struct S { x method() {} }\nmain() { }");
        assert_eq!(errors, 1);
        assert_eq!(prog.functions.len(), 1);
        assert_eq!(prog.functions[0].name, "main");
        let (prog, errors) =
            build("public { struct S { x } item() {} }\nmain() { }");
        assert_eq!(errors, 1);
        let names: Vec<&str> =
            prog.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["item", "main"]);
        for src in [
            "cell Box<T>\nmain() { fortis_print(\"ok\"); }",
            "cell Box<T\nmain() { fortis_print(\"ok\"); }",
            "public {\n    cell Box<T>\n}\nmain() { fortis_print(\"ok\"); }",
            "public {\n    cell Box<T\n}\nmain() { fortis_print(\"ok\"); }",
        ] {
            let (prog, errors) = build(src);
            assert_eq!(errors, 1, "{src}");
            assert_eq!(prog.functions.len(), 1, "{src}");
            assert_eq!(prog.functions[0].name, "main", "{src}");
        }
        for src in [
            "cell Box<T>\nstruct S { x as int; }\nmain() { }",
            "cell Box<T\nstruct S { x as int; }\nmain() { }",
        ] {
            let (prog, errors) = build(src);
            assert_eq!(errors, 1, "{src}");
            assert_eq!(prog.types.len(), 1, "{src}");
            assert_eq!(prog.types[0].name, "S", "{src}");
            assert_eq!(prog.functions.len(), 1, "{src}");
            assert_eq!(prog.functions[0].name, "main", "{src}");
        }
    }

    #[test]
    fn named_fault_types_print_canonically() {
        for (src, shown) in [
            ("int ~ Short", "int ~ Short"),
            ("int ~ A | B", "int ~ A | B"),
            ("int ~ A | ~", "int ~ A | ~"),
            ("() ~ Short", "() ~ Short"),
            ("~()", "~()"),
            ("T ~ ~", "~T"),
            ("(int ~ E) ~ E2", "(int ~ E) ~ E2"),
            ("*(int ~ E)", "*(int ~ E)"),
            ("*T ~ E", "*(T ~ E)"),
            ("((int) as int) ~ E", "((int) as int) ~ E"),
            ("(int) as () ~ Short", "(int) as () ~ Short"),
        ] {
            let ty = parse_type(src).unwrap_or_else(|| panic!("{src}"));
            assert_eq!(ty.to_string(), shown, "{src}");
        }
        let ty = parse_type("(int) as () ~ Short").unwrap();
        let TypeExprKind::Fn {
            result: Some(result),
            ..
        } = ty.kind
        else {
            panic!("expected a function type: {ty}");
        };
        assert!(matches!(
            result.kind,
            TypeExprKind::Optional(_, ref faults)
                if matches!(
                    faults.as_slice(),
                    [FaultExpr::Type(f)] if f.to_string() == "Short"
                )
        ));
    }

    #[test]
    fn malformed_named_fault_syntax_is_refused() {
        for (src, code) in [
            ("f(x as ~int ~ Card) { }", codes::E2006),
            ("f() as () { }", codes::E2001),
            ("f(x as ~ | A) { }", codes::E2001),
            ("main() { x as int = ~ | A; }", codes::E2001),
            ("main() { x as int = ~f(); }", codes::E2001),
            ("main() { x as int = ~c::; }", codes::E2001),
        ] {
            let found = found_codes(src);
            assert!(found.contains(&code), "{src}: {found:?}");
        }
    }

    #[test]
    fn fault_expressions_keep_values_names_and_parentheses_apart() {
        let (program, errors) = build(
            "struct Short { missing as int; }
             enum Card { expired }
             main() {
                 a as ~Short = ~Short { missing = 1 };
                 b as ~Card = ~Card::expired;
                 c as ~int = ~x;
                 d as ~int = ~(x);
             }",
        );
        assert_eq!(errors, 0);
        let let_expr = |index: usize| {
            let Stmt::Let(l) = &program.functions[0].body.statements[index]
            else {
                panic!("expected a declaration");
            };
            let ExprKind::Fault(inner) = &l.value.kind else {
                panic!("expected a fault expression: {:?}", l.value);
            };
            inner.as_ref()
        };
        assert!(matches!(let_expr(0).kind, ExprKind::StructLit { .. }));
        assert!(matches!(
            &let_expr(1).kind,
            ExprKind::Member { name, path: true, .. } if name == "expired"
        ));
        assert!(matches!(&let_expr(2).kind, ExprKind::Name(n) if n == "x"));
        assert_eq!(let_expr(2).span.end - let_expr(2).span.start, 1);
        assert!(matches!(&let_expr(3).kind, ExprKind::Name(n) if n == "x"));
        assert_eq!(let_expr(3).span.end - let_expr(3).span.start, 3);
    }

    #[test]
    fn fault_returns_and_fault_patterns_parse() {
        let (program, errors) = build(
            "struct Short { missing as int; }
             enum Card { expired, declined(code as int) }
             struct Limit { sku as int; }
             empty() as ~int { return ~; }
             one() as int ~ Short { return ~Short { missing = 1 }; }
             pick(r as int ~ Limit | Card | ~) as string {
                 return match r {
                     v as int => \"value\",
                     () => \"unit\",
                     ~ => \"unnamed\",
                     ~_ => \"any\",
                     ~c as Card => \"card\",
                     ~Limit { sku, .. } => \"limit\",
                     ~Card::declined(code) => \"declined\",
                     ~Card::expired => \"expired\",
                 };
             }",
        );
        assert_eq!(errors, 0);
        let Stmt::Return(empty) = &program.functions[0].body.statements[0]
        else {
            panic!("expected a return");
        };
        assert!(matches!(
            empty.value,
            Some(Expr { kind: ExprKind::Empty, .. })
        ));
        let Stmt::Return(one) = &program.functions[1].body.statements[0]
        else {
            panic!("expected a return");
        };
        assert!(matches!(
            one.value,
            Some(Expr { kind: ExprKind::Fault(_), .. })
        ));
        let Stmt::Return(result) = &program.functions[2].body.statements[0]
        else {
            panic!("expected a return");
        };
        let Some(value) = &result.value else {
            panic!("expected a value");
        };
        let ExprKind::Match(m) = &value.kind else {
            panic!("expected a match");
        };
        assert!(matches!(m.arms[0].pattern, Pattern::Typed { .. }));
        assert!(matches!(m.arms[1].pattern, Pattern::Unit(_)));
        assert!(matches!(m.arms[2].pattern, Pattern::Absent(_)));
        let inner = |index: usize| match &m.arms[index].pattern {
            Pattern::Fault { inner, .. } => inner.as_ref(),
            other => panic!("expected a fault pattern: {other:?}"),
        };
        assert!(matches!(inner(3), Pattern::Wildcard));
        assert!(matches!(inner(4), Pattern::Typed { .. }));
        assert!(matches!(inner(5), Pattern::Record { .. }));
        assert!(matches!(inner(6), Pattern::VariantWith { .. }));
        assert!(matches!(
            inner(7),
            Pattern::Literal(Expr {
                kind: ExprKind::Member { path: true, name, .. },
                ..
            }) if name == "expired"
        ));
    }

    #[test]
    fn nested_fault_result_and_existing_tilde_forms_parse() {
        let (program, errors) = build(
            "struct A { n as int; }
             struct B { n as int; }
             enum E { a }
             outer() as int {
                 inner() as int ~ A | B {
                     return ~A { n = 1 };
                 }
                 return 1;
             }
             main() {
                 n as Node = Node { next~ };
                 x as mut ~int = 1;
                 x~;
                 if f() == ~E::a { fortis_print(\"hit\"); }
             }",
        );
        assert_eq!(errors, 0);
        let Stmt::Fn(inner) = &program.functions[0].body.statements[0]
        else {
            panic!("expected a nested function");
        };
        assert_eq!(inner.name, "inner");
        let Some(result) = &inner.result else {
            panic!("expected a result type");
        };
        assert_eq!(result.to_string(), "int ~ A | B");

        let statements = &program.functions[1].body.statements;
        let Stmt::Let(n) = &statements[0] else {
            panic!("expected a declaration");
        };
        let ExprKind::StructLit { fields, .. } = &n.value.kind else {
            panic!("expected a literal");
        };
        assert!(matches!(fields[0].2.kind, ExprKind::Empty));
        let Stmt::Discard(value) = &statements[2] else {
            panic!("expected a discard");
        };
        assert!(matches!(&value.kind, ExprKind::Name(name) if name == "x"));
        let Stmt::If(branch) = &statements[3] else {
            panic!("expected a branch");
        };
        let ExprKind::Binary { op, right, .. } = &branch.cond.kind
        else {
            panic!("expected a comparison");
        };
        assert_eq!(op, &fortis_tree::BinOp::Eq);
        assert!(matches!(right.kind, ExprKind::Fault(_)));
    }

    #[test]
    fn recovery_after_a_bad_const_type_parses_the_next_declaration() {
        let src = "struct A { }
                   const bad as ~int ~ A = 1;
                   next() { x as ; }
                   main() { }";
        let codes = found_codes(src);
        assert!(codes.contains(&codes::E2006), "{codes:?}");
        assert!(codes.contains(&codes::E2001), "{codes:?}");
    }

    #[test]
    fn stray_closing_brace_does_not_break_a_public_section() {
        let src = "}\npublic {\n    bad(x as int ~ A |) { }\n}\nmain() { }\n";
        let (program, errors) = build(src);
        assert_eq!(errors, 2, "{src}");
        let names: Vec<&str> =
            program.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, ["main"], "{src}");
    }

    #[test]
    fn an_unclosed_failed_declaration_reports_the_missing_brace() {
        let src = "struct A { }\nf(x as int ~ A |) {\nmain() { fortis_print(\"hi\"); }\n";
        let (_, errors) = build(src);
        assert_eq!(errors, 2, "{src}");
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        parse(tokens, &mut sink);
        assert!(
            sink.diagnostics()
                .iter()
                .any(|d| d.code == codes::E2001 && d.message.contains("`}`")),
            "{:?}",
            sink.diagnostics()
        );
        let (_, errors) = build("main() { fortis_print(\"hi\");\n");
        assert_eq!(errors, 1);
    }

    #[test]
    fn a_fault_binding_takes_only_a_type_path() {
        let (_, errors) = build(
            "struct A { }
             enum E { c }
             main() { x as int ~ E = ~E::c; }
             f(r as int ~ E) as int {
                 return match r {
                     v as int => v,
                     ~a as int ~ E => 0,
                 };
             }",
        );
        assert!(errors > 0);
        let good = "enum E { c }
            f(r as int ~ E) as int {
                return match r {
                    v as int => v,
                    ~a as E => 0,
                };
            }";
        let (_, errors) = build(good);
        assert_eq!(errors, 0);
    }
}

mod syntax_tests {
    use super::{build, found_codes};
    use crate::codes;

    #[test]
    fn match_arms_in_a_header_allow_literals_and_blocks() {
        let src = r#"struct Point {
    x as int;
}

main() {
    p as Point = Point { x = 1 };
    if match 1 {
        1 => Point { x = 1 },
        _ => Point { x = 2 },
    } == p {
        fortis_print("ok");
    }
    for x in match 1 {
        1 => p.then { Point { x = 1 } }.or_else { Point { x = 2 } },
        _ => { Point { x = 2 } },
    } {
        fortis_print("x");
    }
}"#;
        let (_, errors) = build(src);
        assert_eq!(errors, 0);
    }

    #[test]
    fn contextual_words_name_top_level_functions() {
        let src = r#"struct(n as int) as int {
    return n + 1;
}
entity(n as int) as int {
    return n + 2;
}
cell(n as int) as int {
    return n + 3;
}
const(n as int) as int {
    return n + 4;
}
struct<T>(x as T) as T {
    return x;
}
const<T>(x as T) as T {
    return x;
}
public {
    private(n as int) as int {
        return n;
    }
}
main() {
}"#;
        let (_, errors) = build(src);
        assert_eq!(errors, 0);
    }

    #[test]
    fn enums_need_a_variant_and_parentheses_need_a_field() {
        for src in ["enum E {}", "enum E { a() }", "enum E { a(,) }"] {
            let found = found_codes(src);
            assert!(found.contains(&codes::E2001), "{src}: {found:?}");
        }
        let (_, errors) =
            build("enum E { a, b(c as int), }");
        assert_eq!(errors, 0);
    }

    #[test]
    fn state_type_arguments_are_consumed_after_the_diagnostic() {
        for src in [
            "struct Box<T> { n as State<int>; }",
            "struct Box<T> { n as List<State<int>>; }",
            "f(v as State<int>) { }",
        ] {
            let found = found_codes(src);
            assert_eq!(found, vec![codes::E3006], "{src}");
        }
    }

    #[test]
    fn nested_interpolation_keeps_quoted_braces() {
        let src = r#"main() {
    s as string = "}";
    fortis_print("{ "{s == "}"}" }");
}"#;
        let (_, errors) = build(src);
        assert_eq!(errors, 0);
    }
}
