use fortis_diagnostics::{Sink, SourceFile};
use fortis_lexer::Lexer;

fn errors(src: &str) -> Vec<String> {
    let file = SourceFile::new(0, "reserved", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn a_runtime_name_is_taken() {
    let said = errors(
        "fortis_free(n as int) as int { return n; }
         main() { fortis_print(\"{fortis_free(1)}\"); }",
    );
    assert!(
        said.iter().any(|m| m.contains(
            "names beginning with `fortis_` belong to the standard library"
        )),
        "{said:?}"
    );
}

#[test]
fn every_name_of_the_contract_is_taken_by_one_rule() {
    for name in [
        "fortis_alloc",
        "fortis_trap",
        "fortis_write_int",
        "fortis_whatever",
    ] {
        let src = format!("{name}() {{ }}\nmain() {{ }}");
        let said = errors(&src);
        assert!(
            said.iter().any(|m| m.contains("names beginning with")),
            "{name}: {said:?}"
        );
    }
}

#[test]
fn an_ordinary_name_with_the_same_letters_is_free() {
    let said = errors(
        "language() as int { return 1; }
         main() { fortis_print(\"{language()}\"); }",
    );
    assert_eq!(said, Vec::<String>::new());
}
