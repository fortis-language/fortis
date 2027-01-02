//! Long chains of pure calls check in linear time and keep their paths.

use std::time::{Duration, Instant};

use fortis_diagnostics::{codes, Sink, SourceFile};
use fortis_lexer::Lexer;

fn check(src: &str) -> (Vec<fortis_diagnostics::Diagnostic>, Duration) {
    let file = SourceFile::new(0, "chain", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    let started = Instant::now();
    fortis_check::check(&program, &mut sink);
    (sink.diagnostics().to_vec(), started.elapsed())
}

fn chain(n: usize, tail: &str) -> String {
    let mut src = String::new();
    for i in 0..n {
        let body = if i + 1 < n {
            format!("f{}(x)", i + 1)
        } else {
            tail.to_string()
        };
        src.push_str(&format!(
            "f{i}(x as int) as int (pure) {{ return {body}; }}\n"
        ));
    }
    src.push_str("main() { fortis_print(\"{f0(0)}\"); }\n");
    src
}

#[test]
fn a_long_chain_of_pure_functions_is_checked_quickly() {
    let src = chain(400, "x");
    let (diagnostics, took) = check(&src);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    assert!(
        took < Duration::from_secs(10),
        "checking 400 pure functions took {took:?}"
    );
}

#[test]
fn an_effect_parameter_fault_at_the_end_of_a_chain_keeps_the_full_path() {
    let src = format!(
        "pass(x as int) as int (pure) {{ return x; }}\n\
         loud(x as int) as int (io) {{ fortis_print(\"{{x}}\"); return x; }}\n\
         pick<(E)>(f as (int) as int (E)) as int {{ return f(1); }}\n\
         {}",
        chain(300, "pick(loud)")
    );
    let (diagnostics, _) = check(&src);
    let mut path: Vec<String> = (0..300).map(|i| format!("f{i}")).collect();
    path.push("pick".to_string());
    let want = format!("path: {}", path.join(" → "));
    let reported = diagnostics.iter().any(|d| {
        d.code == codes::E6002 && d.notes.iter().any(|n| *n == want)
    });
    assert!(reported, "no E6002 with path {want}: {diagnostics:?}");
}
