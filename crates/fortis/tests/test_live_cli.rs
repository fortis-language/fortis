//! Liveness subcommand: output format and error behavior.
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case(PathBuf);

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-live-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("main.ft"), source).unwrap();
        Self(root)
    }

    fn live(&self) -> Output {
        Command::new(env!("CARGO_BIN_EXE_fortis"))
            .arg("live")
            .arg(self.0.join("main.ft"))
            .output()
            .unwrap()
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn the_window_names_the_binding_and_where_it_ends() {
    let result = Case::new(
        "count_to(bound as int) as int {
             mark as int = 7;
             i as mut int = 0;
             while i < bound { i = i + 1; }
             return mark;
         }
         main() { std::io::print(\"{count_to(2)}\"); }",
    )
    .live();
    assert!(result.status.success(), "{result:?}");
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("mark#2"), "{text}");
    assert!(text.contains("ends"), "{text}");
    assert!(text.contains("on edge"), "{text}");
    assert!(text.contains("passes"), "{text}");
}

const NESTED: &str = "main() {
    base as int = 0;
    inner(x as int) as int {
        xs as List<int> = [1, 2, 3];
        return xs.len() + x;
    }
    f as () as int = capture(base) () as int {
        ys as List<int> = [4, 5];
        return ys.len() + base;
    };
    std::io::print(\"{inner(1)} {f()}\");
}";

fn run(command: &str, source: &str) -> String {
    let case = Case::new(source);
    let out = Command::new(env!("CARGO_BIN_EXE_fortis"))
        .arg(command)
        .arg(case.0.join("main.ft"))
        .output()
        .unwrap();
    assert!(out.status.success(), "{command}: {:?}", out);
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn lifted_bodies_appear_in_graph_live_free_and_regions() {
    let graph = run("graph", NESTED);
    assert!(graph.contains("function main$0"), "{graph}");
    assert!(graph.contains("function main$1"), "{graph}");
    let live = run("live", NESTED);
    assert!(live.contains("xs"), "{live}");
    assert!(live.contains("ys"), "{live}");
    let free = run("free", NESTED);
    assert!(free.contains("function main$0"), "{free}");
    assert!(free.contains("xs"), "{free}");
    assert!(free.contains("ys"), "{free}");
    let regions = run("regions", NESTED);
    assert!(regions.contains("function main$0"), "{regions}");
    assert!(regions.contains("function main$1"), "{regions}");
}

#[test]
fn the_window_answers_every_body() {
    let result = Case::new(
        "entity Counter {
             n as mut int = 0;
             make() as State { State { n = 0 } }
             mut state.bump(by as int) { state::n = state::n + by; }
         }
         main() {
             c as mut Counter = Counter();
             c.bump(2);
             std::io::print(\"{c::n}\");
         }",
    )
    .live();
    assert!(result.status.success(), "{result:?}");
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("function main"), "{text}");
    assert!(text.contains("constructor Counter"), "{text}");
    assert!(text.contains("method Counter.bump"), "{text}");
}

#[test]
fn an_overwritten_value_ends_at_its_last_read() {
    let source = "last(flag as bool) as string {
        text as mut string = \"first\";
        size as int = text.len();
        if flag && size > 0 {
            text = \"second\";
            return text;
        }
        return \"none\";
    }
    main() { last(true); }";
    let live = run("live", source);
    assert!(
        live.contains("block 0: needs flag#1, still needs size#3\n"),
        "{live}"
    );
    assert!(live.contains("block 1: needs nothing"), "{live}");
    let free = run("free", source);
    let freed: Vec<&str> =
        free.lines().filter(|line| line.contains("text#2")).collect();
    assert_eq!(freed, ["  free text#2: block 0, after instruction 3"]);
}
