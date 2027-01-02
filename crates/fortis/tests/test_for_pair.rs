#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

use std::path::PathBuf;
use std::process::Output;
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "support/native.rs"]
mod native;

struct Case(PathBuf);

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "fortis-for-pair-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&root).unwrap();
        let path = root.join("main.ft");
        std::fs::write(&path, source).unwrap();
        Self(path)
    }

    fn run(&self, command: &str, level: &str) -> Output {
        native::cli(command, &self.0, b"", level)
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        if let Some(root) = self.0.parent() {
            let _ = std::fs::remove_dir_all(root);
        }
    }
}

fn check_fails(source: &str, code: &str) {
    let case = Case::new(source);
    let out = case.run("check", "");
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains(code), "{text}");
}

fn graph(source: &str) -> String {
    let case = Case::new(source);
    let out = case.run("graph", "");
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn index_checks(dump: &str) -> Vec<&str> {
    dump.lines()
        .filter(|line| line.contains("] [checked:"))
        .collect()
}

#[test]
fn pair_binders_cannot_repeat_a_name() {
    check_fails(
        r#"
main() {
    m as mut Map<int, int> = Map();
    m.put(1, 1);
    view as Ref<Map<int, int>> = m.ref();
    for k, k in view { std::io::print("{k}"); }
}
"#,
        "E3004",
    );
}

#[test]
fn returning_the_value_reference_is_refused() {
    check_fails(
        r#"
take() as string {
    m as mut Map<int, string> = Map();
    m.put(1, "x");
    view as Ref<Map<int, string>> = m.ref();
    for k, v in view {
        return v;
    }
    for _, v in view {
        return v;
    }
    return "";
}
main() {}
"#,
        "E5018",
    );
}

#[test]
fn changing_the_map_during_a_pair_walk_is_refused() {
    for edit in [
        "m.put(2, 2);",
        "gone as ~int = m.remove(1);",
    ] {
        let source = format!(
            r#"
main() {{
    m as mut Map<int, int> = Map();
    m.put(1, 1);
    view as Ref<Map<int, int>> = m.ref();
    for k, v in view {{
        {edit}
        std::io::print("{{k}} {{v}}");
    }}
}}
"#
        );
        check_fails(&source, "E5020");
    }
    for header in ["for _, v", "for _, _"] {
        let source = format!(
            r#"
main() {{
    m as mut Map<int, int> = Map();
    m.put(1, 1);
    view as Ref<Map<int, int>> = m.ref();
    {header} in view {{
        m.put(2, 2);
    }}
}}
"#
        );
        check_fails(&source, "E5020");
    }
}

#[test]
fn a_pair_walk_needs_a_read_only_map() {
    check_fails(
        r#"
main() {
    m as mut Map<int, int> = Map();
    view as MutRef<Map<int, int>> = m.mut_ref();
    for k, v in view { std::io::print("{k} {v}"); }
}
"#,
        "E4021",
    );
    check_fails(
        r#"
main() {
    xs as List<int> = [1, 2];
    for k, v in xs { std::io::print("{k} {v}"); }
}
"#,
        "E4021",
    );
}

#[test]
fn map_index_inside_a_walk_is_static_for_scalar_keys_only() {
    for header in ["k", "k, v"] {
        let source = format!(
            r#"
main() {{
    m as mut Map<int, int> = Map();
    m.put(1, 10);
    view as Ref<Map<int, int>> = m.ref();
    for {header} in view {{
        std::io::print("{{view[k]}}");
    }}
}}
"#
        );
        let dump = graph(&source);
        let checks = index_checks(&dump);
        assert_eq!(checks.len(), 1, "{dump}");
        assert!(checks[0].contains("[checked: static]"), "{dump}");
    }
    let dump = graph(
        r#"
main() {
    m as mut Map<string, int> = Map();
    m.put("a", 10);
    view as Ref<Map<string, int>> = m.ref();
    for k in view {
        std::io::print("{view[k]}");
    }
}
"#,
    );
    let checks = index_checks(&dump);
    assert_eq!(checks.len(), 1, "{dump}");
    assert!(
        checks[0].contains("[checked: runtime R1005]"),
        "{dump}"
    );
}

#[test]
fn a_write_drops_the_walk_membership_fact() {
    let dump = graph(
        r#"
main() {
    m as mut Map<int, int> = Map();
    m.put(1, 10);
    view as Ref<Map<int, int>> = m.ref();
    other as mut Map<int, int> = Map();
    for k, v in view {
        other.put(0, 0);
        std::io::print("{view[k]} {v}");
    }
}
"#,
    );
    let checks = index_checks(&dump);
    assert_eq!(checks.len(), 1, "{dump}");
    assert!(
        checks[0].contains("[checked: runtime R1005]"),
        "{dump}"
    );
}

#[test]
fn pair_loops_agree_across_backends_and_leak_none() {
    let source = r#"
walk(view as Ref<Map<string, List<int>>>) as int (no_alloc) {
    total as mut int = 0;
    for k, v in view {
        total = total + k.len() + v.len();
    }
    return total;
}
main() {
    m as mut Map<string, List<int>> = Map();
    m.put("alpha", [1, 2]);
    m.put("beta", [3]);
    view as Ref<Map<string, List<int>>> = m.ref();
    for k, v in view {
        std::io::print("{k} {v.len()}");
    }
    std::io::print("{walk(view)}");
    for _, v in view {
        std::io::print("{v.len()}");
    }
    for k, _ in view {
        std::io::print("{k}");
    }
    for _, _ in view {
        std::io::print("x");
    }
}
"#;
    let case = Case::new(source);
    let vm = case.run("run", "");
    assert_eq!(vm.status.code(), Some(0), "{vm:?}");
    assert_eq!(
        String::from_utf8_lossy(&vm.stdout).replace("\r\n", "\n"),
        "alpha 2\nbeta 1\n12\n2\n1\nalpha\nbeta\nx\nx\n"
    );
    for level in ["0", "3"] {
        let out = case.run("native", level);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "-O{level}: {err}");
        assert!(out.stderr.is_empty(), "-O{level}: {err}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n"),
            "alpha 2\nbeta 1\n12\n2\n1\nalpha\nbeta\nx\nx\n",
            "-O{level}"
        );
    }
}
