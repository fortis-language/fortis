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
            "fortis-map-remove-{}-{}",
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

fn graph(source: &str) -> String {
    let case = Case::new(source);
    let out = case.run("graph", "");
    assert!(out.status.success(), "{out:?}\n{source}");
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn remove_in_one_if_branch_leaves_runtime_check_after_merge() {
    let source = r#"
remove_at(i as int) as int {
    m as mut Map<int, int> = Map();
    m.put(1, 10);
    m.put(2, 20);
    if i == 0 {
        gone as ~int = m.remove(1);
        std::io::print("{gone.or(0)}");
    }
    return m[1];
}
main() { std::io::print("{remove_at(0)}"); }
"#;
    let dump = graph(source);
    assert!(
        dump.lines().any(|line| line.contains('[')
            && line.contains("[checked: runtime R1005]")),
        "{dump}"
    );
    assert!(
        !dump
            .lines()
            .any(|line| line.contains('[') && line.contains("R1005")
                && line.contains("[checked: static]")),
        "{dump}"
    );
}

#[test]
fn remove_fits_a_no_alloc_function() {
    let source = r#"
take(m as MutRef<Map<int, int>>) (no_alloc) {
    gone as ~int = m.remove(1);
    if gone.or(0) == 0 {
        std::io::print("none");
    }
}
main() {
    m as mut Map<int, int> = Map();
    m.put(1, 5);
    view as MutRef<Map<int, int>> = m.mut_ref();
    take(view);
}
"#;
    let case = Case::new(source);
    let out = case.run("check", "");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.status.success(), "{text}");
}

#[test]
fn remove_while_a_value_view_is_live_is_refused() {
    let source = r#"
main() {
    m as mut Map<string, string> = Map();
    m.put("a", "x");
    v as Ref<string> = m["a"].ref();
    gone as ~string = m.remove("a");
    std::io::print("{v.copy()}");
}
"#;
    let case = Case::new(source);
    let out = case.run("check", "");
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("E5020"), "{text}");
}

fn check_clean_on_both_levels(source: &str, expected: &str) {
    let case = Case::new(source);
    let vm = case.run("run", "");
    assert_eq!(vm.status.code(), Some(0), "{vm:?}");
    assert_eq!(String::from_utf8_lossy(&vm.stdout), expected, "VM");
    for level in ["0", "3"] {
        let out = case.run("native", level);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "-O{level}: {err}");
        assert!(out.stderr.is_empty(), "-O{level}: {err}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n"),
            expected,
            "-O{level}"
        );
    }
}

#[test]
fn a_mut_ref_binding_still_cannot_write_through_a_ref() {
    for source in [
        r#"
main() {
    m as mut Map<int, int> = Map();
    r as mut Ref<Map<int, int>> = m.ref();
    r.put(1, 2);
    gone as ~int = r.remove(1);
}
"#,
        r#"
struct Box { m as mut Map<int, int>; xs as mut List<int>; }
main() {
    b as mut Box = Box { m = Map(), xs = [1] };
    s as mut Ref<Box> = b.ref();
    gone as ~int = s::m.remove(1);
    s::xs.pop();
}
"#,
        r#"
read(r as Ref<Map<int, int>>) (pure) {
    gone as ~int = r.remove(1);
    r.put(1, 2);
}
main() {}
"#,
    ] {
        let case = Case::new(source);
        let out = case.run("check", "");
        let text = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{text}");
        assert!(text.contains("E5005"), "{text}");
        assert!(text.contains("only reads"), "{text}");
        assert!(text.contains("MutRef"), "{text}");
    }
}

#[test]
fn remove_in_pure_across_a_module_boundary_is_refused() {
    let root = std::env::temp_dir().join(format!(
        "fortis-map-remove-module-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&root).unwrap();
    std::fs::write(
        root.join("writer.ft"),
        r#"
public drop_one(m as MutRef<Map<int, int>>, k as int) (io) {
    gone as ~int = m.remove(k);
    if gone.or(0) == 0 {
        std::io::print("none");
    }
}
"#,
    )
    .unwrap();
    let main = root.join("main.ft");
    std::fs::write(
        &main,
        r#"
use writer;
clean(m as MutRef<Map<int, int>>) (pure) {
    writer::drop_one(m, 1);
}
main() {}
"#,
    )
    .unwrap();
    let out = native::cli("check", &main, b"", "");
    let _ = std::fs::remove_dir_all(&root);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("E6002"), "{text}");
    assert!(text.contains("write"), "{text}");
}

#[test]
fn remove_never_leaks_owned_values_or_atomic_rollbacks() {
    let source = r#"
cell Shelf {
    items as mut Map<string, string> = Map();
    mut state.fill() {
        state::items.put("a", "one");
        state::items.put("b", "two");
    }
    atomic mut state.take_and_fail(k as string, keep as bool) as ~string {
        gone as string = state::items.remove(k)?;
        ~{ state::items.put(k, gone); }
        if !keep { return ~; }
        return gone;
    }
    state.summary() as string {
        view as Ref<Map<string, string>> = state::items.ref();
        a as string = view.get("a").then { |s| s.copy() }.or("-");
        b as string = view.get("b").then { |s| s.copy() }.or("-");
        n as int = state::items.len();
        return "{n} {a} {b}";
    }
}
main() {
    m as mut Map<string, string> = Map();
    for i in 0..3 {
        key as string = "k{i}";
        val as string = "v{i}";
        m.put(key, val);
    }
    drop as ~string = m.remove("k1");
    std::io::print("{drop.or("-")}");
    for i in 0..3 {
        gone as ~string = m.remove("k{i}");
        std::io::print("{gone.or("-")}");
    }
    m.put("direct", "owned");
    m.remove("direct")~;
    nested as mut Map<string, ~string> = Map();
    text as ~string = "nested";
    nested.put("n", text);
    removed as ~(~string) = nested.remove("n");
    match removed {
        v as string => { std::io::print("{v}"); },
        _w as ~string => { std::io::print("empty value"); },
        ~ => { std::io::print("no key"); },
    };
    shelf as Cell<Shelf> = create Shelf();
    shelf.post().fill();
    failed as ~string = shelf.ask().take_and_fail("a", false);
    stopped as string = failed.or("missing");
    std::io::print("{stopped} {shelf.ask().summary()}");
    committed as ~string = shelf.ask().take_and_fail("a", true);
    kept as string = committed.or("missing");
    std::io::print("{kept} {shelf.ask().summary()}");
}
"#;
    check_clean_on_both_levels(
        source,
        "v1\nv0\n-\nv2\nnested\nmissing 2 one two\none 1 - two\n",
    );
}
