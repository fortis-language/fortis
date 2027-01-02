#[path = "support/native.rs"]
mod native;

use std::path::{Path, PathBuf};
use std::process::Output;

fn compiler(command: &str, source: &Path) -> Output {
    native::cli(command, source, b"", "")
}

fn workshop(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "fortis-native-warn-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn source(name: &str, text: &str) -> (PathBuf, PathBuf) {
    let dir = workshop(name);
    let path = dir.join("probe.ft");
    std::fs::write(&path, text).unwrap();
    (dir, path)
}

fn example(rel: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join(rel);
    assert!(path.is_file(), "{}", path.display());
    path
}

fn occurrences(text: &[u8], what: &str) -> usize {
    String::from_utf8_lossy(text).matches(what).count()
}

#[test]
fn a_trap_prints_the_same_warnings_as_run() {
    for rel in [
        "examples/endless_recursion.ft",
        "probes/actions/13_walk_change.ft",
    ] {
        let path = example(rel);
        let run = compiler("run", &path);
        let native = compiler("native", &path);
        assert_eq!(native.status.code(), run.status.code(), "{rel}");
        assert_eq!(native.stdout, run.stdout, "{rel}");
        assert_eq!(
            native.stderr,
            run.stderr,
            "{rel}: stderr разошёлся\nrun:\n{}\nnative:\n{}",
            String::from_utf8_lossy(&run.stderr),
            String::from_utf8_lossy(&native.stderr)
        );
        let said = String::from_utf8_lossy(&native.stderr);
        assert!(
            said.contains("runtime trap"),
            "{rel}: авария не названа"
        );
    }
}

#[test]
fn a_clean_native_prints_each_warning_once() {
    let (dir, path) = source(
        "clean",
        "main() { unused as int = 1; std::io::print(\"ok\"); }",
    );
    let native = compiler("native", &path);
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, b"ok\n");
    assert_eq!(occurrences(&native.stderr, "warning[W1001]"), 1);
    assert_eq!(occurrences(&native.stderr, "compiled with 1 warning"), 1);
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn a_refusal_keeps_each_warning_once() {
    let (dir, path) = source(
        "refused",
        "main() {
             unused as int = 1;
             lo as i128 = 1;
             hi as i128 = 3;
             for n in lo..hi { std::io::print(\"{n}\"); }
         }",
    );
    let built = compiler("build", &path);
    assert_eq!(built.status.code(), Some(1), "{built:?}");
    assert_eq!(occurrences(&built.stderr, "warning[W1001]"), 1);
    assert_eq!(occurrences(&built.stderr, "error[E9005]"), 1);
    assert_eq!(occurrences(&built.stderr, "compiled with"), 0);
    std::fs::remove_dir_all(dir).unwrap();
}
