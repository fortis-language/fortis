use std::path::{Path, PathBuf};
use std::process::Command;

#[test]
fn the_library_exports_exactly_the_promised_names() {
    let Some(library) = built_library() else {
        assert!(
            std::env::var("FORTIS_STRICT_EXPORTS").is_err(),
            "библиотеки нет, а свод требует проверенных имён"
        );
        eprintln!("библиотеки нет: имена не проверены");
        return;
    };
    let Some(tool) = reader() else {
        eprintln!("llvm-nm не найден: имена не проверены");
        return;
    };
    let out = Command::new(tool)
        .arg("--defined-only")
        .arg(&library)
        .output()
        .expect("llvm-nm запускается");
    let shown = String::from_utf8_lossy(&out.stdout);
    let defined: Vec<&str> = shown
        .lines()
        .filter_map(|line| line.strip_prefix("00000000 T "))
        .collect();
    for name in [
        "fortis_alloc",
        "fortis_free",
        "fortis_trap",
        "fortis_trap_because",
        "fortis_write_int",
        "fortis_write_text",
        "fortis_float_text",
        "fortis_read_line",
        "fortis_utf8_char_at",
        "fortis_utf8_from_bytes",
        "fortis_parse_f64",
        "fortis_read_byte",
        "fortis_read_char",
        "fortis_write_err",
        "fortis_cell_open",
        "fortis_cell_get",
        "fortis_cell_close",
    ] {
        let shipped = defined.contains(&name);
        assert!(shipped, "{name} не вывезен:\n{shown}");
    }
    let ours: Vec<&&str> =
        defined.iter().filter(|n| n.starts_with("fortis_")).collect();
    assert_eq!(ours.len(), 17, "{ours:?}");
}

/// Locates the built static runtime library.
///
/// The filename varies by platform (`fortis_runtime.lib` on MSVC,
/// `libfortis_runtime.a` elsewhere). Because this test runs inside `cargo test`, it
/// searches upward from the test binary's directory to find the active profile
/// directory (for example `<profile>/deps` or deeper layouts) rather than
/// hardcoding `debug`.
fn built_library() -> Option<PathBuf> {
    let me = std::env::current_exe().ok()?;
    me.ancestors().skip(1).find_map(|dir| {
        ["fortis_runtime.lib", "libfortis_runtime.a"]
            .iter()
            .map(|name| dir.join(name))
            .find(|path| path.exists())
    })
}

/// Locates `llvm-nm` inside the configured LLVM prefix.
fn reader() -> Option<PathBuf> {
    let prefix = std::env::var("LLVM_SYS_211_PREFIX").ok()?;
    let tool = Path::new(&prefix).join("bin").join("llvm-nm.exe");
    tool.exists().then_some(tool)
}
