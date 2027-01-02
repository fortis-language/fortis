use std::path::PathBuf;
use std::process::Command;

#[test]
fn the_library_exports_exactly_the_promised_names() {
    let library = built_library()
        .expect("статика fortis-runtime не найдена: проверьте имена после `cargo build`");
    let tool = fortis_llvm::toolchain::llvm_tool("llvm-nm");
    let out = Command::new(tool)
        .arg("--defined-only")
        .arg(&library)
        .output()
        .expect("llvm-nm запускается");
    let shown = String::from_utf8_lossy(&out.stdout);
    let defined: Vec<&str> = shown
        .lines()
        .filter_map(|line| {
            let mut fields = line.split_whitespace();
            let symbol = fields.next_back()?;
            let kind = fields.next_back()?;
            (kind == "T").then_some(symbol)
        })
        .collect();
    for name in [
        "fortis_alloc",
        "fortis_free",
        "fortis_trap",
        "fortis_trap_because",
        "fortis_write_int",
        "fortis_write_text",
        "fortis_float_text",
        "fortis_decimal_to_f64",
        "fortis_hash",
        "fortis_read_line",
        "fortis_utf8_char_at",
        "fortis_utf8_from_bytes",
        "fortis_parse_f64",
        "fortis_read_byte",
        "fortis_read_char",
        "fortis_line_open",
        "fortis_line_put",
        "fortis_line_close",
        "fortis_log_init",
        "fortis_cell_open",
        "fortis_cell_get",
        "fortis_cell_close",
        "fortis_tree_find",
        "fortis_tree_at",
        "fortis_tree_insert",
        "fortis_tree_remove",
        "fortis_tree_free",
        "fortis_sort_next",
        "fortis_finish",
        "fortis_enter",
    ] {
        let shipped = defined.contains(&name);
        assert!(shipped, "{name} не вывезен:\n{shown}");
    }
    let ours: Vec<&&str> =
        defined.iter().filter(|n| n.starts_with("fortis_")).collect();
    assert_eq!(ours.len(), 30, "{ours:?}");
}

#[test]
fn decimal_export_rounds_once() {
    use fortis_runtime::fortis_decimal_to_f64;

    assert_eq!(fortis_decimal_to_f64(0, 0, 0, 64).to_bits(), 0);
    assert_eq!(fortis_decimal_to_f64(0, 0, 28, 64).to_bits(), 0);
    assert_eq!(fortis_decimal_to_f64(123, 0, 0, 64), 123.0);
    assert_eq!(
        fortis_decimal_to_f64(3908098321120974922, 0, 6, 64),
        3908098321120.975
    );
    let max = i128::MAX;
    assert_eq!(
        fortis_decimal_to_f64(max as u64, (max >> 64) as i64, 0, 64).to_bits(),
        0x47e0000000000000
    );
    let min = i128::MIN;
    assert_eq!(
        fortis_decimal_to_f64(min as u64, (min >> 64) as i64, 0, 64).to_bits(),
        0xc7e0000000000000
    );
    assert_eq!(
        fortis_decimal_to_f64(min as u64, (min >> 64) as i64, 28, 64).to_bits(),
        0xc20fb0f6be506019
    );
    let up: i128 = 167772170000000000001;
    let down: i128 = 167772189999999999999;
    assert_eq!(
        fortis_decimal_to_f64(up as u64, (up >> 64) as i64, 13, 32).to_bits(),
        f64::from(16777218f32).to_bits()
    );
    assert_eq!(
        fortis_decimal_to_f64(down as u64, (down >> 64) as i64, 13, 32).to_bits(),
        f64::from(16777218f32).to_bits()
    );
    assert_eq!(
        fortis_decimal_to_f64(up as u64, (up >> 64) as i64, 13, 64),
        16777217.0
    );
    assert_eq!(
        fortis_decimal_to_f64(down as u64, (down >> 64) as i64, 13, 64),
        16777219.0
    );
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
