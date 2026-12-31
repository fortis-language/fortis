use std::fs;
use std::path::{Path, PathBuf};

use fortis_check::Layout;
use fortis_llvm::layout::{Kind, Shape, VariantCase, layouts, offsets, tag_bytes};
use fortis_diagnostics::Sink;

/// Comparison summary: checked count, skipped count, and mismatches.
#[derive(Default)]
struct Tally {
    checked: usize,
    skipped: usize,
    faults: Vec<String>,
}

/// Compare language-level and LLVM layouts for all declared types in a file.
fn agree(path: &Path, tally: &mut Tally) {
    let shown = path.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (_, program) = fortis::load(&shown, &mut sink);
    let Ok(program) = program else {
        return;
    };
    if sink.has_errors() {
        return;
    }
    let layout = Layout::new(&program);
    let name = path.file_name().unwrap().to_string_lossy();

    for d in &program.types {
        let Some(ty) = layout.resolve(&d.name) else {
            continue;
        };
        let Some(places) = layout.offsets(&ty) else {
            continue;
        };
        let Ok((kinds, shapes)) = layouts(&program, &[ty]) else {
            tally.skipped += 1;
            continue;
        };
        let [Kind::Record(id)] = kinds.as_slice() else {
            tally.skipped += 1;
            continue;
        };
        let shape = &shapes[*id as usize];
        let Ok(theirs) = offsets(shape, &shapes) else {
            tally.faults.push(format!(
                "{name}, {}: LLVM раскладку не дал",
                d.name
            ));
            continue;
        };
        let ours: Vec<u64> = places.iter().map(|p| p.at).collect();
        if ours != theirs {
            tally.faults.push(format!(
                "{name}, {}: мерка {ours:?}, LLVM {theirs:?}",
                d.name
            ));
        }
        tally.checked += 1;
    }
}

#[test]
fn our_model_and_llvm_agree_on_every_declared_type() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("examples");
    let mut tally = Tally::default();
    for entry in fs::read_dir(&dir).expect("каталог с примерами")
    {
        let path = entry.expect("файл").path();
        if path.extension().and_then(|e| e.to_str()) == Some("ft") {
            agree(&path, &mut tally);
        }
    }
    assert!(tally.faults.is_empty(), "{}", tally.faults.join("
"));
    assert!(tally.checked > 0, "ни одного типа не сверено");
    println!(
        "раскладок сверено: {}, пропущено: {}",
        tally.checked, tally.skipped
    );
}

/// Enum and decimal inside a record: decimal carries padding bytes and enums
/// carry a tag byte only when they have more than one variant.
const MIXED: &str = "enum Choice {
    nothing,
    some(n as int)
}

enum Only {
    one(n as int, d as decimal)
}

struct Price { amount as decimal; flag as bool; }

struct Holder {
    choice as Choice;
    only as Only;
    price as Price;
    tail as bool;
}

main() {
}
";

fn workspace(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "lang-layout-agrees-{}-{name}", std::process::id()));
    fs::create_dir_all(&dir).expect("временный каталог");
    dir
}

#[test]
fn enums_and_decimals_inside_a_record_agree_too() {
    let dir = workspace("mixed");
    let path = dir.join("mixed.ft");
    fs::write(&path, MIXED).expect("программа записана");
    let mut tally = Tally::default();
    agree(&path, &mut tally);
    fs::remove_dir_all(&dir).expect("временный каталог удалён");
    assert!(tally.faults.is_empty(), "{}", tally.faults.join("
"));
    assert_eq!((tally.checked, tally.skipped), (2, 0));
}

/// Record field containing a 257-variant enum (tag requires two bytes).
#[test]
fn an_enum_of_257_variants_inside_a_record_agrees_too() {
    let names: Vec<String> =
        (0..256).map(|n| format!("V{n}")).collect();
    let source = format!(
        "enum Big {{ {}, last(n as int) }}
struct Holder {{ big as Big; tail as bool; }}
main() {{
}}
",
        names.join(", ")
    );
    let dir = workspace("big");
    let path = dir.join("big.ft");
    fs::write(&path, source).expect("программа записана");
    let mut tally = Tally::default();
    agree(&path, &mut tally);
    fs::remove_dir_all(&dir).expect("временный каталог удалён");
    assert!(tally.faults.is_empty(), "{}", tally.faults.join("
"));
    assert_eq!((tally.checked, tally.skipped), (1, 0));
}

/// Tag-width rule is defined in both the checker and codegen; verify both
/// agree on every boundary value.
#[test]
fn the_model_and_the_machine_give_the_tag_one_width() {
    for count in [1, 2, 256, 257, 65_536, 65_537] {
        let mut shape = Shape::record("Many", Vec::new());
        shape.variants = (0..count)
            .map(|n| VariantCase {
                name: format!("V{n}"),
                field_names: Vec::new(),
                boxed: Vec::new(),
                payload_size: 0,
                fields: Vec::new(),
            })
            .collect();
        let machine = u64::from(tag_bytes(&shape));
        assert_eq!(fortis_check::tag_bytes(count), machine, "{count}");
    }
}
