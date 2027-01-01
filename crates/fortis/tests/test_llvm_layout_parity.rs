use fortis_check::{Layout, Size};
use fortis_diagnostics::{Sink, SourceFile};
use fortis_lexer::Lexer;
use fortis_llvm::layout::{self, Kind, Leaf, Shape};

#[test]
fn packed_offsets_and_sizes_match_the_checker() {
    let variants = (0..257).map(|i| format!("v{i}(value as u32)")).collect::<Vec<_>>().join(",\n");
    let source = format!(r#"
enum Small {{
    one(amount as decimal),
    two
}}
enum Wide {{
    {variants}
}}
struct Link {{
    val as int;
    next as ~Node;
    tag as int;
}}
entity Node {{
    link as Link;
}}
struct Scalars {{
    b as bool;
    c as char;
    s8 as i8;
    s16 as i16;
    s32 as i32;
    s64 as i64;
    s128 as i128;
    u8v as u8;
    u16v as u16;
    u32v as u32;
    u64v as u64;
    f32v as f32;
    f64v as float;
    amount as decimal;
    opt as ~i8;
    amount_opt as ~decimal;
    nested as ~(~int);
}}
struct Probe {{
    link as Link;
    small as Small;
    wide as Wide;
    vals as Scalars;
    absent_node as ~Node;
}}
main() {{}}
"#);
    let file = SourceFile::new(0, "layout.ft", &source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = fortis_parser::parse(tokens, &mut sink);
    fortis_check::check_artifact(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let checked = Layout::new(&program);
    let types = ["Link", "Small", "Wide", "Scalars", "Probe"].map(|name| checked.resolve(name).unwrap());
    let (kinds, shapes) = layout::layouts(&program, &types).unwrap();
    let link = shapes.iter().find(|shape| shape.name == "Link").unwrap();
    assert_eq!(link.fields[1], Kind::Maybe(layout::Inner::from_kind(Kind::Handle).unwrap()));
    assert_eq!(layout::offsets(link, &shapes).unwrap(), [0, 8, 17]);
    assert_eq!(layout::tag_bytes(&shapes[1]), 1);
    assert_eq!(layout::tag_bytes(&shapes[2]), 2);
    assert_eq!(layout::kind_size(kinds[1], &shapes).unwrap(), 21);
    assert_eq!(layout::kind_size(kinds[2], &shapes).unwrap(), 6);

    for i in [0, 1, 2, 3] {
        assert_eq!(
            checked.size_of(&types[i]),
            Size::Fixed(u64::from(layout::kind_size(kinds[i], &shapes).unwrap())),
            "{:?}", types[i],
        );
    }
}

#[test]
fn invalid_layout_geometry_returns_errors() {
    let cycle = Shape::record("cycle", vec![Kind::Record(0)]);
    let err = layout::kind_size(Kind::Record(0), &[cycle]).unwrap_err();
    assert!(err.to_string().contains("value recursion"));

    let too_large = Shape::record("oversized", vec![Kind::Maybe(layout::Inner { leaf: Leaf::Bool, depth: u32::MAX })]);
    let err = layout::offsets(&too_large, &[]).unwrap_err();
    assert!(err.to_string().contains("oversized field 1: packed layout exceeds 32-bit"));
    let mut variant = Shape::record("full", vec![]);
    variant.payload_bytes = u32::MAX;
    let end_overflow = Shape::record("last", vec![Kind::Variant(0), Kind::Bool]);
    assert!(layout::offsets(&end_overflow, &[variant]).unwrap_err().to_string().contains("last field 2"));
}
