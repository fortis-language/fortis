#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/cells.rs"]
mod cells;

use cells::three_ways;

fn said(out: &std::process::Output) -> String {
    String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n")
}

const NESTED: &str =
    include_str!("../../../probes/27_match_mutref_nested.ft");

#[test]
fn nested_patterns_through_mutref_and_ref_agree_three_ways() {
    let out = three_ways(NESTED, 0);
    assert_eq!(
        said(&out),
        concat!(
            "out=14 1 4ghi 2\n",
            "map=1\n",
            "depth=5 2long\n",
            "wrap=7 3\n",
            "tail=3 7\n",
        )
    );
}

const LIST_MAP: &str =
    include_str!("../../../probes/27_match_mutref_list_map.ft");

#[test]
fn handle_fields_in_records_agree_three_ways() {
    let out = three_ways(LIST_MAP, 0);
    assert_eq!(
        said(&out),
        concat!(
            "bag=45 7ij 2 1\n",
            "lens=2 2 1\n",
            "obj=8 1\n",
            "ref=27\n",
        )
    );
}

const VARIANT_HANDLES: &str = include_str!(
    "../../../probes/27_match_mutref_variant_list_map.ft"
);

#[test]
fn handle_fields_in_enum_variants_agree_three_ways() {
    let out = three_ways(VARIANT_HANDLES, 0);
    assert_eq!(said(&out), "bag=45 37\ndead=7\n");
}

const STRUCT_TO_ENUM: &str = r#"struct Inner {
    n as int;
    s as mut string;
    xs as mut List<string>;
}

enum Wrap {
    node(inner as Inner),
    empty,
}

struct Holder {
    wrap as Wrap;
}

main() {
    h as mut Holder = Holder {
        wrap = Wrap::node {
            inner = Inner { n = 2, s = "{1}ab", xs = ["{2}cd"] },
        },
    };
    r as MutRef<Holder> = h.mut_ref();
    u as int = match r {
        Holder { wrap = Wrap::node(Inner { n, s, xs, .. }) } => {
            s = "{3}ef";
            xs.push("{4}gh");
            n + s.len() + xs.len()
        },
        _ => 0,
    };
    rv as Ref<Holder> = h.ref();
    v as int = match rv {
        Holder { wrap = Wrap::node(Inner { s, xs, .. }) } => {
            s.len() + xs.len()
        },
        _ => 0,
    };
    std::io::print("{u} {v}");
}
"#;

#[test]
fn nested_enum_inside_record_keeps_its_slot() {
    let out = three_ways(STRUCT_TO_ENUM, 0);
    assert_eq!(said(&out), "7 5\n");
}

const REBORROW_AND_ENTITY: &str = r#"struct Inner {
    x as mut int;
    xs as mut List<int>;
}

entity Node {
    value as mut int;
}

struct Mid {
    inner as Inner;
    node as Node;
}

struct Outer {
    mid as Mid;
}

main() {
    o as mut Outer = Outer {
        mid = Mid {
            inner = Inner { x = 9, xs = [3, 4] },
            node = Node { value = 7 },
        },
    };
    r as MutRef<Outer> = o.mut_ref();
    got as int = match r {
        Outer { mid = Mid { inner, .. } } => {
            rv as Ref<Inner> = inner.ref();
            rv::x + rv::xs.len()
        },
        _ => 0,
    };
    r2 as MutRef<Outer> = o.mut_ref();
    got_xs as int = match r2 {
        Outer { mid = Mid { inner = Inner { xs, .. }, .. } } => {
            lv as Ref<List<int>> = xs.ref();
            lv[1]
        },
        _ => 0,
    };
    r3 as MutRef<Outer> = o.mut_ref();
    en as int = match r3 {
        Outer { mid = Mid { node = Node { value }, .. } } => value,
        _ => 0,
    };
    ov as Ref<Outer> = o.ref();
    en_ref as int = match ov {
        Outer { mid = Mid { node = Node { value }, .. } } => value,
        _ => 0,
    };
    std::io::print("{got} {got_xs} {en} {en_ref}");
}
"#;

#[test]
fn reborrow_ref_and_nested_entity_agree_three_ways() {
    let out = three_ways(REBORROW_AND_ENTITY, 0);
    assert_eq!(said(&out), "11 4 7 7\n");
}

const SAME_FIELD_VARIANTS: &str = r#"enum Shared {
    first(xs as List<int>),
    second(pad as int, xs as List<int>),
    third(pad as List<int>, xs as List<int>),
}

enum MixedBox {
    link(xs as ~Tail),
    flat(xs as List<int>),
    nil,
}

entity Tail {
    rest as MixedBox;
}

main() {
    a as mut Shared = Shared::second { pad = 0, xs = [1] };
    ra as MutRef<Shared> = a.mut_ref();
    v1 as int = match ra {
        Shared::second(_, xs) => {
            xs.push(42);
            xs[1]
        },
        _ => 0,
    };
    b as mut Shared = Shared::third { pad = [7, 8], xs = [5] };
    rb as MutRef<Shared> = b.mut_ref();
    v2 as int = match rb {
        Shared::third(_, xs) => {
            xs.push(99);
            xs[1]
        },
        _ => 0,
    };
    bv as Ref<Shared> = b.ref();
    v3 as int = match bv {
        Shared::third(_, xs) => xs[0] + xs[1],
        _ => 0,
    };
    c as mut MixedBox = MixedBox::flat { xs = [3] };
    rc as MutRef<MixedBox> = c.mut_ref();
    v4 as int = match rc {
        MixedBox::flat(xs) => {
            xs.push(6);
            xs[0] + xs[1]
        },
        _ => 0,
    };
    std::io::print("{v1} {v2} {v3} {v4}");
}
"#;

#[test]
fn duplicate_variant_field_names_select_the_matched_case() {
    let out = three_ways(SAME_FIELD_VARIANTS, 0);
    assert_eq!(said(&out), "42 99 104 9\n");
}

const RECURSIVE_RECORD: &str = r#"entity Node {
    value as int;
    next as mut ~Node;
}

struct Wrap {
    node as Node;
}

main() {
    w as mut Wrap = Wrap {
        node = Node { value = 1, next~ },
    };
    r as MutRef<Wrap> = w.mut_ref();
    n as int = match r {
        Wrap { node = Node { value, next } } => value + 1,
        _ => 0,
    };
    std::io::print("{n}");
}
"#;

const RECURSIVE_ENUM: &str = r#"enum Tree {
    nil,
    node(left as ~Branch),
}

entity Branch {
    tree as Tree;
}

enum Outer {
    wrap(tree as Tree),
}

main() {
    t as mut Outer = Outer::wrap {
        tree = Tree::node { left = Branch { tree = Tree::nil } },
    };
    r as MutRef<Outer> = t.mut_ref();
    n as int = match r {
        Outer::wrap(Tree::node(left)) => 1,
        _ => 0,
    };
    std::io::print("{n}");
}
"#;

#[test]
fn recursive_fields_bind_in_nested_patterns() {
    for (source, output) in [(RECURSIVE_RECORD, "2\n"), (RECURSIVE_ENUM, "1\n")] {
        assert_eq!(said(&three_ways(source, 0)), output);
    }
}
