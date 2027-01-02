#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/cells.rs"]
mod cells;

use cells::{run_compiler, three_ways};
use std::process::Output;

fn said(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

fn failed(text: &str, code: &str) -> String {
    let out = run_compiler("check", text);
    let text = said(&out);
    assert!(!out.status.success(), "expected {code}: {text}");
    assert!(text.contains(code), "expected {code}: {text}");
    text
}

const ORDERED: &str = r#"
min<T: ordered>(a as T, b as T) as T (pure) {
    if a < b { return a; }
    return b;
}

max<T: ordered>(a as T, b as T) as T (pure) {
    if a > b { return a; }
    return b;
}

clamp<T: ordered>(
    x as T, low as T, high as T,
) as T (pure) requires low <= high {
    if x < low { return low; }
    if x > high { return high; }
    return x;
}

relay<T: ordered>(a as T, b as T) as T (pure) {
    return min(a, b);
}

same<T: ordered>(a as T, b as T) as bool (pure) {
    return a == b;
}
"#;

#[test]
fn ordered_works_for_every_ordered_type() {
    let text = format!(
        "{ORDERED}
main() {{
    std::io::print(\"{{min(2, 3)}} {{max(2, 3)}} {{relay(2, 3)}}\");
    std::io::print(\"{{min(\"b\", \"a\")}} {{max(\"b\", \"a\")}}\");
    std::io::print(\"{{clamp(5, 0, 3)}}\");
    std::io::print(\"{{clamp(\"bb\", \"aa\", \"cc\")}}\");
    std::io::print(\"{{min('b', 'a')}} {{clamp('b', 'a', 'c')}}\");
    std::io::print(\"{{same(\"a\", \"a\")}} {{same(1, 2)}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn ordered_covers_i8_char_and_decimal() {
    let text = format!(
        "{ORDERED}
main() {{
    x as i8 = 5;
    y as i8 = 2;
    c as char = 'b';
    d as char = 'a';
    std::io::print(\"{{min(x, y)}} {{max(x, y)}}\");
    std::io::print(\"{{min(c, d)}} {{clamp(5d, 0d, 3d)}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn ordered_rejects_a_record_at_the_call() {
    let text = format!(
        "{ORDERED}
struct Point {{ x as int; }}
main() {{
    p as Point = Point {{ x = 1 }};
    std::io::print(\"{{min(p, p)::x}}\");
}}
"
    );
    let text = failed(&text, "E4019");
    assert!(text.contains("`Point` is not ordered"), "{text}");
    assert!(text.contains("`T` is declared `ordered`"), "{text}");
}

#[test]
fn a_generic_body_without_the_bound_is_rejected_once() {
    let text = r#"
min<T: ordered>(a as T, b as T) as T (pure) {
    if a < b { return a; }
    return b;
}

relay<T>(a as T, b as T) as T (pure) {
    return min(a, b);
}

main() {}
"#;
    let text = failed(text, "E4019");
    assert!(text.contains("`T` is not ordered"), "{text}");
}

const EQUATABLE: &str = r#"
struct Box<T> { value as T; }
struct Tag<T> { n as int; }

same<T: equatable>(a as T, b as T) as bool (pure) {
    return a == b;
}

same_box<T: equatable>(
    a as Box<T>, b as Box<T>,
) as bool (pure) {
    return a == b;
}

same_tag<T>(a as Tag<T>, b as Tag<T>) as bool (pure) {
    return a == b;
}

any_span<T>(a as Span<T>, b as Span<T>) as bool (pure) {
    return a == b;
}

any_opt_span<T>(
    a as ~Span<T>, b as ~Span<T>,
) as bool (pure) {
    return a == b;
}

same_opt<T: equatable>(a as ~T, b as ~T) as bool (pure) {
    return a == b;
}

same_list<T: equatable>(
    a as List<T>, b as List<T>,
) as bool (pure) {
    return a == b;
}
"#;

#[test]
fn equatable_accepts_flat_records_and_compares_fields() {
    let text = format!(
        "{EQUATABLE}
main() {{
    std::io::print(\"{{same(1, 1)}}\");
    a as Box<int> = Box::<int> {{ value = 1 }};
    b as Box<int> = Box::<int> {{ value = 1 }};
    std::io::print(\"{{same_box(a, b)}}\");
    t1 as Tag<int> = Tag::<int> {{ n = 1 }};
    t2 as Tag<int> = Tag::<int> {{ n = 1 }};
    std::io::print(\"{{same_tag(t1, t2)}}\");
    x as ~int = 1;
    y as ~int = 1;
    std::io::print(\"{{same_opt(x, y)}}\");
    l1 as List<int> = [1, 2];
    l2 as List<int> = [1, 2];
    std::io::print(\"{{same_list(l1, l2)}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn equatable_rejects_a_function_argument() {
    let text = format!(
        "{EQUATABLE}
f(x as int) as int {{ return x; }}
main() {{ std::io::print(\"{{same(f, f)}}\"); }}
"
    );
    let text = failed(&text, "E4019");
    assert!(
        text.contains("function values cannot be compared"),
        "{text}"
    );
}

#[test]
fn equatable_rejects_a_function_inside_a_record() {
    let text = format!(
        "{EQUATABLE}
f(x as int) as int {{ return x; }}
main() {{
    a as Box<(int) as int> = Box::<(int) as int> {{
        value = f,
    }};
    std::io::print(\"{{same_box(a, a)}}\");
}}
"
    );
    let text = failed(&text, "E4019");
    assert!(text.contains("`T` is declared `equatable`"), "{text}");
}

#[test]
fn equality_without_the_bound_is_rejected() {
    let text = r#"
same<T>(a as T, b as T) as bool { return a == b; }
main() {}
"#;
    let text = failed(text, "E4019");
    assert!(text.contains("`T` cannot be compared"), "{text}");
}

#[test]
fn span_equality_needs_no_element_capability() {
    let text = format!(
        "{EQUATABLE}
main() {{
    arena(Resource::bytes(256), \"s\") {{ |r|
        x as Span<int> = r.alloc(1);
        y as Span<int> = r.alloc(1);
        f as () as int (no_capture) = () as int {{ return 7; }};
        p as Span<() as int (no_capture)> = r.alloc(f);
        q as Span<() as int (no_capture)> = r.alloc(f);
        std::io::print(\"{{any_span(x, y)}} {{any_span(p, q)}}\");
        a as ~Span<int> = x;
        b as ~Span<int> = x;
        c as ~Span<int> = a.when {{ |v| false }};
        std::io::print(\"{{any_opt_span(a, b)}} {{any_opt_span(a, c)}}\");
        xs as List<Span<int>> = [x, y];
        ys as List<Span<int>> = [x, y];
        std::io::print(\"{{xs == ys}}\");
    }};
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn a_recursive_record_closes_its_equality() {
    let text = format!(
        "{EQUATABLE}
entity Node {{ n as int; next as ~Node; }}
same_node<T: equatable>(a as T, b as T) as bool (pure) {{
    return a == b;
}}
main() {{
    a as Node = Node {{ n = 1, next~ }};
    b as Node = Node {{ n = 1, next~ }};
    std::io::print(\"{{same_node(a, b)}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn growing_equality_is_rejected_conservatively() {
    let text = format!(
        "{EQUATABLE}
entity G<T> {{ n as T; next as ~G<G<T>>; }}
main() {{
    a as G<int> = G {{ n = 1, next~ }};
    b as G<int> = G {{ n = 1, next~ }};
    std::io::print(\"{{same(a, b)}}\");
}}
"
    );
    let text = failed(&text, "E4019");
    assert!(text.contains("`G<i64>` cannot be compared"), "{text}");
}

#[test]
fn no_capability_opens_a_map_key() {
    let text = r#"
map_of<T: ordered + equatable + copyable + printable>(
    m as Map<T, int>,
) as int {
    return m.len();
}
main() {}
"#;
    let text = failed(text, "E4005");
    assert!(text.contains("cannot be a map key"), "{text}");
}

const COPYABLE: &str = r#"
struct Pair { a as int; b as int; }
struct Pair2<T> { a as T; }

copy_all<T: copyable>(xs as List<T>) as List<T> {
    return xs.copy();
}

collect<T: copyable>(xs as List<~T>) as List<T> {
    return xs.found();
}

all_of<T: copyable>(xs as List<~T>) as ~List<T> {
    return xs.all();
}

copy_pair<T: copyable>(p as Pair2<T>) as Pair2<T> {
    return p.copy();
}

map_copy<T: copyable>(
    m as Map<int, T>,
) as Map<int, T> {
    return m.copy();
}
"#;

#[test]
fn copyable_allows_a_flat_element() {
    let text = format!(
        "{COPYABLE}
main() {{
    xs as List<int> = [1, 2];
    ys as List<int> = copy_all(xs);
    std::io::print(\"{{ys.len()}}\");
    es as List<~int> = [1];
    got as List<int> = collect(es);
    std::io::print(\"{{got.len()}}\");
    m as mut Map<int, int> = Map();
    m.put(1, 2);
    mc as Map<int, int> = map_copy(m);
    std::io::print(\"{{mc.len()}}\");
    ps as List<Pair> = [Pair {{ a = 1, b = 2 }}];
    qs as List<Pair> = copy_all(ps);
    std::io::print(\"{{qs.len()}}\");
    es2 as List<~int> = [2];
    all as ~List<int> = all_of(es2);
    std::io::print(\"{{all.or([]).len()}}\");
    p2 as Pair2<int> = Pair2::<int> {{ a = 3 }};
    q2 as Pair2<int> = copy_pair(p2);
    std::io::print(\"{{q2::a}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn copyable_rejects_a_string_element_at_the_call() {
    let text = format!(
        "{COPYABLE}
main() {{
    xs as List<string> = [\"a\"];
    ys as List<string> = copy_all(xs);
}}
"
    );
    let text = failed(&text, "E5016");
    assert!(text.contains("`T` is declared `copyable`"), "{text}");
}

#[test]
fn copyable_in_a_body_needs_the_bound() {
    let text = r#"
copy_all<T>(xs as List<T>) as List<T> {
    return xs.copy();
}
main() {}
"#;
    let text = failed(text, "E5016");
    assert!(text.contains("<T: copyable>"), "{text}");
}

#[test]
fn a_bare_parameter_has_no_copy() {
    let text = r#"
copy_one<T>(x as T) as T {
    return x.copy();
}
main() {}
"#;
    let text = failed(text, "E5016");
    assert!(text.contains("<T: copyable>"), "{text}");
}

const PRINTABLE: &str = r#"
struct Flat { n as int; }
struct Held { n as ~int; }
struct WithSpan { v as Span<int>; }

show_it<T: printable>(a as T) { std::io::print("{a}"); }
"#;

#[test]
fn printable_accepts_flat_values() {
    let text = format!(
        "{PRINTABLE}
enum Color {{ red, green }}
f(x as int) as int {{ return x; }}
main() {{
    show_it(1);
    show_it(\"text\");
    show_it(Flat {{ n = 1 }});
    show_it(Color::red);
    xs as List<int> = [1];
    show_it(xs);
    m as mut Map<string, int> = Map();
    m.put(\"a\", 1);
    show_it(m);
    show_it(f);
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn printable_rejects_absent_and_view_values() {
    let cases = [
        "a as ~int = 1; show_it(a);".to_string(),
        "arena(Resource::bytes(64), \"s\") { |r| \
         v as Span<int> = r.alloc(1); show_it(v); };"
            .to_string(),
        "v as Held = Held { n = 1 }; show_it(v);".to_string(),
        "arena(Resource::bytes(64), \"s\") { |r| \
         v as WithSpan = WithSpan { v = r.alloc(1) }; \
         show_it(v); };"
            .to_string(),
        "xs as List<~int> = [1]; show_it(xs);".to_string(),
    ];
    for case in cases {
        let text = format!(
            "{PRINTABLE}
main() {{ {case} }}
"
        );
        let text = failed(&text, "E4006");
        assert!(text.contains("`T` is declared `printable`"), "{text}");
    }
}

#[test]
fn printable_inside_a_body_needs_the_bound() {
    let text = r#"
show_it<T>(a as T) { std::io::print("{a}"); }
main() {}
"#;
    let text = failed(text, "E4006");
    assert!(text.contains("<T: printable>"), "{text}");
}

#[test]
fn printable_keeps_concrete_calls_unchanged() {
    let text = r#"
main() {
    a as ~int = 1;
    std::io::print("{a.or(0)}");
}
"#;
    three_ways(text, 0);
    let text = r#"
main() {
    a as ~int = 1;
    std::io::print("{a}");
}
"#;
    let text = failed(text, "E4006");
    assert!(text.contains("may be absent"), "{text}");
}

#[test]
fn a_handle_has_all_three_capabilities() {
    let text = r#"
use std::pool;

struct Node { v as int; }

same<T: equatable>(a as T, b as T) as bool (pure) {
    return a == b;
}

show_it<T: printable>(a as T) { std::io::print("{a}"); }

main() {
    p as mut pool::Pool<Node> = pool::Pool::<Node>();
    h as pool::Handle<Node> = p.insert(Node { v = 1 }).or_stop("h");
    show_it(h.duplicate());
    std::io::print("{same(h.duplicate(), h.duplicate())}");
    h2 as pool::Handle<Node> = h.copy();
    std::io::print("{same(h, h2)}");
}
"#;
    three_ways(text, 0);
}

#[test]
fn parser_rejects_a_type_bound() {
    failed("struct Box<T: ordered> { value as T; } main()
            {}", "E2001");
    failed("entity E<T: copyable> { n as T; } main() {}", "E2001");
    failed("cell C<T: printable> { n as T; } main() {}", "E2001");
}

#[test]
fn parser_rejects_a_contract_bound() {
    let text = failed(
        "f<T, (E): ordered>(x as T) as T { return x; } main() {}",
        "E2001",
    );
    assert!(text.contains("effect parameter"), "{text}");
}

#[test]
fn parser_rejects_a_repeated_capability() {
    let text = failed(
        "f<T: ordered + ordered>(x as T) as T { return x; } main() {}",
        "E3003",
    );
    assert!(text.contains("already a bound"), "{text}");
}

#[test]
fn parser_names_the_closed_capability_list() {
    let text = failed(
        "f<T: sortable>(x as T) as T { return x; } main() {}",
        "E4002",
    );
    assert!(!text.is_empty());
}

const MATH: &str = r#"
use std::math;

main() {
    std::io::print("{math::min_i64(3, 2)} {math::max_i64(3, 2)}");
    std::io::print("{math::clamp_i64(5, 0, 3)}");
    std::io::print("{math::clamp_i8(5, 0, 3)}");
    std::io::print("{math::clamp_decimal(5d, 0d, 3d)}");
    std::io::print("{math::min(2, 3)} {math::max("a", "b")}");
    std::io::print("{math::clamp(2, 0, 5)}");
}
"#;

#[test]
fn std_math_keeps_old_names_and_gains_generic_ones() {
    three_ways(MATH, 0);
}

#[test]
fn std_math_rejects_a_false_condition_before_run() {
    let text = r#"
use std::math;
main() {
    n as int = math::clamp(0, 10, -10);
    std::io::print("{n}");
}
"#;
    failed(text, "E6018");
}

#[test]
fn std_math_traps_for_dynamic_bounds() {
    let text = r#"
use std::math;

show(low as int, high as int) {
    std::io::print("{math::clamp(0, low, high)}");
}

main() {
    show(4, 10);
    show(10, -10);
}
"#;
    let out = three_ways(text, 101);
    assert_eq!(out.stdout, b"4\n");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("R1020"),
        "{out:?}"
    );
}

fn two_lines(text: &str, first: &str, second: &str) {
    let out = three_ways(text, 0);
    let stdout =
        String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n");
    let lines: Vec<&str> = stdout.trim_end().split('\n').collect();
    assert_eq!(lines.first().copied(), Some(first), "{stdout}");
    assert_eq!(lines.get(1).copied(), Some(second), "{stdout}");
}

#[test]
fn growing_recursion_stops_in_printable_and_equality() {
    let show = r#"
struct G<T> { kids as List<G<List<T>>>; }
f<T: printable>() {}
main() { f::<G<int>>(); }
"#;
    failed(show, "E4006");

    let eq = r#"
struct G<T> { kids as List<G<List<T>>>; }
same<T>(a as G<T>, b as G<T>) as bool { return a == b; }
main() {
    a as G<int> = G { kids = [] };
    b as G<int> = G { kids = [] };
    std::io::print("{same(a, b)}");
}
"#;
    failed(eq, "E4019");
}

#[test]
fn mut_ref_to_generic_list_still_requires_printable() {
    let text = r#"
show<T>(a as MutRef<List<T>>) { std::io::print("{a}"); }
main() {
    xs as mut List<~int> = [1];
    view as MutRef<List<~int>> = xs.mut_ref();
    show(view);
}
"#;
    failed(text, "E4006");
}

#[test]
fn generic_call_inside_requires_specializes_all_three_ways() {
    let text = r#"
before<T: ordered>(a as T, b as T) as bool (pure) {
    return a <= b;
}

pass<U: ordered>(a as U, b as U)
as ~U (pure) requires before::<U>(a, b) {
    return a;
}

show(a as int, b as int, s as string, t as string) {
    std::io::print("{pass(a, b).or(99)} {pass(s, t).or("no")}");
}

main() {
    show(1, 2, "a", "b");
    show(2, 2, "z", "z");
}
"#;
    two_lines(text, "1 a", "2 z");

    let nested = r#"
before<T: ordered>(a as T, b as T) as bool (pure) {
    return a <= b;
}

middle<V: ordered>(a as V, b as V)
as ~bool (pure) requires before::<V>(a, b) {
    return true;
}

pass<U: ordered>(a as U, b as U)
as ~U (pure) requires middle::<U>(a, b).or(false) {
    return a;
}

show(a as int, b as int, s as string, t as string) {
    std::io::print("{pass(a, b).or(99)} {pass(s, t).or("no")}");
}

main() {
    show(1, 2, "a", "b");
    show(2, 2, "z", "z");
}
"#;
    two_lines(nested, "1 a", "2 z");

    let opt_req = r#"
id<T: equatable>(x as ~T) as ~T (pure) requires x == x {
    return x;
}

main() {
    n as int = 4;
    miss as ~int = n.when { |v| v < 0 };
    std::io::print("{id::<int>(4).or(9)}");
    std::io::print("{id::<int>(miss).or(9)}");
}
"#;
    two_lines(opt_req, "4", "9");
}

#[test]
fn anonymous_function_in_generic_requires_uses_the_callee_type_arguments() {
    let source = r#"
apply<T>(f as (T, T) as bool (pure), x as T, y as T) as bool (pure) {
    return f(x, y);
}
pass<U: ordered>(value as U, high as U) as ~U
(pure) requires apply::<U>(
    (x as U, y as U) as bool (pure) { x <= y }, value, high,
) {
    return value;
}
main() {
    x as int = 7;
    y as string = "text";
    std::io::print("{pass(x, 8).or(0)}");
    std::io::print("{pass(y, "zz").or("missing")}");
}
"#;
    two_lines(source, "7", "text");
}

#[test]
fn finite_nested_generic_types_remain_equatable_and_printable() {
    let text = r#"
struct A<T> { x as T; }
struct B<T> { y as A<A<A<T>>>; }

same<T: equatable>(a as T, b as T) as bool { return a == b; }
show<T: printable>(v as T) { std::io::print("{v}"); }

main() {
    u as A<B<int>> = A {
        x = B { y = A { x = A { x = A { x = 7 } } } },
    };
    v as A<B<int>> = A {
        x = B { y = A { x = A { x = A { x = 7 } } } },
    };
    w as A<B<int>> = A {
        x = B { y = A { x = A { x = A { x = 7 } } } },
    };
    std::io::print("{same(u, v)}");
    show(w);
}
"#;
    let out = three_ways(text, 0);
    let stdout =
        String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n");
    assert!(stdout.starts_with("true\n"), "{stdout}");

    let rec_enum = r#"
enum Tree { leaf, node(next as List<Tree>) }
struct Wrap { tree as Tree; }
need<T: equatable>() {}
main() { need::<Wrap>(); }
"#;
    let out = run_compiler("check", rec_enum);
    assert!(out.status.success(), "{}", said(&out));
}

#[test]
fn explicit_second_type_arg_underlines_second_and_ordered_is_one_error() {
    let second = r#"
f<T: ordered, U: ordered>() {}
main() { f::<int, bool>(); }
"#;
    let err = failed(second, "E4019");
    assert!(err.contains("^^^^"), "{err}");
    assert!(err.contains(":3:19"), "expected span on `bool`: {err}");

    let single = r#"
f<T: ordered>() {}
main() { f::<() as int>(); }
"#;
    let err = failed(single, "E4019");
    assert_eq!(err.matches("error[E4019]").count(), 1, "{err}");
}
