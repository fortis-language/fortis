#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

use std::path::{Path, PathBuf};
use std::process::{Output};

fn workshop() -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let no = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("часы идут вперёд")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "lang-partial-13-{}-{no}-{turn}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn compiler(command: &str, source: &Path, input: &[u8]) -> Output {
    native::cli(command, source, input, "")
}

/// Run one source through the VM and the linked executable; `run` is the reference output.
fn three_ways(text: &str, input: &[u8]) -> Output {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(&source, text).unwrap();
    let run = compiler("run", &source, input);
    let ran = compiler("native", &source, input);
    assert_eq!(ran.status.code(), run.status.code(), "{ran:?}");
    assert_eq!(ran.stdout, run.stdout, "{ran:?}");
    assert_eq!(ran.stderr, run.stderr, "{ran:?}");
    std::fs::remove_dir_all(&dir).ok();
    ran
}

fn shown(text: &str) -> String {
    String::from_utf8_lossy(&three_ways(text, b"").stdout).to_string()
}

/// Run in-process via native code and verify zero leaked blocks.
fn native_is_clean(text: &str) {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(&source, text).unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = fortis_diagnostics::Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared = fortis::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("собрано: \
                                   {:?}", sink.diagnostics()));
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    native::run_native("probe", &program, &prepared.checked, &files)
        .expect("запуск без утечек");
    assert_eq!(fortis_runtime::outstanding(), 0, "блоки остались");
    std::fs::remove_dir_all(&dir).ok();
}

/// Program rejected with the same code across all paths.
fn refused(text: &str, code: &str) {
    let dir = workshop();
    let source = dir.join("probe.ft");
    std::fs::write(&source, text).unwrap();
    for command in ["check", "run", "native"] {
        let out = compiler(command, &source, b"");
        let said = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(!out.status.success(), "{command}: {said}");
        assert!(
            said.contains(code),
            "{command}: ожидался {code}, а получено {said}"
        );
    }
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn a_field_is_given_apart_from_its_neighbour() {
    let text = r#"struct Txt {
    a as string;
    b as mut string;
}
struct Nums {
    items as mut List<int>;
    tag as mut string;
    n as mut int;
}
struct Point {
    x as mut int;
    y as int;
}
struct Line {
    start as Point;
    end as Point;
}
main() {
    p as mut Txt = Txt { a = "left", b = "right" };
    x as string = p::a;
    p::b = "changed";
    std::io::print("{x} {p::b}");
    y as string = p::b;
    std::io::print("{x} {y}");

    b as mut Nums = Nums { items = [1, 2], tag = "t", n = 1 };
    xs as List<int> = b::items;
    b::n += 2;
    std::io::print("{xs} {b::tag} {b::n}");
    b::items = [3];
    std::io::print("{b::items}");

    line as Line = Line {
        start = Point { x = 1, y = 2 },
        end = Point { x = 3, y = 4 } };
    s as Point = line::start;
    std::io::print("{s::x} {line::end::x}");
    e as Point = line::end;
    std::io::print("{e::x} {s::y}");
}"#;
    assert_eq!(
        shown(text),
        "left changed\nleft changed\n[1, 2] t 3\n[3]\n1 3\n3 2\n"
    );
    native_is_clean(text);
}

#[test]
fn an_entity_frees_what_a_part_move_leaves() {
    let text = r#"entity Box {
    a as string;
    b as string;
}
main() {
    one as Box = Box { a = "a1", b = "b1" };
    x as string = one::a;
    std::io::print("{x} {one::b}");
    both as Box = Box { a = "a2", b = "b2" };
    y as string = both::a;
    z as string = both::b;
    std::io::print("{y} {z}");
}"#;
    assert_eq!(shown(text), "a1 b1\na2 b2\n");
    native_is_clean(text);
}

#[test]
fn nested_parts_and_reassembly_from_parts() {
    let text = r#"struct Inner {
    a as string;
    b as string;
}
struct Outer {
    inner as Inner;
    tag as string;
}
struct Pair<A, B> {
    a as A;
    b as B;
}
swapped<A, B>(p as Pair<A, B>) as Pair<B, A> {
    return Pair { a = p::b, b = p::a };
}
main() {
    o as Outer = Outer {
        inner = Inner { a = "ia", b = "ib" },
        tag = "t" };
    x as string = o::inner::a;
    std::io::print("{x} {o::inner::b} {o::tag}");

    p as Pair<int, string> = Pair { a = 1, b = "один" };
    q as Pair<string, int> = swapped(p);
    std::io::print("{q::a} {q::b}");
}"#;
    assert_eq!(shown(text), "ia ib t\nодин 1\n");
    native_is_clean(text);
}

#[test]
fn a_part_given_in_a_branch_leaves_the_rest_free() {
    let text = r#"struct Pair {
    a as string;
    b as string;
}
take(s as string) {
    std::io::print("took {s}");
}
pick(p as Pair, flag as bool) {
    if flag {
        take(p::a);
    }
    std::io::print("{p::b}");
}
main() {
    yes as Pair = Pair { a = "y1", b = "y2" };
    pick(yes, true);
    no as Pair = Pair { a = "n1", b = "n2" };
    pick(no, false);
}"#;
    assert_eq!(shown(text), "took y1\ny2\nn2\n");
    native_is_clean(text);
}

#[test]
fn a_given_field_is_refilled() {
    let text = r#"struct Pair {
    a as mut string;
    b as string;
}
take(s as string) {
    std::io::print("took {s}");
}
main() {
    p as mut Pair = Pair { a = "old", b = "stay" };
    take(p::a);
    p::a = "new";
    std::io::print("{p}");

    q as mut Pair = Pair { a = "one", b = "two" };
    flag as bool = true;
    if flag {
        take(q::a);
    }
    q::a = "re";
    std::io::print("{q}");
}"#;
    assert_eq!(
        shown(text),
        "took old\nPair { a = \"new\", b = \"stay\" }\n\
         took one\nPair { a = \"re\", b = \"two\" }\n"
    );
    native_is_clean(text);
}

#[test]
fn indexed_and_walked_list_fields_leave_neighbours_alone() {
    let text = r#"struct Bag {
    items as mut List<string>;
    tag as mut string;
}
main() {
    b as mut Bag = Bag { items = ["x", "y"], tag = "t" };
    first as string = b::items[0];
    std::io::print("{first} {b::tag}");
    b::items = ["z"];
    view as Ref<List<string>> = b::items.ref();
    head as string = view.first().then { |r| r.copy() }.or("none");
    std::io::print("{head} {b::tag}");
    b::items = ["p", "q"];
    for s in b::items {
        std::io::print("{s} {b::tag}");
    }
    b::items = ["r"];
    std::io::print("{b::items}");
    b::tag = "u";
    std::io::print("{b::tag}");
}"#;
    assert_eq!(
        shown(text),
        "x t\nz t\np t\nq t\n[\"r\"]\nu\n"
    );
    native_is_clean(text);
}

#[test]
fn a_nested_index_inside_a_field_keeps_the_neighbour() {
    let text = r#"struct Matrix {
    grid as mut List<List<string>>;
    tag as mut string;
}
main() {
    m as mut Matrix = Matrix {
        grid = [["a", "b"], ["c", "d"]], tag = "t" };
    cell as string = m::grid[0][1];
    std::io::print("{cell}");
    m::tag = "u";
    std::io::print("{m::tag}");
    m::grid = [["z"]];
    std::io::print("{m}");
}"#;
    assert_eq!(
        shown(text),
        "b\nu\nMatrix { grid = [[\"z\"]], tag = \"u\" }\n"
    );
    native_is_clean(text);
}

#[test]
fn a_neighbour_is_given_beside_a_live_mut_ref() {
    let text = r#"struct Pair {
    a as mut List<int>;
    b as string;
}
keep(s as string) {
    std::io::print("keep {s}");
}
main() {
    p as mut Pair = Pair { a = [1, 2], b = "bee" };
    ra as MutRef<List<int>> = p::a.mut_ref();
    keep(p::b);
    ra.push(42);
    std::io::print("{p::a}");
    q as mut Pair = Pair { a = [3], b = "see" };
    rq as MutRef<List<int>> = q::a.mut_ref();
    keep(q::b);
    rq.push(43);
}"#;
    assert_eq!(shown(text), "keep bee\n[1, 2, 42]\nkeep see\n");
    native_is_clean(text);
}

#[test]
fn an_optional_field_is_given_through_or_return_beside_its_neighbour() {
    let text = r#"struct Wrap {
    opt as mut ~string;
    other as string;
}
none() as ~string {
    return ~;
}
extract(w as Wrap) as ~string {
    v as string = w::opt.or_return();
    return "{v}:{w::other}";
}
main() {
    filled as Wrap = Wrap { opt = "ok", other = "o" };
    std::io::print("{extract(filled).or("none")}");
    missing as Wrap = Wrap { opt = none(), other = "e" };
    std::io::print("{extract(missing).or("none")}");
}"#;
    assert_eq!(shown(text), "ok:o\nnone\n");
    native_is_clean(text);
}

#[test]
fn an_optional_field_is_given_apart_from_its_neighbour() {
    let text = r#"struct Inner {
    s as string;
}
struct W {
    opt as mut ~string;
    other as string;
}
struct Deep {
    opt as mut ~Inner;
    other as string;
}
main() {
    w as mut W = W { opt = "x", other = "y" };
    a as ~string = w::opt.then { |s| "{s}!" };
    std::io::print("{a.or("no")} {w::other}");
    w::opt = "z";
    b as string = w::opt.or("none");
    std::io::print("{b} {w::other}");

    d as mut Deep = Deep {
        opt = Inner { s = "deep" }, other = "o" };
    c as ~string = d::opt.then { |inner| inner::s };
    std::io::print("{c.or("no")} {d::other}");
    d::opt = Inner { s = "again" };
    e as ~string = d::opt.then { |inner| inner::s };
    std::io::print("{e.or("no")} {d::other}");
}"#;
    assert_eq!(shown(text), "x! y\nz y\ndeep o\nagain o\n");
    native_is_clean(text);
}

#[test]
fn methods_and_addresses_touch_the_live_neighbour() {
    let text = r#"struct Pair {
    a as string;
    items as mut List<int>;
}
keep(s as string) {
    std::io::print("keep {s}");
}
main() {
    p as mut Pair = Pair { a = "x", items = [1, 2] };
    keep(p::a);
    std::io::print("{p::items.len()}");
    p::items.push(3);
    std::io::print("{p::items}");
    r as MutRef<List<int>> = p::items.mut_ref();
    r.push(4);
    std::io::print("{p::items}");
    q as *List<int> = &p::items;
    std::io::print("{(*q).len()}");
}"#;
    assert_eq!(
        shown(text),
        "keep x\n2\n[1, 2, 3]\n[1, 2, 3, 4]\n4\n"
    );
    native_is_clean(text);
}

#[test]
fn a_given_part_cannot_be_read_or_given_again() {
    refused(
        r#"struct Pair {
    a as string;
    b as string;
}
take(s as string) {
    std::io::print("{s}");
}
main() {
    p as Pair = Pair { a = "x", b = "y" };
    take(p::a);
    std::io::print("{p::a}");
}"#,
        "E5001",
    );
    refused(
        r#"struct Pair {
    a as string;
    b as string;
}
take(s as string) {
    std::io::print("{s}");
}
main() {
    p as Pair = Pair { a = "x", b = "y" };
    take(p::a);
    take(p::a);
}"#,
        "E5001",
    );
    refused(
        r#"struct Pair {
    a as string;
    b as string;
}
take(p as Pair) {
    std::io::print("{p::b}");
}
main() {
    p as Pair = Pair { a = "x", b = "y" };
    x as string = p::a;
    take(p);
}"#,
        "E5001",
    );
    refused(
        r#"struct Inner {
    a as string;
    b as string;
}
struct Outer {
    inner as Inner;
}
take(i as Inner) {
    std::io::print("{i::b}");
}
main() {
    o as Outer = Outer {
        inner = Inner { a = "ia", b = "ib" } };
    x as string = o::inner::a;
    take(o::inner);
}"#,
        "E5001",
    );
    refused(
        r#"struct Pair {
    a as string;
    b as string;
}
take(s as string) {
    std::io::print("{s}");
}
main() {
    p as Pair = Pair { a = "x", b = "y" };
    flag as bool = true;
    if flag {
        take(p::a);
    }
    std::io::print("{p::a}");
}"#,
        "E5001",
    );
    refused(
        r#"struct Pair {
    a as string;
    b as string;
}
take(s as string) {
    std::io::print("{s}");
}
main() {
    p as Pair = Pair { a = "x", b = "y" };
    n as mut int = 0;
    while n < 2 {
        take(p::a);
        n = n + 1;
    }
}"#,
        "E5001",
    );
}

#[test]
fn writing_into_a_given_field_or_its_part_is_refused() {
    refused(
        r#"struct Inner {
    x as mut string;
}
struct Outer {
    inner as mut Inner;
}
main() {
    o as mut Outer = Outer { inner = Inner { x = "a" } };
    taken as Inner = o::inner;
    o::inner::x = "b";
    std::io::print("{taken::x}");
}"#,
        "E5001",
    );
    refused(
        r#"struct Bag {
    items as mut List<string>;
}
main() {
    b as mut Bag = Bag { items = ["a"] };
    taken as List<string> = b::items;
    b::items[0] = "b";
    std::io::print("{taken}");
}"#,
        "E5001",
    );
    refused(
        r#"struct Pair {
    a as string;
    n as mut int;
}
take(p as Pair) {
    std::io::print("{p::a}");
}
main() {
    p as mut Pair = Pair { a = "x", n = 1 };
    take(p);
    p::n += 1;
}"#,
        "E5001",
    );
}

#[test]
fn a_part_of_the_receiver_or_of_a_reference_stays_with_its_owner() {
    refused(
        r#"entity Box {
    value as string;
    state.give() as string {
        return state::value;
    }
}
main() {
    b as Box = Box { value = "v" };
    std::io::print("{b.give()}");
}"#,
        "E5015",
    );
    refused(
        r#"struct Pair {
    a as string;
    b as string;
}
take(s as string) {
    std::io::print("{s}");
}
main() {
    p as Pair = Pair { a = "x", b = "y" };
    r as Ref<Pair> = p.ref();
    take(r::a);
}"#,
        "E5015",
    );
}

#[test]
fn a_moved_cell_of_a_field_hides_the_field_before_a_refill() {
    refused(
        r#"struct Matrix {
    grid as mut List<List<string>>;
    tag as mut string;
}
main() {
    m as mut Matrix = Matrix {
        grid = [["a", "b"], ["c", "d"]], tag = "t" };
    cell as string = m::grid[0][1];
    std::io::print("{cell} {m::grid[0][0]}");
}"#,
        "E5001",
    );
    refused(
        r#"struct Matrix {
    grid as mut List<List<string>>;
    tag as mut string;
}
main() {
    m as mut Matrix = Matrix {
        grid = [["a", "b"], ["c", "d"]], tag = "t" };
    cell as string = m::grid[0][1];
    std::io::print("{m}");
}"#,
        "E5001",
    );
}

#[test]
fn a_field_held_by_a_mut_ref_is_not_given_at_the_same_time() {
    refused(
        r#"struct Pair {
    a as mut List<int>;
    b as string;
}
hold(xs as List<int>) {
    std::io::print("{xs.len()}");
}
main() {
    p as mut Pair = Pair { a = [1, 2], b = "bee" };
    ra as MutRef<List<int>> = p::a.mut_ref();
    hold(p::a);
    ra.push(42);
}"#,
        "E5020",
    );
    refused(
        r#"struct Pair {
    a as mut List<int>;
    b as string;
}
hold(q as Pair) {
    std::io::print("{q::b}");
}
main() {
    p as mut Pair = Pair { a = [1, 2], b = "bee" };
    ra as MutRef<List<int>> = p::a.mut_ref();
    hold(p);
    ra.push(42);
}"#,
        "E5020",
    );
}

#[test]
fn a_field_given_through_or_return_is_not_read_again() {
    refused(
        r#"struct Wrap {
    opt as mut ~string;
    other as string;
}
extract(w as Wrap) as ~string {
    v as string = w::opt.or_return();
    std::io::print("{w::opt.or("x")}");
    return v;
}
main() {
    filled as Wrap = Wrap { opt = "ok", other = "o" };
    std::io::print("{extract(filled).or("none")}");
}"#,
        "E5001",
    );
    refused(
        r#"struct Wrap {
    opt as mut ~string;
    other as string;
}
show(x as Wrap) {
    std::io::print("{x::other}");
}
extract(w as Wrap) as ~string {
    v as string = w::opt.or_return();
    show(w);
    return v;
}
main() {
    filled as Wrap = Wrap { opt = "ok", other = "o" };
    std::io::print("{extract(filled).or("none")}");
}"#,
        "E5001",
    );
}

#[test]
fn a_rollback_that_reads_a_moved_field_on_absence_is_refused() {
    refused(
        r#"struct Pair {
    a as string;
    b as string;
}
take(s as string) {
    std::io::print("{s}");
}
work(p as Pair, answer as ~string) as ~string {
    ~{
        std::io::print("{p::a}");
    }
    take(p::a);
    return answer;
}
main() {
    p as Pair = Pair { a = "x", b = "y" };
    std::io::print("{work(p, "done").or("no")}");
}"#,
        "E5022",
    );
}
