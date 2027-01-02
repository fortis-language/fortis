#[path = "support/native.rs"]
mod native;

/// Module IR text for a program parsed from a string.
static COUNTER: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

fn module(src: &str) -> String {
    let id = COUNTER.fetch_add(
        1,
        std::sync::atomic::Ordering::Relaxed,
    );
    let dir = std::env::temp_dir().join(format!(
        "lang-bodies-{}-{id}",
        std::process::id(),
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("probe.ft");
    std::fs::write(&path, src).unwrap();
    let out = native::cli("llvm", &path, b"", "");
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn arithmetic_becomes_instructions_over_values() {
    let text = module(
        "twice(n as int) as int { return n + n; }
         main() { twice(2)~; }",
    );
    assert!(text.contains("define internal i64 @ft.f1(i64"), "{text}");
    assert!(text.contains("call { i64, i1 } @llvm.sadd.with.overflow.i64"), "{text}");
    assert!(text.contains("ret i64"), "{text}");
}

#[test]
fn a_signed_comparison_picks_the_signed_instruction() {
    let text = module(
        "below(n as int) as bool { return n < 3; }
         main() { below(1)~; }",
    );
    assert!(text.contains("icmp slt i64"), "{text}");
}

#[test]
fn a_loop_becomes_blocks_with_an_edge_back() {
    let text = module(
        "count(n as int) as int {
             i as mut int = 0;
             while i < n { i = i + 1; }
             return i;
         }
         main() { count(2)~; }",
    );
    assert!(text.contains("br i1 "), "{text}");
    assert!(text.contains("br label %b1"), "{text}");
}

#[test]
fn a_call_finds_the_declaration_in_the_module() {
    let text = module(
        "square(x as int) as int { return x * x; }
         quad(x as int) as int { return square(x) * square(x); }
         main() { quad(2)~; }",
    );
    assert!(text.contains("call i64 @ft.f2"), "{text}");
}

#[test]
fn canonical_ir_keeps_symbols_local() {
    let text = module(
        "square(x as int) as int { return x * x; }
         main() { std::io::print(\"{square(7)}\"); }",
    );
    assert!(text.contains("target triple = "));
    assert!(text.contains("target datalayout = "));
    assert!(text.contains("define internal void @fortis_main()"));
    assert!(text.contains("define internal i64 @ft.f1(i64"));
    assert!(text.contains("define i32 @main()"));
    assert!(text.contains("call void @fortis_main()"));
}

#[test]
fn unreachable_bodies_are_omitted() {
    let text = module(
        "unused() as int { return 0; }
         main() { std::io::print(\"{7}\"); }",
    );
    assert!(!text.contains("@ft.f1("), "{text}");
}

#[test]
fn string_in_heap_is_generated() {
    let text = module(
        "greet(name as string) as string {
             return \"привет, {name}\";
         }
         main() {
             greet(\"мир\");
         }",
    );
    assert!(text.contains("define internal ptr @ft.f0(ptr"), "{text}");
    assert!(text.contains("define internal void @fortis_main()"), "{text}");
    let greet_body = text
        .split("define internal ptr @ft.f0")
        .nth(1)
        .and_then(|s| s.split("define void @main").next())
        .expect("function greet есть");
    assert!(greet_body.contains("call ptr @ft."), "{greet_body}");
}

#[test]
fn printed_substitution_runs_before_freeing() {
    let text = module(
        "show(s as string) { std::io::print(\"ответ: {s}\"); }
         main() { show(\"x\"); }",
    );
    let show_fn = text
        .split("define internal void @ft.f1(ptr")
        .nth(1)
        .expect("function show есть");
    let show_body = show_fn.split("\n}").next().expect("тело есть");
    let last_write = show_body
        .rfind("call void @ft.f")
        .expect("есть запись текста");
    let last_free = show_body
        .rfind("@fortis_free")
        .expect("есть освобождение");
    assert!(
        last_write < last_free,
        "запись до освобождения:\n{show_body}"
    );
}

#[test]
fn a_discarded_answer_is_freed_where_it_is_made() {
    let text = module(
        "build() as List<int> { return [1, 2]; }
         drop_it() { build()~; }
         main() { drop_it(); }",
    );
    let body = text
        .split("define internal void @ft.f1()")
        .nth(1)
        .and_then(|s| s.split("\n}\n").next())
        .expect("тело drop_it есть");
    let made = body.find("call ptr @ft.f0()").expect("вызов есть");
    let freed = body.find("@ft.drop.").expect("освобождение есть");
    assert!(made < freed, "{body}");
}

#[test]
fn a_wide_integer_prints_through_its_digits() {
    let text = module(
        "twice(n as i128) as i128 { return n + n; }
         main() { x as i128 = twice(5); std::io::print(\"{x}\"); }",
    );
    assert!(text.contains("@ft.put_wide"), "{text}");
}

#[test]
fn a_wide_division_stays_in_the_module() {
    let text = module(
        "div(n as i128, d as i128) as i128 { return n / d; }
         main() { div(8, 4)~; }",
    );
    #[cfg(all(windows, target_env = "msvc"))]
    assert!(text.contains("@ft.sdivrem"), "{text}");
    #[cfg(not(all(windows, target_env = "msvc")))]
    assert!(text.contains("sdiv i128"), "{text}");
    assert!(!text.contains("__divti3"), "{text}");
}

#[test]
fn a_generic_function_gets_no_declaration() {
    let text = module(
        "id<T>(v as T) as T { return v; }
         twice(n as int) as int { return n + n; }
         main() { twice(2)~; }",
    );
    assert!(!text.contains("@ft.f0("), "{text}");
    assert!(text.contains("define internal i64 @ft.f1"), "{text}");
}

#[test]
fn a_call_without_an_answer_is_an_instruction() {
    let text = module(
        "note(n as int) { n~; }
         main() { note(1); }",
    );
    assert!(text.contains("call void @ft.f1(i64 1)"), "{text}");
}

#[test]
fn a_return_in_both_branches_leaves_a_right_module() {
    let text = module(
        "choose(flag as bool) as int {
             if flag { return 1; } else { return 2; }
         }
         main() { choose(true)~; }",
    );
    fortis_llvm::verify_ir(&text).unwrap();
    assert!(text.contains("ret i64"), "{text}");
}

#[test]
fn an_optional_is_a_flag_and_a_value() {
    let text = module(
        "first(x as ~int) as ~int { return x; }
         main() { first(5)~; }",
    );
    assert!(text.contains("define internal void @ft.f0(ptr"), "{text}");
    assert!(text.contains("store i1 1"), "{text}");
    assert!(text.contains("store i64 5"), "{text}");
}

#[test]
fn the_module_with_bodies_is_valid_ir_by_llvm_s_own_judgement() {
    let text = module(
        "sum_to(n as int) as int {
             total as mut int = 0;
             i as mut int = 0;
             while i < n { total = total + i; i = i + 1; }
             return total;
         }
         main() { sum_to(3)~; }",
    );
    fortis_llvm::verify_ir(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
}

/// A function declared `no_alloc` never asks for memory: a part taken out of
/// an unwrapped value is moved, not copied.
#[test]
fn a_taken_part_requests_no_memory() {
    let source = include_str!("../../../probes/contracts/part_taken_no_alloc.ft");
    let text = module(source);
    let declared = source
        .lines()
        .filter(|l| l.contains("no_alloc") && l.ends_with('{'))
        .map(|l| &l[..l.find('(').unwrap()])
        .collect::<Vec<_>>();
    assert!(declared.len() > 10);
    for name in declared {
        let about = text
            .lines()
            .find(|l| l.contains(&format!("DISubprogram(name: \"{name}\"")))
            .unwrap();
        let id = about.split(' ').next().unwrap();
        let (_, body) = text.split_once(&format!(" !dbg {id} {{\n")).unwrap();
        let body = body.split("\n}").next().unwrap();
        for call in ["@fortis_alloc(", "@ft.text_copy(", "@ft.copy.", "@ft.list_new("] {
            assert!(!body.contains(call), "{name} calls {call}\n{body}");
        }
    }
}
