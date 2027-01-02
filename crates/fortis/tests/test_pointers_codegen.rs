#[path = "support/native.rs"]
mod native;

use std::sync::atomic::{AtomicUsize, Ordering};

use fortis_diagnostics::Sink;

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn module(src: &str) -> String {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "lang-pointers-codegen-{}-{id}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("probe.ft");
    std::fs::write(&path, src).unwrap();
    let shown = path.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("программа читается");
    let prepared = fortis::prepare(&program, &mut sink).unwrap_or_else(|| {
        panic!("prepare failed: {:#?}", sink.diagnostics());
    });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let text = native::module_with_bodies(
        "pointers",
        &program,
        &prepared.checked,
        &files,
    )
    .expect("LLVM IR складывается и проходит проверку модуля");
    std::fs::remove_dir_all(&dir).unwrap();
    text
}

#[test]
fn s5_a1_a2_a3_a6_scalar_pointers_and_reborrow_ir() {
    let a1 = module(
        "show(p as *int) as int { return *p; }
         main() {
             n as int = 42;
             std::io::print(\"{show(&n)}\");
         }",
    );
    assert!(a1.contains("define internal i64 @ft.f1(ptr"), "{a1}");
    assert!(a1.contains("alloca [8 x i8]"), "{a1}");
    assert!(a1.contains("load i64, ptr"), "{a1}");

    let a2 = module(
        "zero(p as *mut int) { *p = 0; }
         main() {
             n as mut int = 7;
             zero(&mut n);
             std::io::print(\"{n}\");
         }",
    );
    let zero = native::routine_symbol(&a2, "zero");
    assert!(a2.contains(&format!("define internal void {zero}(ptr")), "{a2}");
    assert!(a2.contains("store i64"), "{a2}");

    let a3 = module(
        "add_one(q as *mut int) { *q += 1; }
         increment(p as *mut int) {
             add_one(&mut *p);
             *p += 1;
         }
         main() {
             count as mut int = 0;
             increment(&mut count);
             std::io::print(\"{count}\");
         }",
    );
    assert!(a3.contains("call void @ft.f0(ptr"), "{a3}");
    assert!(a3.contains("call void @ft.f1(ptr"), "{a3}");

    let a6 = module(
        "main() {
             n as mut int = 1;
             p as *mut int = &mut n;
             *p += 1;
             std::io::print(\"{n}\");
         }",
    );
    assert!(a6.contains("alloca [8 x i8]"), "{a6}");
    assert!(a6.contains("store i64"), "{a6}");
}

#[test]
fn s5_a8_a10_struct_field_and_list_index_pointers_ir() {
    let a8 = module(
        "struct Point { x as mut int; y as mut int; }
         bump(p as *mut Point) { (*p)::x += 1; }
         bump_field(q as *mut int) { *q += 1; }
         main() {
             pt as mut Point = Point { x = 1, y = 2 };
             bump(&mut pt);
             bump_field(&mut pt::y);
             std::io::print(\"{pt::x + pt::y}\");
         }",
    );
    assert!(a8.contains("define internal void @ft.f0(ptr"), "{a8}");
    assert!(a8.contains("getelementptr"), "{a8}");

    let a10 = module(
        "len_of(p as *List<int>) as int { return (*p).len(); }
         set_first(p as *mut List<int>, v as int) { (*p)[0] = v; }
         push_one(p as *mut List<int>) { (*p).push(9); }
         main() {
             xs as mut List<int> = [1, 2];
             set_first(&mut xs, 10);
             push_one(&mut xs);
             r as std::Ref<List<int>> = xs.ref();
             std::io::print(\"{len_of(&xs)}\");
             std::io::print(\"{r.len()}\");
         }",
    );
    assert!(a10.contains("define internal i64 @ft.f0(ptr"), "{a10}");
    assert!(a10.contains("define internal void @ft.f3(ptr"), "{a10}");
    assert!(a10.contains("define internal void @ft.f2(ptr"), "{a10}");
}

/// Stdout returned by `the linked executable`.
fn compiled(src: &str) -> String {
    exec(src, "native")
}

/// Output from running a single subcommand (`run` or `compiled`).
fn exec(src: &str, command: &str) -> String {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "lang-pointers-codegen-{}-{id}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("probe.ft");
    std::fs::write(&path, src).unwrap();
    let out = native::cli(command, &path, b"", "");
    std::fs::remove_dir_all(&dir).unwrap();
    assert!(
        out.status.success(),
        "{command} отказал: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn a_compound_place_counts_its_index_once() {
    let src = "pick(i as int) as int { std::io::print(\"pick\"); return i; }
               bump(p as *mut List<int>) { (*p)[pick(0)] += 10; }
               main() {
                   xs as mut List<int> = [1, 2];
                   xs[pick(1)] += 5;
                   std::io::print(\"{xs}\");
                   bump(&mut xs);
                   std::io::print(\"{xs}\");
                   m as mut Map<int, int> = Map();
                   m[pick(0)] = 1;
                   m[pick(0)] += 2;
                   std::io::print(\"{m.get(pick(0)).or(0)}\");
               }";
    let want =
        "pick\n[1, 7]\npick\n[11, 7]\npick\npick\npick\n3\n";
    assert_eq!(exec(src, "run"), want);
    assert_eq!(exec(src, "native"), want);
}

#[test]
fn uaf_a_pointer_to_a_freed_list_reads_its_length() {
    let said = compiled(
        "len_of(p as *List<int>) as int { return (*p).len(); }
         main() {
             xs as List<int> = [1, 2];
             std::io::print(\"{len_of(&xs)}\");
         }",
    );
    assert_eq!(said, "2\n");
}

#[test]
fn uaf_a_pointer_to_a_local_list_reads_its_length() {
    let said = compiled(
        "main() {
             xs as List<int> = [1, 2, 3];
             p as *List<int> = &xs;
             std::io::print(\"{(*p).len()}\");
         }",
    );
    assert_eq!(said, "3\n");
}

#[test]
fn uaf_ref_and_pointer_to_one_list_agree() {
    let said = compiled(
        "len_of(p as *List<int>) as int { return (*p).len(); }
         main() {
             xs as List<int> = [1, 2];
             r as std::Ref<List<int>> = xs.ref();
             std::io::print(\"{r.len()}\");
             std::io::print(\"{len_of(&xs)}\");
         }",
    );
    assert_eq!(said, "2\n2\n");
}
