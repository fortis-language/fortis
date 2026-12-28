#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

use std::path::PathBuf;
use std::process::Output;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

#[path = "support/native.rs"]
mod native;

struct Case(PathBuf);

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "fortis-map-index-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&root).unwrap();
        let path = root.join("main.ft");
        std::fs::write(&path, source).unwrap();
        Self(path)
    }

    fn run(&self, command: &str, level: &str) -> Output {
        native::cli(command, &self.0, b"", level)
    }

    fn stdout(&self, command: &str, level: &str) -> String {
        let out = self.run(command, level);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{command} {level}: {err}");
        assert!(out.stderr.is_empty(), "{command} {level}: {err}");
        String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n")
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        if let Some(root) = self.0.parent() {
            let _ = std::fs::remove_dir_all(root);
        }
    }
}

fn agrees(source: &str) -> String {
    let case = Case::new(source);
    let vm = case.stdout("run", "");
    for level in ["0", "3"] {
        let native = case.stdout("native", level);
        assert_eq!(native, vm, "-O{level} differs from VM");
    }
    vm
}

#[test]
fn maps_at_sizes_agree_and_leak_none() {
    for count in [0usize, 16, 17, 1000] {
        let source = format!(
            r#"
main() {{
    m as mut Map<int, int> = Map();
    for i in 0..{count} {{
        m.put(i, i * 2);
    }}
    total as mut int = 0;
    for i in 0..{count} {{
        total = total + m.get(i).or(-1);
    }}
    gone as ~int = m.remove({count} - 1);
    print("{{m.len()}} {{total}} {{m.get({count} - 1).or(-1)}} {{gone.or(-1)}}");
    m.put({count} - 1, 7);
    print("{{m.len()}} {{m.get({count} - 1).or(-1)}}");
}}
"#
        );
        let got = agrees(&source);
        if count == 0 {
            assert_eq!(got, "0 0 -1 -1\n1 7\n");
        }
    }
}

#[test]
fn a_hundred_thousand_keys_leak_none_in_native_code() {
    let source = r#"
main() {
    m as mut Map<int, int> = Map();
    for i in 0..100000 {
        m.put(i, i * 2);
    }
    total as mut int = 0;
    for i in 0..100000 {
        if i % 997 == 0 {
            total = total + m.get(i).or(-1);
        }
    }
    for i in 0..100 {
        m.remove(i)~;
    }
    total = total + m.len();
    print("{m.len()} {total} {m.get(99999).or(-1)} {m.get(99).or(-1)} {m.get(100).or(-1)}");
}
"#;
    let case = Case::new(source);
    for level in ["0", "3"] {
        let got = case.stdout("native", level);
        assert_eq!(got, "99900 10169600 199998 -1 200\n", "-O{level}");
    }
}

#[test]
fn random_operations_agree_with_the_vm() {
    let source = r#"
try_put(m as MutRef<Map<int, int>>, k as int, v as int, fail as bool) as ~int {
    m.put~(k, v);
    if fail {
        found as List<int> = [];
        return found.first();
    }
    return v;
}
stress(seed as int) as int {
    m as mut Map<int, int> = Map();
    view as MutRef<Map<int, int>> = m.mut_ref();
    rng as mut int = seed;
    total as mut int = 0;
    for step in 0..20000 {
        rng = (rng * 1103515245 + 12345) % 2147483648;
        k as int = rng % 300;
        op as int = (rng / 7) % 4;
        if op == 0 {
            view.put(k, step);
        }
        if op == 1 {
            gone as ~int = view.remove(k);
            total = total + gone.or(0) + step % 5;
        }
        if op == 2 {
            total = total - view.get(k).or(-1);
        }
        if op == 3 {
            try_put(view, k, step, step % 2 == 0).or(-99)~;
        }
    }
    return total + view.len() * 1000;
}
main() {
    print("{stress(1234567)} {stress(97)}");
}
"#;
    let got = agrees(source);
    assert!(!got.is_empty());
}

#[test]
fn decimal_keys_use_canonical_hash_and_equality() {
    let source = r#"
main() {
    m as mut Map<decimal, int> = Map();
    m.put(0.000d, 1);
    m.put(1.0d, 2);
    m.put(1.00d, 3);
    m.put(2.0d, 2);
    m.put(3.0d, 3);
    m.put(4.0d, 4);
    m.put(5.0d, 5);
    m.put(6.0d, 6);
    m.put(7.0d, 7);
    m.put(8.0d, 8);
    m.put(9.0d, 9);
    m.put(10.0d, 10);
    m.put(11.0d, 11);
    m.put(12.0d, 12);
    m.put(13.0d, 13);
    m.put(14.0d, 14);
    m.put(15.0d, 15);
    m.put(16.0d, 16);
    m.put(17.0d, 17);
    m.put(18.0d, 18);
    print("{m.len()} {m.get(0.0d).or(-1)} {m.get(1.000d).or(-1)}");
    r as ~int = m.remove(1.0d);
    print("{r.or(-1)} {m.get(1.00d).or(-1)} {m.len()}");
    m.put(1.000d, 9);
    print("{m.get(1.0d).or(-1)} {m.len()}");
}
"#;
    let got = agrees(source);
    assert_eq!(got, "19 1 3\n3 -1 18\n9 19\n");
}

#[test]
fn a_map_key_is_order_independent() {
    let source = r#"
main() {
    outer as mut Map<Map<int, int>, int> = Map();
    a as mut Map<int, int> = Map();
    a.put(1, 10);
    a.put(2, 20);
    a.put(3, 30);
    for i in 4..20 {
        a.put(i, i * 10);
    }
    b as mut Map<int, int> = Map();
    for i in 4..20 {
        b.put(i, i * 10);
    }
    b.put(3, 30);
    b.put(2, 20);
    b.put(1, 10);
    outer.put(a.copy(), 7);
    print("{outer.get(b).or(-1)} {a == b}");
}
"#;
    let got = agrees(source);
    assert_eq!(got, "7 true\n");
}

#[test]
fn keys_with_the_same_hash32_probe_correctly() {
    // 9576 and 129877 share the same high 32 bits of their DefaultHasher hash.
    let source = r#"
main() {
    m as mut Map<int, int> = Map();
    for i in 0..17 {
        m.put(i, i);
    }
    m.put(9576, 9576);
    m.put(129877, 129877);
    print("{m.len()} {m.get(9576).or(-1)} {m.get(129877).or(-1)}");
    r as ~int = m.remove(9576);
    print("{r.or(-1)} {m.get(9576).or(-1)} {m.get(129877).or(-1)} {m.len()}");
    m.put(9576, 5);
    print("{m.get(9576).or(-1)} {m.get(129877).or(-1)} {m.get(7).or(-1)}");
}
"#;
    let got = agrees(source);
    assert_eq!(
        got,
        "19 9576 129877\n9576 -1 129877 18\n5 129877 7\n"
    );
}

#[test]
fn map_equality_traps_on_decimal_value_before_checking_next_key() {
    let source = r#"
main() {
    a as mut Map<int, decimal> = Map();
    a.put(1, 170141183460469231731687303715884105727d);
    a.put(2, 1d);
    b as mut Map<int, decimal> = Map();
    b.put(1, 1.5d);
    b.put(3, 1d);
    print("{a == b}");
}
"#;
    let case = Case::new(source);
    for (command, level) in [("run", ""), ("native", "0"), ("native", "3")] {
        let out = case.run(command, level);
        let text = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(101), "{command} {level}: {text}");
        assert!(
            text.contains("R1001") && text.contains("ArithmeticOverflow"),
            "{command} {level}: {text}"
        );
    }
}

#[test]
fn map_with_seed_threads_through_list_key_hash() {
    // At state 0 the scalars below hash identically, so without threading the
    // seed through every key byte all 2^16 lists over {a, b} collide in one
    // bucket and insertion takes O(n^2).
    let source = r#"
main() {
    a as int = 3478110491218051331;
    b as int = 8599592682686391503;
    m as mut Map<List<int>, int> = Map::with_seed(123456789);
    for k in 0..65536 {
        key as mut List<int> = [];
        mask as mut int = k;
        for _j in 0..16 {
            if mask % 2 == 0 {
                key.push(a);
            } else {
                key.push(b);
            }
            mask = mask / 2;
        }
        m.put(key, k);
    }
    probe as mut List<int> = [];
    for j in 0..16 {
        if j % 2 == 0 {
            probe.push(a);
        } else {
            probe.push(b);
        }
    }
    print("{m.len()} {m.get(probe).or(-1)}");
}
"#;
    let case = Case::new(source);
    let started = Instant::now();
    let got = case.stdout("native", "3");
    let elapsed = started.elapsed();
    assert_eq!(got, "65536 43690\n");
    assert!(elapsed.as_secs_f64() < 5.0, "benchmark took {elapsed:?}");
}

#[test]
fn plain_decimal_equality_still_traps() {
    let source = r#"
main() {
    a as decimal = 170141183460469231731687303715884105727;
    b as decimal = 1.5d;
    print("{a == b}");
}
"#;
    let case = Case::new(source);
    let vm = case.run("run", "");
    let text = String::from_utf8_lossy(&vm.stderr);
    assert_eq!(vm.status.code(), Some(101), "{text}");
    assert!(text.contains("R1001") && text.contains("ArithmeticOverflow"), "{text}");
    for level in ["0", "3"] {
        let native = case.run("native", level);
        let text = String::from_utf8_lossy(&native.stderr);
        assert_eq!(native.status.code(), Some(101), "-O{level}: {text}");
        assert!(
            text.contains("R1001") && text.contains("ArithmeticOverflow"),
            "-O{level}: {text}"
        );
    }
}

#[test]
fn map_with_seed_effects_and_explicit_types() {
    let ok = r#"
seedfn() as int (alloc) {
    s as u64 = 77;
    m as Map<int, int> = Map::with_seed(s);
    return m.len();
}
main() {
    print("{seedfn()}");
}
"#;
    let case = Case::new(ok);
    let out = case.run("check", "");
    assert!(out.status.success(), "{out:?}");
    let pure = r#"
f() as int (pure) {
    m as Map<int, int> = Map::with_seed(1);
    return 0;
}
main() {}
"#;
    let case = Case::new(pure);
    let out = case.run("check", "");
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(text.contains("E6002"), "{text}");
    assert!(!text.contains("E8010"), "{text}");
    let bad = r#"
main() {
    m as Map<int, int> = Map::with_seed("seed");
}
"#;
    let case = Case::new(bad);
    let out = case.run("check", "");
    let text = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(text.contains("E4001"), "{text}");
    assert!(!text.contains("E8010"), "{text}");
}

#[test]
fn map_index_is_fast_at_eight_thousand_keys() {
    let source = r#"
main() {
    cfg as mut Map<string, int> = Map();
    for i in 1..8000 {
        cfg.put("key{i}", i);
    }
    total as mut int = 0;
    for _k in 0..60000 {
        total = total + cfg.get("key300").or(0);
    }
    print("{total}");
}
"#;
    let case = Case::new(source);
    let started = Instant::now();
    let got = case.stdout("native", "3");
    let elapsed = started.elapsed();
    assert_eq!(got, "18000000\n");
    // Linear scanning old maps did ~240M key comparisons in this program; the
    // indexed map finishes well under a second after linking on the CI host.
    assert!(elapsed.as_secs_f64() < 10.0, "benchmark took {elapsed:?}");
}
