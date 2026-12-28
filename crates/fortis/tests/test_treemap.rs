#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

use std::path::PathBuf;
use std::process::Output;
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "support/native.rs"]
mod native;

struct Case(PathBuf);

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "fortis-treemap-{}-{}",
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

fn order_source(order: &str) -> String {
    let key = match order {
        "forward" => "i",
        "reverse" => "n - 1 - i",
        "random" => "(i * 7919 + 12345) % 65537",
        _ => unreachable!(),
    };
    format!(
        r#"
run_size(n as int) {{
    m as mut TreeMap<int, int> = TreeMap();
    for i in 0..n {{
        k as int = {key};
        m.put(k, i * 3 + 1);
    }}
    sum1 as mut int = 0;
    sorted_ok as mut bool = true;
    first as mut bool = true;
    prev as mut int = -1;
    view as Ref<TreeMap<int, int>> = m.ref();
    for k, _v in view {{
        if first {{
            first = false;
        }} else {{
            if k <= prev {{
                sorted_ok = false;
            }}
        }}
        prev = k;
        sum1 = sum1 + k;
    }}
    sumv as mut int = 0;
    for i in 0..n {{
        k as int = {key};
        gone as ~int = m.remove(k);
        sumv = sumv + gone.or(-1000000000);
    }}
    print("{{n}} {{sum1}} {{sumv}} {{sorted_ok}} {{prev}} {{m.len()}}");
}}
main() {{
    run_size(0);
    run_size(1);
    run_size(15);
    run_size(16);
    run_size(17);
    run_size(127);
    run_size(1000);
    run_size(10000);
}}
"#
    )
}

fn expected_lines(order: &str) -> String {
    let mut out = String::new();
    for n in [0i128, 1, 15, 16, 17, 127, 1000, 10000] {
        let keys: Vec<i128> = (0..n)
            .map(|i| match order {
                "forward" => i,
                "reverse" => n - 1 - i,
                "random" => (i * 7919 + 12345) % 65537,
                _ => unreachable!(),
            })
            .collect();
        let sumk: i128 = keys.iter().sum();
        let sumv: i128 = (0..n).map(|i| i * 3 + 1).sum();
        let last = keys.iter().copied().max().unwrap_or(-1);
        out.push_str(&format!("{n} {sumk} {sumv} true {last} 0\n"));
    }
    out
}

#[test]
fn treemap_agrees_at_every_size_and_order() {
    for order in ["forward", "reverse", "random"] {
        let got = agrees(&order_source(order));
        assert_eq!(got, expected_lines(order), "{order}");
    }
}

#[test]
fn a_hundred_thousand_keys_leak_none_in_native_code() {
    let source = r#"
main() {
    m as mut TreeMap<int, int> = TreeMap();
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
        gone as ~int = m.remove(i);
        total = total + gone.or(-1);
    }
    total = total + m.len();
    print("{m.len()} {total} {m.get(99999).or(-1)} {m.get(99).or(-1)} {m.get(100).or(-1)}");
}
"#;
    let case = Case::new(source);
    let mut total = 0i128;
    for i in 0..100000i128 {
        if i % 997 == 0 {
            total += i * 2;
        }
    }
    for i in 0..100i128 {
        total += i * 2;
    }
    total += 99900;
    let want = format!("99900 {total} 199998 -1 200\n");
    for level in ["0", "3"] {
        let got = case.stdout("native", level);
        assert_eq!(got, want, "-O{level}");
    }
}

#[test]
fn random_operations_agree_with_the_vm() {
    let source = r#"
try_put(m as MutRef<TreeMap<int, int>>, k as int, v as int, fail as bool) as ~int {
    m.put~(k, v);
    if fail {
        found as List<int> = [];
        return found.first();
    }
    return v;
}
stress(seed as int) as int {
    m as mut TreeMap<int, int> = TreeMap();
    view as MutRef<TreeMap<int, int>> = m.mut_ref();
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
fn decimal_keys_compare_without_overflow() {
    let source = r#"
main() {
    a as mut TreeMap<decimal, int> = TreeMap();
    a.put(170141183460469231731687303715884105727d, 1);
    a.put(0.0000000000000000000000000001d, 2);
    a.put(1.0d, 3);
    b as mut TreeMap<decimal, int> = TreeMap();
    b.put(1.00d, 3);
    b.put(0.0000000000000000000000000001d, 2);
    b.put(170141183460469231731687303715884105727d, 1);
    print("{a == b} {a.len()} {a.get(0.0000000000000000000000000001d).or(-1)}");
    c as mut TreeMap<decimal, int> = a.copy();
    c.put(1.0d, 9);
    print("{a == c} {c.get(1.00d).or(-1)}");
}
"#;
    let got = agrees(source);
    assert_eq!(got, "true 3 2\nfalse 9\n");
}

#[test]
fn treemap_equality_traps_on_decimal_value_before_checking_next_key() {
    let source = r#"
main() {
    a as mut TreeMap<int, decimal> = TreeMap();
    a.put(1, 170141183460469231731687303715884105727d);
    a.put(2, 1d);
    b as mut TreeMap<int, decimal> = TreeMap();
    b.put(1, 1.5d);
    b.put(3, 1d);
    print("{a == b}");
}
"#;
    let case = Case::new(source);
    let vm = case.run("run", "");
    let vm_text = String::from_utf8_lossy(&vm.stderr);
    assert_eq!(vm.status.code(), Some(101), "{vm_text}");
    assert!(
        vm_text.contains("R1001") && vm_text.contains("ArithmeticOverflow"),
        "{vm_text}"
    );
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
