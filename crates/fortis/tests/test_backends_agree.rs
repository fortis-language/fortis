use std::path::PathBuf;

use fortis_diagnostics::Sink;

#[path = "support/native.rs"]
mod native;

/// One cross-backend comparison case: program, call, and IR signature.
struct Case {
    /// Declarations shared by both execution paths.
    program: &'static str,
    /// Function name in the LLVM module.
    name: &'static str,
    /// Return type in LLVM IR.
    /// Arguments formatted identically for both paths.
    args: &'static [&'static str],
}

/// Outcome from one backend: printed output or named trap.
#[derive(Debug, PartialEq, Eq)]
enum Answer {
    /// Full stdout produced by the program.
    Printed(String),
    /// Trap compared by code, name, source line, and static message text.
    Fault(Report),
    /// Unexpected outcome that should not occur for these cases.
    Other(String),
}

/// Trap formatted as shown to the user.
#[derive(Debug, PartialEq, Eq)]
struct Report {
    code: String,
    name: String,
    line: u32,
    subject: String,
}

const CASES: &[Case] = &[
    Case {
        program: "add3(a as int, b as int, c as int) as int {
                      return a + b + c;
                  }",
        name: "add3",
        args: &["20", "20", "2"],
    },
    Case {
        program: "bump(n as i8) as i8 { return n + 1; }",
        name: "bump",
        args: &["127"],
    },
    Case {
        program: "grow(n as int) as int { return n * 2; }",
        name: "grow",
        args: &["4611686018427387904"],
    },
    Case {
        program: "share(a as int, b as int) as int { return a / b; }",
        name: "share",
        args: &["10", "0"],
    },
    Case {
        program: "share(a as int, b as int) as int { return a / b; }",
        name: "share",
        args: &["-9223372036854775808", "-1"],
    },
    Case {
        program: "flip(n as int) as int { return -n; }",
        name: "flip",
        args: &["5"],
    },
    Case {
        program: "flip(n as int) as int { return -n; }",
        name: "flip",
        args: &["-9223372036854775808"],
    },
    Case {
        program: "below(n as int) as int { return n + -7; }",
        name: "below",
        args: &["0"],
    },
    Case {
        program: "floor(n as i8) as i8 { return n + -128; }",
        name: "floor",
        args: &["0"],
    },
    Case {
        program: "rest(a as int, b as int) as int { return a % b; }",
        name: "rest",
        args: &["10", "0"],
    },
    Case {
        program: "rest(a as int, b as int) as int { return a % b; }",
        name: "rest",
        args: &["-9223372036854775808", "-1"],
    },
    Case {
        program: "rest(a as i8, b as i8) as i8 { return a % b; }",
        name: "rest",
        args: &["-128", "-1"],
    },
    Case {
        program: "half(n as int) as ~int {
                      even as int = n.when { |v| v % 2 == 0
                      }.or_return();
                      return even / 2;
                  }
                  halved(n as int) as bool {
                      none_from as List<int> = []; none as ~int =
                      none_from.first();
                      h as ~int = half(n);
                      return h == none;
                  }",
        name: "halved",
        args: &["8"],
    },
    Case {
        program: "half(n as int) as ~int {
                      even as int = n.when { |v| v % 2 == 0
                      }.or_return();
                      return even / 2;
                  }
                  halved(n as int) as bool {
                      none_from as List<int> = []; none as ~int =
                      none_from.first();
                      h as ~int = half(n);
                      return h == none;
                  }",
        name: "halved",
        args: &["7"],
    },
    Case {
        program: "steps(n as int) as int {
                      none_from as List<int> = []; none as ~int =
                      none_from.first();
                      count as mut int = 0;
                      at as mut ~int = n;
                      while at != none {
                          count = count + 1;
                          if count < 2 { at~; }
                      }
                      return count;
                  }",
        name: "steps",
        args: &["48"],
    },
    Case {
        program: "first(a as ~int) as bool {
                      none_from as List<int> = []; none as ~int =
                      none_from.first();
                      return a == none;
                  }
                  given(n as int) as bool {
                      if n > 0 { return first(n); }
                      nothing as List<int> = [];
                      return first(nothing.first());
                  }",
        name: "given",
        args: &["0"],
    },
    Case {
        program: "wrap(n as int) as bool {
                      none_from as List<int> = []; none as ~int =
                      none_from.first();
                      x_from as List<int> = []; x as mut ~int =
                      x_from.first();
                      if n > 0 { x = n; }
                      return x != none;
                  }",
        name: "wrap",
        args: &["41"],
    },
    Case {
        program: "wrap(n as int) as bool {
                      none_from as List<int> = []; none as ~int =
                      none_from.first();
                      x_from as List<int> = []; x as mut ~int =
                      x_from.first();
                      if n > 0 { x = n; }
                      return x != none;
                  }",
        name: "wrap",
        args: &["0"],
    },
    Case {
        program: "safe(a as int, b as int) as bool {
                      none_from as List<int> = []; none as ~int =
                      none_from.first();
                      q as ~int = a.div(b);
                      return q == none;
                  }",
        name: "safe",
        args: &["10", "2"],
    },
    Case {
        program: "safe(a as int, b as int) as bool {
                      none_from as List<int> = []; none as ~int =
                      none_from.first();
                      q as ~int = a.div(b);
                      return q == none;
                  }",
        name: "safe",
        args: &["10", "0"],
    },
    Case {
        program: "safe(a as int, b as int) as bool {
                      none_from as List<int> = []; none as ~int =
                      none_from.first();
                      q as ~int = a.div(b);
                      return q == none;
                  }",
        name: "safe",
        args: &["-9223372036854775808", "-1"],
    },
    Case {
        program: "step(n as i8) as bool {
                      none_from as List<i8> = []; none as ~i8 =
                      none_from.first();
                      r as ~i8 = n.add(1);
                      return r != none;
                  }",
        name: "step",
        args: &["127"],
    },
    Case {
        program: "step(n as i8) as bool {
                      none_from as List<i8> = []; none as ~i8 =
                      none_from.first();
                      r as ~i8 = n.add(1);
                      return r != none;
                  }",
        name: "step",
        args: &["5"],
    },
    Case {
        program: "up(a as int, b as int) as int { return a << b; }",
        name: "up",
        args: &["1", "64"],
    },
    Case {
        program: "up(a as int, b as int) as int { return a << b; }",
        name: "up",
        args: &["1", "62"],
    },
    Case {
        program: "down(a as int, b as int) as int { return a >> b; }",
        name: "down",
        args: &["-16", "2"],
    },
    Case {
        program: "sum_to(n as int) as int {
                      total as mut int = 0;
                      i as mut int = 0;
                      while i < n { total = total + i; i = i + 1; }
                      return total;
                  }",
        name: "sum_to",
        args: &["100"],
    },
    Case {
        program: "over(a as int, b as int) as int {
                      if b != 0 && a / b > 1 { return 1; }
                      return 0;
                  }",
        name: "over",
        args: &["10", "0"],
    },
    Case {
        program: "deep(n as int) as int {
                      if n == 0 { return 0; }
                      return deep(n - 1) + 1;
                  }",
        name: "deep",
        args: &["50"],
    },
    Case {
        program: "deep(n as int) as int {
                      if n == 0 { return 0; }
                      return deep(n - 1) + 1;
                  }",
        name: "deep",
        args: &["200"],
    },
    Case {
        program: "checked(n as int) as int {
                      assert n < 10;
                      return n;
                  }",
        name: "checked",
        args: &["3"],
    },
    Case {
        program: "checked(n as int) as int {
                      assert n < 10;
                      return n;
                  }",
        name: "checked",
        args: &["12"],
    },
    Case {
        program: "pick(k as int) as int {
                      return match k { 1 => 10, 2 => 20, _ => 30, };
                  }",
        name: "pick",
        args: &["2"],
    },
    Case {
        program: "inside(a as int, n as int) as int {
                      return match 0 <= a < n && a != 3 {
                          true => 1,
                          false => 0,
                      };
                  }",
        name: "inside",
        args: &["4", "5"],
    },
];

#[test]
fn both_backends_give_the_same_answer() {
    let mut checked = 0;
    let mut faults = Vec::new();
    for case in CASES {
        let call = format!("{}({})", case.name, case.args.join(", "));
        let src = format!(
            "{}\nmain() {{ std::io::print(\"{{{call}}}\"); }}",
            case.program
        );
        let ours = interpreted(&src);
        let theirs = machine(&src, &call);
        if ours != theirs {
            faults.push(format!(
                "{call}: мы {ours:?}, машина {theirs:?}"
            ));
        }
        checked += 1;
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
    println!("сверено вызовов: {checked}");
}

/// Result from invoking the interpreter directly.
fn interpreted(src: &str) -> Answer {
    let path = written(src, "ast");
    let shown = path.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = fortis::load(&shown, &mut sink);
    let program = program.expect("читается");
    fortis::prepare(&program, &mut sink).expect("собрано");
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let answer = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(s, || {
                let mut out: Vec<String> = Vec::new();
                match fortis_interp::run(&program, &mut out) {
                    Ok(_) => Answer::Printed(out.join("\n")),
                    Err(fortis_interp::Escape::Fault(f)) => {
                        Answer::Fault(trap_of(&files, &f))
                    }
                    Err(fortis_interp::Escape::Broken(at)) => {
                        Answer::Fault(broken_trap(&files, at))
                    }
                    Err(other) => Answer::Other(format!("{other:?}")),
                }
            })
            .expect("поток выполнения")
            .join()
            .expect("выполнение не паникует")
    });
    std::fs::remove_dir_all(path.parent().unwrap()).ok();
    answer
}

/// Format trap output identically to the driver using the shared table.
fn trap_of(
    files: &[fortis_diagnostics::SourceFile],
    fault: &fortis_interp::Fault,
) -> Report {
    let reason = fault.reason().expect("у аварии есть причина");
    let site = fault.site().expect("у аварии есть место");
    let subject = match fault.detail() {
        fortis_interp::Detail::None => {
            text_at(files, site).unwrap_or("").to_string()
        }
        fortis_interp::Detail::Pair(index, length) => {
            fortis_trap::pair_detail(index, length)
        }
        fortis_interp::Detail::Literal(at) => text_at(files, at)
            .unwrap_or("")
            .trim_matches('"')
            .to_string(),
        fortis_interp::Detail::Said(index) => fortis_interp::said(index),
        fortis_interp::Detail::Arena(label) => format!(
            "{} in arena {}",
            text_at(files, site).unwrap_or(""),
            text_at(files, label).unwrap_or("")
        ),
    };
    Report {
        code: reason.id().to_string(),
        name: reason.name().to_string(),
        line: line_of(files, site),
        subject,
    }
}

fn broken_trap(
    files: &[fortis_diagnostics::SourceFile],
    at: fortis_diagnostics::Span,
) -> Report {
    let reason = fortis_trap::Reason::AssertionFailed;
    Report {
        code: reason.id().to_string(),
        name: reason.name().to_string(),
        line: line_of(files, at),
        subject: text_at(files, at).unwrap_or("assert").to_string(),
    }
}

fn line_of(
    files: &[fortis_diagnostics::SourceFile],
    span: fortis_diagnostics::Span,
) -> u32 {
    files
        .get(span.file as usize)
        .map(|file| file.line_col(span.start).0)
        .expect("место внутри исходников")
}

fn text_at<'a>(
    files: &'a [fortis_diagnostics::SourceFile],
    span: fortis_diagnostics::Span,
) -> Option<&'a str> {
    files
        .get(span.file as usize)?
        .src
        .get(span.start as usize..span.end as usize)
}

/// Result from the linked executable.
fn machine(src: &str, call: &str) -> Answer {
    let path = written(src, "native");
    let out = native::cli("native", &path, b"", "");
    std::fs::remove_dir_all(path.parent().unwrap()).ok();
    let stderr = String::from_utf8_lossy(&out.stderr);
    if let Some(said) = stderr.split("runtime trap[").nth(1) {
        assert_eq!(out.status.code(), Some(101), "{call}: {stderr}");
        let (code, rest) =
            said.split_once("]: ").expect("код причины");
        let (name, tail) = rest.split_once(':').expect("имя причины");
        let (subject, place) =
            tail.rsplit_once(" — ").expect("место аварии");
        let line = place
            .rsplit_once(':')
            .and_then(|(_, line)| line.trim().parse::<u32>().ok())
            .unwrap_or_else(|| {
                panic!("{call}: строка места в {place:?}")
            });
        return Answer::Fault(Report {
            code: code.to_string(),
            name: name.trim().to_string(),
            line,
            subject: subject.trim().to_string(),
        });
    }
    assert!(stderr.trim().is_empty(), "{call}: {stderr}");
    assert!(out.status.success(), "{call}: {:?}", out.status);
    let stdout = String::from_utf8(out.stdout).unwrap();
    let printed = stdout.strip_suffix('\n').expect("строка ответа");
    Answer::Printed(printed.to_string())
}

/// Write source text to a unique directory so parallel tests do not collide.
fn written(src: &str, what: &str) -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "lang-agree-{}-{turn}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let name = if what == "ll" { "probe.ll" } else { "probe.ft" };
    let path = dir.join(name);
    std::fs::write(&path, src).unwrap();
    path
}
