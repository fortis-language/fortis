#!/usr/bin/env python3
"""Benchmarks: runtime and peak memory usage.

`--examples` measures the example programs using the tree-walking interpreter
to track relative regressions across edits.

`--compare` runs a shared task suite on Fortis and on compiled languages (C,
C++, Rust, Zig, Go). Note that the interpreter walks ASTs while the others
compile to native machine code, so this measures the gap to native execution.

`--paths` measures programs under `bench` across VM execution, native compilation,
and standalone execution. Outputs are checked
for agreement before timing; a mismatch aborts timing for that program. The
summary is written to `spec/bench.txt`.

Results are appended to CSV files (never overwritten). Because noise only
slows runs down, the best time across repeated runs is reported.

Memory is the process peak working set in KiB. For native executables this
reflects the program itself; for `run` it includes the interpreter.

Usage:  python tools/bench.py --examples [--runs N]
        python tools/bench.py --compare [--runs N]
        python tools/bench.py --paths [--runs N]
"""
import argparse
import csv
import ctypes
import io
import os
import platform
import subprocess
import sys
import time

NL = chr(10)
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# CSV results are tracked in `bench/results`, compiled executables go to `build/bench`.
OUT = os.path.join(ROOT, "bench", "results")
WORK = os.path.join(ROOT, "build", "bench")
LANG_EXE = os.path.join(ROOT, "target", "release", "fortis.exe" if os.name == "nt" else "fortis")

# Competitor toolchains: language name, source extension, and release build
# command template with `{exe}` and `{src}` placeholders.
RIVALS = [
    ("c", ".c", ["gcc", "-O2", "-o", "{exe}", "{src}"]),
    ("cpp", ".cpp", ["g++", "-O2", "-o", "{exe}", "{src}"]),
    ("rust", ".rs", ["rustc", "-O", "-o", "{exe}", "{src}"]),
    (
        "zig",
        ".zig",
        [
            "zig",
            "build-exe",
            "-O",
            "ReleaseFast",
            "-femit-bin={exe}",
            "{src}",
        ],
    ),
    ("go", ".go", ["go", "build", "-o", "{exe}", "{src}"]),
]

FIELDS = [
    "дата",
    "набор",
    "задача",
    "язык",
    "повторов",
    "лучшее_мс",
    "худшее_мс",
    "память_КиБ",
    "код",
    "замечание",
]


class Memory(ctypes.Structure):
    """Windows process memory counters."""

    _fields_ = [
        ("cb", ctypes.c_ulong),
        ("PageFaultCount", ctypes.c_ulong),
        ("PeakWorkingSetSize", ctypes.c_size_t),
        ("WorkingSetSize", ctypes.c_size_t),
        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPagedPoolUsage", ctypes.c_size_t),
        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
        ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
        ("PagefileUsage", ctypes.c_size_t),
        ("PeakPagefileUsage", ctypes.c_size_t),
    ]


def peak_kib(process):
    """Peak working set of a finished process in KiB (Windows only).

    The process handle remains valid until closed, so peak counters can be
    queried after exit without polling in a separate thread.
    """
    if platform.system() != "Windows":
        return ""
    handle = getattr(process, "_handle", None)
    if handle is None:
        return ""
    info = Memory()
    info.cb = ctypes.sizeof(Memory)
    ok = ctypes.windll.psapi.GetProcessMemoryInfo(
        ctypes.c_void_p(int(handle)),
        ctypes.byref(info),
        ctypes.sizeof(info),
    )
    if not ok:
        return ""
    return info.PeakWorkingSetSize // 1024


def reap(process):
    """Wait for `process` and return `(exit_code, peak_kib)`."""
    if platform.system() == "Windows":
        process.wait()
        return process.returncode, peak_kib(process)
    _, status, usage = os.wait4(process.pid, 0)
    process.returncode = os.waitstatus_to_exitcode(status)
    peak = usage.ru_maxrss
    if sys.platform == "darwin":
        peak //= 1024
    return process.returncode, peak


def cpu_name():
    name = platform.processor().strip()
    if not name:
        try:
            with io.open("/proc/cpuinfo", encoding="utf-8", errors="replace") as f:
                for line in f:
                    key, sep, value = line.partition(":")
                    if sep and key.strip() in ("model name", "Processor", "Hardware"):
                        name = value.strip()
                        break
        except OSError:
            pass
    return name or platform.machine() or "не названа"


def answer(cmd, cwd=None):
    """First non-empty output line printed by the command (stdout or stderr).

    Zig debug prints write to stderr while gcc and others write to stdout,
    so both streams are combined.
    """
    p = subprocess.run(
        cmd,
        cwd=cwd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    both = ((p.stdout or "") + (p.stderr or "")).strip().split(NL)
    return both[0].strip() if both else ""


def measure(cmd, runs, cwd=None):
    """Run `cmd` `runs` times and return `(best_ms, worst_ms, peak_kib, exit_code)`."""
    best, worst, mem, code = None, None, "", 0
    for _ in range(runs):
        started = time.perf_counter()
        p = subprocess.Popen(
            cmd,
            cwd=cwd,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        code, got = reap(p)
        spent = (time.perf_counter() - started) * 1000
        if isinstance(got, int) and (mem == "" or got > mem):
            mem = got
        best = spent if best is None else min(best, spent)
        worst = spent if worst is None else max(worst, spent)
    return round(best, 1), round(worst, 1), mem if mem != "" else "н/д", code


def have(tool):
    """Return whether `tool` is available in `PATH`."""
    from shutil import which

    return which(tool) is not None


def release_build():
    """Build the compiler in release mode before benchmarking."""
    subprocess.run(
        [
            "cargo",
            "build",
            "-q",
            "--release",
            "-p",
            "fortis",
            "--manifest-path",
            os.path.join(ROOT, "Cargo.toml"),
        ],
        check=True,
    )


def write(rows, name):
    os.makedirs(OUT, exist_ok=True)
    path = os.path.join(OUT, name + ".csv")
    fresh = not os.path.exists(path)
    with io.open(path, "a", encoding="utf-8", newline="") as f:
        w = csv.DictWriter(f, fieldnames=FIELDS, delimiter=";")
        if fresh:
            w.writeheader()
        for r in rows:
            w.writerow(r)
    return path


def today():
    return time.strftime("%Y-%m-%d %H:%M")


def bench_examples(runs):
    """Measure all example programs using the interpreter."""
    release_build()
    folder = os.path.join(ROOT, "examples")
    rows = []
    for name in sorted(os.listdir(folder)):
        if not name.endswith(".ft"):
            continue
        path = os.path.join(folder, name)
        # Intentionally rejected examples are benchmarked with `check` since
        # there is no runtime execution to measure.
        head = io.open(path, encoding="utf-8").readline()
        mode = "check" if "отвергается" in head else "run"
        best, worst, mem, code = measure(
            [LANG_EXE, mode, path], runs
        )
        rows.append(
            {
                "дата": today(),
                "набор": "примеры",
                "задача": name[:-3],
                "язык": "fortis",
                "повторов": runs,
                "лучшее_мс": best,
                "худшее_мс": worst,
                "память_КиБ": mem,
                "код": code,
                "замечание": mode,
            }
        )
    path = write(rows, "examples")
    print("примеров измерено: %d" % len(rows))
    print("записано в %s" % os.path.relpath(path, ROOT))
    slowest = sorted(rows, key=lambda r: -r["лучшее_мс"])[:5]
    print("самые долгие:")
    for r in slowest:
        print(
            "  %-28s %7.1f мс  %s КиБ"
            % (r["задача"], r["лучшее_мс"], r["память_КиБ"])
        )
    return 0


def respond(cmd):
    """Full response: exit code and stripped stdout."""
    p = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return p.returncode, p.stdout.strip()


def remove_quietly(path):
    try:
        os.remove(path)
    except OSError:
        pass


def built(path):
    """Build an executable beside `path`; return `None` on refusal or missing linker."""
    exe = path[:-3] + ".exe"
    done = subprocess.run(
        [LANG_EXE, "build", path],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if done.returncode != 0 or not os.path.isfile(exe):
        return None
    return exe


def agree(path, exe):
    """Verify that the interpreter and linked executable agree."""
    want = respond([LANG_EXE, "run", path])
    got = respond([exe])
    if got != want:
        return "exe", want, got
    return None


def bench_paths(runs):
    """Measure VM execution, native build, and native execution separately."""
    release_build()
    folder = os.path.join(ROOT, "bench")
    programs = sorted(
        n[:-3] for n in os.listdir(folder) if n.endswith(".ft")
    )

    rows = []
    bad = []
    for task in programs:
        path = os.path.join(folder, task + ".ft")
        exe = built(path)
        if exe is None:
            bad.append((task, ("build", (0, "executable"), (1, "build failed"))))
            continue
        split = agree(path, exe)
        if split:
            bad.append((task, split))
            remove_quietly(exe)
            continue
        routes = [
            ("run", [LANG_EXE, "run", path]),
            ("build", [LANG_EXE, "build", path]),
            ("exe", [exe]),
        ]
        for name, cmd in routes:
            best, worst, mem, code = measure(cmd, runs)
            if code != 0:
                bad.append((task, (name, (0, "exit 0"), (code, f"exit {code}"))))
            rows.append(
                {
                    "дата": today(),
                    "набор": "пути",
                    "задача": task,
                    "язык": name,
                    "повторов": runs,
                    "лучшее_мс": best,
                    "худшее_мс": worst,
                    "память_КиБ": mem,
                    "код": code,
                    "замечание": "",
                }
            )
        if exe is not None and os.path.isfile(exe):
            remove_quietly(exe)

    path = write(rows, "paths")
    print("программ замерено: %d" % len(programs))
    print("записано в %s" % os.path.relpath(path, ROOT))
    for task, (name, want, got) in bad:
        print(
            "ОТВЕТ РАЗОШЁЛСЯ %s: %s — %r вместо %r"
            % (task, name, got[1], want[1])
        )
    print()
    print("лучшее время, мс (пик памяти, КиБ)")
    by = {(r["задача"], r["язык"]): r for r in rows}
    names = ["run", "build", "exe"]
    for task in programs:
        print("  %-14s" % task, end="")
        for name in names:
            r = by.get((task, name))
            if r:
                print("%12s" % r["лучшее_мс"], end="")
            else:
                print("%12s" % "—", end="")
        print()
    print("  %-14s" % "", end="")
    for name in names:
        print("%12s" % name, end="")
    print()
    snapshot = write_bench_txt(rows, runs)
    return 1 if bad or not snapshot else 0


def write_bench_txt(rows, runs):
    """Write the summary snapshot to `spec/bench.txt`."""
    if any(not isinstance(r["память_КиБ"], int) for r in rows):
        print("память недоступна: %s не перезаписан"
              % os.path.relpath(os.path.join(ROOT, "spec", "bench.txt"), ROOT)
              .replace(os.sep, "/"), file=sys.stderr)
        return False
    cpu = cpu_name()
    by = {(r["задача"], r["язык"]): r for r in rows}
    names = ["run", "build", "exe"]
    tasks = sorted({r["задача"] for r in rows})
    lines = [
        "пути: " + ", ".join(names),
        "машина: %s, %d ядер" % (cpu, os.cpu_count() or 0),
        "дата: %s" % today(),
        "повторов на замер: %d, лучшее" % runs,
        "память: пик рабочего набора, КиБ",
        "",
    ]
    for task in tasks:
        lines.append("%s:" % task)
        for name in names:
            r = by.get((task, name))
            if r:
                lines.append(
                    "  %s: %s мс, %s КиБ"
                    % (name, r["лучшее_мс"], r["память_КиБ"])
                )
        lines.append("")
    target = os.path.join(ROOT, "spec", "bench.txt")
    with io.open(target, "w", encoding="utf-8", newline="\n") as f:
        f.write(NL.join(lines) + NL)
    print("снимок записан в %s" % os.path.relpath(target, ROOT))
    return True


def bench_compare(runs):
    """Run the shared task suite across Fortis and compiled languages."""
    suite = os.path.join(ROOT, "bench", "fortis")
    tasks = sorted(
        n[:-3] for n in os.listdir(suite) if n.endswith(".ft")
    ) if os.path.isdir(suite) else []
    if not tasks:
        print(
            "нет набора для сравнения: %s (нужны задачи .ft и исходники "
            "соперников в bench/<язык>)"
            % os.path.relpath(suite, ROOT).replace(os.sep, "/"),
            file=sys.stderr,
        )
        return 1
    release_build()
    work = os.path.join(WORK, "exe")
    os.makedirs(work, exist_ok=True)
    rows = []
    for task in tasks:
        source = os.path.join(suite, task + ".ft")
        want = answer([LANG_EXE, "run", source])
        best, worst, mem, code = measure(
            [LANG_EXE, "run", source], runs
        )
        rows.append(
            {
                "дата": today(),
                "набор": "сравнение",
                "задача": task,
                "язык": "fortis",
                "повторов": runs,
                "лучшее_мс": best,
                "худшее_мс": worst,
                "память_КиБ": mem,
                "код": code,
                "замечание": "обход дерева",
            }
        )
        for lang, ext, how in RIVALS:
            if not have(how[0]):
                rows.append(
                    {
                        "дата": today(),
                        "набор": "сравнение",
                        "задача": task,
                        "язык": lang,
                        "повторов": 0,
                        "лучшее_мс": "",
                        "худшее_мс": "",
                        "память_КиБ": "",
                        "код": "",
                        "замечание": "нет %s" % how[0],
                    }
                )
                continue
            src = os.path.join(ROOT, "bench", lang, task + ext)
            exe = os.path.join(work, "%s_%s.exe" % (task, lang))
            # Substitute `{exe}` and `{src}` in place because each compiler
            # expects its arguments in a different order.
            recipe = [
                part.format(exe=exe, src=src) for part in how
            ]
            built = subprocess.run(
                recipe,
                cwd=work,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            if built.returncode != 0 or not os.path.exists(exe):
                why = (built.stderr or "").strip().split(NL)
                rows.append(
                    {
                        "дата": today(),
                        "набор": "сравнение",
                        "задача": task,
                        "язык": lang,
                        "повторов": 0,
                        "лучшее_мс": "",
                        "худшее_мс": "",
                        "память_КиБ": "",
                        "код": built.returncode,
                        "замечание": "не собралось: %s"
                        % (why[0][:60] if why else ""),
                    }
                )
                continue
            # Verify outputs match before accepting the timing row.
            got = answer([exe])
            same = got == want
            best, worst, mem, code = measure([exe], runs)
            rows.append(
                {
                    "дата": today(),
                    "набор": "сравнение",
                    "задача": task,
                    "язык": lang,
                    "повторов": runs,
                    "лучшее_мс": best,
                    "худшее_мс": worst,
                    "память_КиБ": mem,
                    "код": code,
                    "замечание": "машинный код"
                    if same
                    else "ОТВЕТ РАЗОШЁЛСЯ: %s вместо %s"
                    % (got[:20], want[:20]),
                }
            )
    path = write(rows, "compare")
    print("записано в %s" % os.path.relpath(path, ROOT))
    show(rows, tasks)
    return 0


def show(rows, tasks):
    """Print a task-by-language summary table."""
    langs = ["fortis"] + [name for name, _, _ in RIVALS]
    by = {(r["задача"], r["язык"]): r for r in rows}
    print()
    print("лучшее время, мс")
    print("  %-10s" % "задача" + "".join("%>10s" % "" for _ in []), end="")
    for lang in langs:
        print("%10s" % lang, end="")
    print()
    for task in tasks:
        print("  %-10s" % task, end="")
        for lang in langs:
            r = by.get((task, lang))
            cell = "—" if not r or r["лучшее_мс"] == "" else r["лучшее_мс"]
            print("%10s" % cell, end="")
        print()
    print()
    print("пик памяти, КиБ")
    print("  %-10s" % "задача", end="")
    for lang in langs:
        print("%10s" % lang, end="")
    print()
    for task in tasks:
        print("  %-10s" % task, end="")
        for lang in langs:
            r = by.get((task, lang))
            cell = "—" if not r or r["память_КиБ"] == "" else r["память_КиБ"]
            print("%10s" % cell, end="")
        print()
    print()
    print("Числа эти — про наше нынешнее выполнение, а не про язык:")
    print("у нас обход дерева, у соперников машинный код.")
    split = [r for r in rows if "РАЗОШЁЛСЯ" in str(r["замечание"])]
    if split:
        print()
        print("ОТВЕТЫ РАЗОШЛИСЬ — замер этих строк ничего не значит:")
        for r in split:
            print("  %s / %s: %s" % (r["задача"], r["язык"],
                                     r["замечание"]))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--examples", action="store_true",
                    help="все наши примеры нашим выполнением")
    ap.add_argument("--compare", action="store_true",
                    help="один набор задач на всех языках")
    ap.add_argument("--paths", action="store_true",
                    help="мерные программы тремя путями")
    ap.add_argument("--runs", type=int, default=5,
                    help="сколько повторов на замер (по умолчанию 5)")
    a = ap.parse_args()
    if not a.examples and not a.compare and not a.paths:
        ap.print_help()
        return 2
    code = 0
    if a.examples:
        code |= bench_examples(a.runs)
    if a.compare:
        code |= bench_compare(a.runs)
    if a.paths:
        code |= bench_paths(a.runs)
    return code


def self_check():
    assert cpu_name() != "не названа"
    p = subprocess.Popen(
        [sys.executable, "-c", "pass"],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    code, peak = reap(p)
    assert code == 0 and isinstance(peak, int) and peak > 0


if __name__ == "__main__":
    self_check()
    sys.exit(main())
