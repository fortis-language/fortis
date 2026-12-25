#!/usr/bin/env python3
"""Machine-code coverage metric: how many corpus programs the JIT executes.

Checks all `*.ft` files under `probes` and `examples`.
For each program:
  1. `fortis run` — exit code 0: the program counts toward coverage. A runtime
     trap counts toward trap coverage: native execution must stop with the
     same message. Any other nonzero exit code excludes the program.
  2. `fortis jit` — compares stdout with the interpreter, and for traps also
     compares the trap line.
     If the output matches, the program counts as matched.
     If the exit code is nonzero and stderr reports E9005, it is recorded in
     the refusal table.
     Anything else is a crash: process abort, internal compiler error (I1003,
     I1004: double free, block not freed on exit), or output mismatch. A crash
     fails `--check`: a refusal marks the backend boundary, a crash is a bug.

Each run is capped by time and, when `psutil` is installed, by memory so a
program that grows without bound cannot exhaust the machine.

The summary in `spec/native.txt` starts with four counts: programs executed
natively (`native`) out of total (`programs`), and traps reproduced (`faults`)
out of total (`trapped`). `--check` requires exact equality rather than
"at least" so stale summaries are caught immediately.

Usage:
    python tools/native.py
    python tools/native.py --check
    python tools/native.py --bless
"""
import argparse
import os
import re
import subprocess
import sys
import threading
import time

try:
    import psutil
except ImportError:
    psutil = None

DEFAULT_COMPILER = os.path.join(
    "target", "debug", "fortis.exe" if os.name == "nt" else "fortis")
NATIVE_TXT = os.path.join("spec", "native.txt")
TIMEOUT = 20
MEMORY = 1024 * 1024 * 1024

REASON_RE = re.compile(r"no machine code for `[^`]*`:\s*(.+)")
QUOTES_RE = re.compile(r"`[^`]+`")


def find_programs(base_dirs):
    found = []
    for b in base_dirs:
        if not os.path.isdir(b):
            continue
        for root, _, files in os.walk(b):
            for f in sorted(files):
                if f.endswith(".ft"):
                    found.append(os.path.join(root, f))
    return sorted(found)


class Ran:
    def __init__(self, returncode, stdout, stderr):
        self.returncode = returncode
        self.stdout = stdout
        self.stderr = stderr


def run_capped(args):
    """Run with time and memory limits; returns (None, reason) if exceeded."""
    # Test programs have no interactive input: reads hit EOF instead of
    # blocking on the caller's stdin.
    proc = subprocess.Popen(args, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE,
                            stdin=subprocess.DEVNULL)
    over = []

    def watch():
        start = time.time()
        try:
            ps = psutil.Process(proc.pid) if psutil else None
        except psutil.NoSuchProcess:
            return
        while proc.poll() is None:
            try:
                if ps and ps.memory_info().rss > MEMORY:
                    over.append("memory")
            except psutil.NoSuchProcess:
                return
            if time.time() - start > TIMEOUT:
                over.append("timeout")
            if over:
                proc.kill()
                return
            time.sleep(0.05)

    guard = threading.Thread(target=watch)
    guard.start()
    out, err = proc.communicate()
    guard.join()
    if over:
        return None, over[0]
    text = lambda b: b.decode("utf-8", "replace").replace("\r\n", "\n")
    return Ran(proc.returncode, text(out), text(err)), None


def traps(stderr):
    return [ln for ln in stderr.splitlines() if "runtime trap" in ln]


def norm_path(p):
    return p.replace("\\", "/")


def main():
    parser = argparse.ArgumentParser(description="Native JIT coverage check")
    parser.add_argument("--compiler", default=DEFAULT_COMPILER, help="Path to fortis binary")
    parser.add_argument("--check", action="store_true", help="Verify against spec/native.txt")
    parser.add_argument("--bless", action="store_true", help="Update spec/native.txt")
    args = parser.parse_args()

    compiler = args.compiler
    if not os.path.isfile(compiler):
        sys.exit(f"компилятор не найден: {compiler}")

    programs = find_programs([os.path.join("probes"), os.path.join("examples")])

    interp_ok = 0
    machine_ok = 0
    faulted = 0
    fault_matched = []
    matched = []
    mismatches = []
    crashes = []
    refusals = {}
    fault_refusals = {}

    for path in programs:
        r, _ = run_capped([compiler, "run", path])
        if r is None:
            continue

        fault = traps(r.stderr)
        if r.returncode != 0 and not fault:
            continue
        if fault:
            faulted += 1
        else:
            interp_ok += 1

        j, over = run_capped([compiler, "jit", path])
        rel_path = norm_path(path)
        if j is None:
            crashes.append((rel_path, over))
            continue

        if fault and j.returncode != 0 and traps(j.stderr):
            want = (r.stdout, fault)
            got = (j.stdout, traps(j.stderr))
            if got == want:
                fault_matched.append(rel_path)
            else:
                mismatches.append((rel_path, "trap mismatch",
                                   "\n".join([r.stdout] + fault),
                                   "\n".join([j.stdout] + got[1])))
        elif j.returncode == 0:
            if fault:
                mismatches.append((rel_path, "no trap", "\n".join(fault),
                                   j.stdout))
            elif j.stdout == r.stdout:
                machine_ok += 1
                matched.append(rel_path)
            else:
                mismatches.append((rel_path, "stdout mismatch", r.stdout, j.stdout))
        else:
            stderr = j.stderr
            m = REASON_RE.search(stderr)
            if "E9005" in stderr and m:
                raw_reason = m.group(1).strip()
                cleaned = QUOTES_RE.sub("…", raw_reason)
                table = fault_refusals if fault else refusals
                table[cleaned] = table.get(cleaned, 0) + 1
            else:
                lines = [ln.strip() for ln in stderr.splitlines()
                         if ln.strip().startswith("error")
                         or "thread" in ln]
                first = lines[0] if lines else (
                    f"код выхода {j.returncode & 0xffffffff:#x}")
                crashes.append((rel_path, first))

    jit_name = "fortis jit"
    print(f"Интерпретатор: {interp_ok}, Машина: {machine_ok}, "
          f"Совпало: {len(matched)}, Аварий: {len(crashes)}, "
          f"Расхождений: {len(mismatches)}")
    print(f"Остановлены аварией: {faulted}, "
          f"машина остановилась так же: {len(fault_matched)}")
    print("\nТаблица отказов:")
    print(f"{'отказов':>8} | первый отказ {jit_name}")
    print("-" * 10 + "+" + "-" * 50)
    for reason, count in sorted(refusals.items(), key=lambda x: (-x[1], x[0])):
        print(f"{count:8d} | {reason}")
    if fault_refusals:
        print("\nОтказы у остановленных аварией:")
        for reason, count in sorted(fault_refusals.items(),
                                    key=lambda x: (-x[1], x[0])):
            print(f"{count:8d} | {reason}")

    if args.bless:
        os.makedirs(os.path.dirname(NATIVE_TXT), exist_ok=True)
        with open(NATIVE_TXT, "w", encoding="utf-8", newline="\n") as f:
            f.write(f"native: {len(matched)}\n")
            f.write(f"programs: {interp_ok}\n")
            f.write(f"faults: {len(fault_matched)}\n")
            f.write(f"trapped: {faulted}\n")
            for p in sorted(matched + fault_matched):
                f.write(f"{p}\n")
        print(f"\nЗаписано {len(matched)} программ в {NATIVE_TXT}")
        return

    if args.check:
        errors = []
        if mismatches:
            for p, why, want, got in mismatches:
                errors.append(f"РАСХОЖДЕНИЕ {p}: {why}\n  интерпретатор:\n{want}\n  машина:\n{got}")
        if crashes:
            for p, why in crashes:
                errors.append(f"АВАРИЯ {p}: {why}")

        if args.check:
            if not os.path.isfile(NATIVE_TXT):
                errors.append(f"файл {NATIVE_TXT} не существует, запустите --bless")
            else:
                with open(NATIVE_TXT, "r", encoding="utf-8") as f:
                    lines = [line.strip() for line in f if line.strip()]
                head = {k.strip(): v.strip() for k, v in
                        (ln.split(":", 1) for ln in lines
                         if ":" in ln and "/" not in ln)}
                got = {
                    "native": (len(matched), "машина исполняет программ"),
                    "programs": (interp_ok, "интерпретатор исполняет программ"),
                    "faults": (len(fault_matched), "машина повторяет аварий"),
                    "trapped": (faulted, "интерпретатор останавливает аварией"),
                }
                for key, (now, what) in got.items():
                    said = head.get(key)
                    if said is None or not said.isdigit():
                        errors.append(
                            f"неверный формат {NATIVE_TXT}: нет строки '{key}: N'")
                    elif now < int(said):
                        errors.append(
                            f"регрессия: {what} {now}, в сводке {said}")
                    elif now != int(said):
                        errors.append(
                            f"сводка отстала: {what} {now}, в сводке {said}; "
                            f"--bless и числа глав (numbers.py скажет где)")

        if errors:
            print("\nОШИБКИ ПРОВЕРКИ:")
            for err in errors:
                print(err)
            sys.exit(1)


if __name__ == "__main__":
    main()
