#!/usr/bin/env python3
"""Compare the native corpus with the VM at -O0 and -O3."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import time

try:
    import psutil
except ImportError:
    psutil = None

NO_PROCESS = (ProcessLookupError, psutil.NoSuchProcess) if psutil else (ProcessLookupError,)
ROOT = Path(__file__).resolve().parent.parent
DEFAULT_COMPILER = ROOT / "target/debug" / ("fortis.exe" if os.name == "nt" else "fortis")
NATIVE_TXT = ROOT / "spec/native.txt"
COUNTS = ("native", "programs", "faults", "trapped")
TIMEOUT = 60
MEMORY = 1024 * 1024 * 1024

class Ran:
    def __init__(self, returncode, stdout, stderr):
        self.returncode = returncode
        self.stdout = stdout
        self.stderr = stderr


def run_capped(args, cwd, data=b"", env=None):
    """Run with time and memory limits; returns (None, reason) if exceeded."""
    # Test programs have no interactive input: reads hit EOF instead of
    # blocking on the caller's stdin.
    proc = subprocess.Popen(args, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE,
                            stdin=subprocess.PIPE,
                            cwd=cwd,
                            env=env)
    over = []

    def watch():
        start = time.time()
        try:
            ps = psutil.Process(proc.pid) if psutil else None
        except NO_PROCESS:
            return
        while proc.poll() is None:
            try:
                if ps and ps.memory_info().rss > MEMORY:
                    over.append("memory")
            except NO_PROCESS:
                return
            if time.time() - start > TIMEOUT:
                over.append("timeout")
            if over:
                proc.kill()
                return
            time.sleep(0.05)

    guard = threading.Thread(target=watch)
    guard.start()
    out, err = proc.communicate(data)
    guard.join()
    if over:
        return None, over[0]
    return Ran(proc.returncode, out, err), None


def native(compiler, path, directory, data, level):
    env = dict(os.environ, FORTIS_OPT=level, FORTIS_CHECK_LEAKS="1")
    built, limit = run_capped([compiler, "build", path], directory, env=env)
    if limit:
        return None, f"build: {limit}"
    if built.returncode != 0:
        return None, f"build exit {built.returncode}: {built.stderr.decode('utf-8', 'replace')}"
    exe = directory / path.with_suffix(".exe")
    if not exe.is_file():
        return None, f"build did not write {exe.name}"
    try:
        ran, limit = run_capped([exe], directory, data, env)
        if limit:
            return None, f"execution: {limit}"
        ran.stderr = built.stderr + ran.stderr
        return ran, None
    finally:
        try:
            exe.unlink()
        except OSError:
            pass


def is_trap(code, stderr):
    return code == 101 and b"runtime trap[" in stderr


def counts_for(ok, traps, expected_faults):
    return {
        "native": ok,
        "programs": ok + traps,
        "faults": expected_faults,
        "trapped": traps,
    }


def self_check():
    assert counts_for(1, 1, 1) == {"native": 1, "programs": 2, "faults": 1, "trapped": 1}
    assert is_trap(101, b"runtime trap[R1002]: DivisionByZero")
    assert not is_trap(101, b"boom")


def compare(compiler, path, directory, discover):
    if not (directory / path).is_file():
        return None, [f"{path}: missing corpus program"]
    # The coverage manifest records executions with stdin at EOF.
    data = b""
    vm, limit = run_capped([compiler, "run", path], directory, data)
    if limit:
        return None, [f"{path}: MIR-VM {limit}"]
    if vm.returncode == 0:
        trap = False
    elif is_trap(vm.returncode, vm.stderr):
        trap = True
    elif discover and vm.returncode in (1, 2):
        return None, []
    else:
        return None, [f"{path}: MIR-VM exit {vm.returncode}, stderr={vm.stderr!r}"]

    want = (vm.returncode, vm.stdout, vm.stderr)
    errors = []
    for level in ("0", "3"):
        ran, problem = native(compiler, path, directory, data, level)
        if problem:
            errors.append(f"{path} -O{level}: {problem}")
        else:
            got = (ran.returncode, ran.stdout, ran.stderr)
            if got != want:
                errors.append(f"{path} -O{level}: VM {want!r} != native {got!r}")
    return trap, errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path, default=DEFAULT_COMPILER)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="Verify against spec/native.txt")
    mode.add_argument("--diff", action="store_true", help="Compare both optimization levels byte for byte")
    mode.add_argument("--bless", action="store_true", help="Regenerate spec/native.txt from probes and examples")
    args = parser.parse_args()
    compiler = args.compiler.resolve()
    if not compiler.is_file():
        parser.error(f"compiler not found: {compiler}")

    folders = ("examples", "probes")
    expected = {}
    if args.bless or args.diff:
        programs = sorted(p.relative_to(ROOT) for folder in folders for p in (ROOT / folder).rglob("*.ft"))
    else:
        lines = NATIVE_TXT.read_text(encoding="utf-8").splitlines()
        for key, line in zip(COUNTS, lines):
            label, _, value = line.partition(": ")
            if label != key or not value.isdecimal():
                parser.error(f"bad {key} counter in {NATIVE_TXT}")
            expected[key] = int(value)
        programs = [Path(line) for line in lines[len(COUNTS):] if line.strip()]
        if not programs or len(set(programs)) != len(programs) or any(
            p.is_absolute() or ".." in p.parts or p.parts[0] not in folders or p.suffix != ".ft"
            for p in programs
        ):
            parser.error(f"bad corpus list in {NATIVE_TXT}")

    matched = []
    errors = []
    ok = traps = expected_faults = 0
    # Keep source paths relative and leave any existing native files untouched.
    with TemporaryDirectory(prefix="fortis-native-", ignore_cleanup_errors=True) as temp:
        directory = Path(temp)
        for folder in folders:
            shutil.copytree(ROOT / folder, directory / folder,
                            ignore=shutil.ignore_patterns("*.exe", "*.o"))
        with ThreadPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as workers:
            results = workers.map(lambda p: compare(compiler, p, directory, args.bless or args.diff), programs)
            for path, (trap, failures) in zip(programs, results):
                errors.extend(failures)
                if trap is not None and trap:
                    expected_faults += 1
                if trap is not None and not failures:
                    matched.append(path.as_posix())
                    if trap:
                        traps += 1
                    else:
                        ok += 1

    counts = counts_for(ok, traps, expected_faults)
    if not args.bless and not args.diff and (counts != expected or len(matched) != len(programs)):
        errors.append(f"{NATIVE_TXT.name}: expected {expected}, matched {counts}")
    print(f"MIR-VM == LLVM -O0 == LLVM -O3: {len(matched)}/{len(programs)}, "
          f"ok={ok}, traps={traps}, mismatches/failures={len(errors)}")
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    if args.bless:
        NATIVE_TXT.write_text("\n".join(
            [f"{key}: {counts[key]}" for key in COUNTS] + matched
        ) + "\n", encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    self_check()
    sys.exit(main())
