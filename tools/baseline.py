"""Language behavior snapshot: full compiler output for every program.

Examples and probes keep a single-line expectation (print output or
rejection substring). That is not enough when refactoring compiler
internals: a program rejected for a different reason with the same substring
still passes, and reordered diagnostics go unnoticed.

This snapshot records everything: for every program in `examples` and
`probes`, the output, ordered diagnostics, and exit code of `fortis check`
and `fortis run`. It lives in `spec/baseline.txt` so behavior changes show
up directly in diffs.

Each program runs twice. If the two runs differ, the program depends on time,
input, or randomness; it is marked unstable and skipped during comparison.

Usage:  python tools/baseline.py            compare against snapshot
        python tools/baseline.py --bless    rewrite snapshot
"""
import argparse
import concurrent.futures
import difflib
import glob
import io
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOLS = os.path.dirname(os.path.abspath(__file__))
if TOOLS not in sys.path:
    sys.path.insert(0, TOOLS)
from probes import directives, read

CODE = ROOT
SNAPSHOT = os.path.join(ROOT, "spec", "baseline.txt")
EXE = os.path.join(CODE, "target", "debug",
                   "fortis.exe" if os.name == "nt" else "fortis")
MODES = ("check", "run")
UNSTABLE = "<нестабильно: ответ меняется от запуска к запуску>"
LIMIT = 60


def programs():
    """All language programs as paths relative to the repo root."""
    found = []
    for top in ("examples", "probes"):
        pattern = os.path.join(CODE, top, "**", "*.ft")
        for path in glob.glob(pattern, recursive=True):
            found.append(os.path.relpath(path, CODE).replace(os.sep, "/"))
    return sorted(found)


def stdin_bytes(text):
    spec, _ = directives(text)
    return spec.get("stdin", "").encode("utf-8")


def answer(mode, path, compiler):
    """Full compiler response as a single text block."""
    source = read(os.path.join(CODE, path))
    try:
        run = subprocess.run(
            [compiler, mode, path], cwd=CODE, input=stdin_bytes(source),
            capture_output=True, timeout=LIMIT,
        )
    except subprocess.TimeoutExpired:
        return "<не уложилась в %d с>" % LIMIT
    # Diagnostics print paths; normalize separators so snapshots match
    # across operating systems.
    out = visible((run.stdout or b"").decode("utf-8", errors="replace")
                  .replace("\\", "/"))
    err = visible((run.stderr or b"").decode("utf-8", errors="replace")
                  .replace("\\", "/"))
    return "вывод:\n%sсообщения:\n%sвыход: %d" % (out, err, run.returncode)


def visible(text):
    """Render control characters explicitly instead of emitting raw bytes.

    Probe `01_nul.ft` tests a NUL byte in source and the compiler echoes it
    in its message. A raw NUL would make the snapshot binary for git and
    hide behavior diffs.
    """
    return "".join(
        c if c in "\n\t" or ord(c) >= 32 else "<U+%04X>" % ord(c)
        for c in text)


def take(mode, path, compiler):
    first = answer(mode, path, compiler)
    second = answer(mode, path, compiler)
    return (mode, path, first if first == second else UNSTABLE)


def snapshot(compiler=EXE):
    jobs = [(m, p) for p in programs() for m in MODES]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 4) as pool:
        done = list(pool.map(lambda j: take(*j, compiler), jobs))
    return {(m, p): text for m, p, text in done}


def render(shot):
    parts = []
    for (mode, path) in sorted(shot, key=lambda k: (k[1], k[0])):
        parts.append("=== %s %s\n%s\n" % (mode, path, shot[(mode, path)]))
    return "".join(parts)


def parse(text):
    shot, key, body = {}, None, []
    for line in text.split("\n"):
        if line.startswith("=== "):
            if key:
                shot[key] = "\n".join(body).rstrip("\n")
            mode, path = line[4:].split(" ", 1)
            key, body = (mode, path), []
        else:
            body.append(line)
    if key:
        shot[key] = "\n".join(body).rstrip("\n")
    return shot


def compare(old, new):
    """Diff two snapshots: human-readable lines, or empty when equal."""
    lines = []
    for key in sorted(set(old) | set(new), key=lambda k: (k[1], k[0])):
        mode, path = key
        if key not in old:
            lines.append("+ новая программа: %s %s" % (mode, path))
            continue
        if key not in new:
            lines.append("- программы больше нет: %s %s" % (mode, path))
            continue
        if UNSTABLE in (old[key], new[key]) or old[key] == new[key]:
            continue
        lines.append("~ %s %s" % (mode, path))
        for d in difflib.unified_diff(old[key].split("\n"),
                                      new[key].split("\n"),
                                      "было", "стало", lineterm="", n=1):
            lines.append("    " + d)
    return lines


def build():
    subprocess.run(["cargo", "build", "-q", "-p", "fortis"], cwd=CODE,
                   check=True)


def main(argv):
    parser = argparse.ArgumentParser()
    parser.add_argument("--bless", action="store_true")
    parser.add_argument("--compiler", default=EXE)
    parser.add_argument("--no-build", action="store_true")
    args = parser.parse_args(argv)
    if not args.no_build:
        build()
    new = snapshot(os.path.abspath(args.compiler))
    if args.bless:
        io.open(SNAPSHOT, "w", encoding="utf-8", newline="\n").write(
            render(new))
        unstable = sum(1 for t in new.values() if t == UNSTABLE)
        print("снимок записан: %d ответов, нестабильных %d"
              % (len(new), unstable))
        return 0
    if not os.path.exists(SNAPSHOT):
        print("снимка нет: python tools/baseline.py --bless",
              file=sys.stderr)
        return 1
    old = parse(io.open(SNAPSHOT, encoding="utf-8").read())
    lines = compare(old, new)
    if lines:
        print("ПОВЕДЕНИЕ ИЗМЕНИЛОСЬ (%d мест):"
              % sum(1 for l in lines if not l.startswith("    ")),
              file=sys.stderr)
        for l in lines:
            print("  " + l, file=sys.stderr)
        return 1
    print("поведение не изменилось: %d ответов" % len(new))
    return 0


def self_check():
    """Parsing inverts rendering, and comparison detects differences."""
    shot = {("run", "a.ft"): "вывод:\n1\nсообщения:\nвыход: 0",
            ("check", "a.ft"): "вывод:\nok\nсообщения:\nвыход: 0"}
    assert parse(render(shot)) == shot
    assert compare(shot, shot) == []
    other = dict(shot)
    other[("run", "a.ft")] = "вывод:\n2\nсообщения:\nвыход: 0"
    assert compare(shot, other)[0] == "~ run a.ft"
    other[("run", "a.ft")] = UNSTABLE
    assert compare(shot, other) == []
    assert stdin_bytes('//@ stdin: "hello\\n"') == b"hello\n"
    assert stdin_bytes("main() {}") == b""


if __name__ == "__main__":
    self_check()
    sys.exit(main(sys.argv[1:]))
