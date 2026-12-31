#!/usr/bin/env python3
"""Run the probe corpus.

The corpus is an executable specification of the language tested directly
against the compiler.

Only proven probes are tracked: a proven probe passed and is listed in
`spec/probes-proven.txt`; everything else is unproven by default. Unlike an
allowlist of skipped failures, only passing probes can be recorded.

Three properties are checked:

  * a proven probe must keep passing — otherwise it is a regression;
  * a passing probe must be in the list — otherwise the list is stale;
  * unproven probes do not fail the check, but their count is printed.

Update the list:  python tools/probes.py --bless

Directives: `//@ expect`, `//@ stdout`, `//@ stderr`, `//@ exit-code`,
`//@ stdin`, `//@ ignore`, and inline expectations `//=> ...` / `//=^ ...`.
Unknown directives, unknown `expect` values, and `//@ ignore` without a
reason are rejected.

A negative probe must receive a language diagnostic, not a compiler crash:
a nonzero exit code alone could come from a panic.

Simplification: inline expectations match substrings of diagnostic output
without checking line numbers.

Usage:  python tools/probes.py [--compiler PATH] [--file PATH] [--check]
        python tools/probes.py --bless
"""
import argparse
import io
import os
import re
import subprocess
import sys

BS = chr(92)
CR = chr(13)
LF = chr(10)

DEFAULT_COMPILER = os.path.join(
    "target", "debug", "fortis.exe" if os.name == "nt" else "fortis")
PROVEN = os.path.join("spec", "probes-proven.txt")

# Markers indicating the compiler rejected the program: parse/check error,
# runtime trap, or failure value.
SAID = re.compile(r"ошибка:|ошибок:|авария|отказ|error:|note:|runtime trap|the program failed")

# `could not compile` is excluded because it is the normal summary line for
# language rejections. Compiler crashes still surface as panics/stack overflows.
CRASH = (
    "panicked at",
    "RUST_BACKTRACE",
    "stack overflow",
    "overflowed its stack",
)

MODE = {
    "run-pass": ("run", 0), "run-fail": ("run", 1),
    "check-pass": ("check", 0), "check-fail": ("check", 1),
    "test-pass": ("test", 0), "test-fail": ("test", 1),
}

DIRECTIVE = re.compile(r"^//@\s*([a-z-]+)\s*:\s*(.*?)\s*$", re.M)
INLINE = re.compile(r"//=[>^]\s*(?:error|warning|note|ERROR|WARNING|NOTE)?\s*(.+?)\s*$", re.M)
# Recognized directives. Any other `//@` directive is rejected as unknown.
KNOWN = ("expect", "stdout", "stderr", "stdin", "exit-code", "ignore")

HEAD = ("# Доказанные пробы: прошли прогон, и книга вправе их печатать."
        + chr(10)
        + "# Пишет только python tools/probes.py --bless, и только прошедшее."
        + chr(10)
        + "# Список растёт: имя уходит отсюда лишь вместе с самой пробой."
        + chr(10) + chr(10))

QUOTED = re.compile(r'^(?:(contains|not-contains)\s+)?"(.*)"$')
STRING = re.compile(r'^"(.*)"$')


def unescape(text):
    """Unescape directive string literals.

    Strings are escaped like source literals: an expected stdout of "B\\nA"
    must match a real newline rather than two characters.
    """
    escapes = {'"': '"', 'n': LF, 'r': CR, 't': '\t', BS: BS}
    out = []
    i = 0
    while i < len(text):
        c = text[i]
        i += 1
        if c == BS and i < len(text) and text[i] in escapes:
            c = escapes[text[i]]
            i += 1
        out.append(c)
    return "".join(out)


def read(path):
    return io.open(path, "rb").read().decode("utf-8", errors="replace")


def directives(text):
    """Return `(spec, inline_expectations)`.

    Normalize line endings before parsing so CR-only files are not treated as
    a single line (`$` under `re.M` recognizes LF but not CR).
    """
    text = text.replace(CR + LF, LF).replace(CR, LF)
    spec = {"stdout": [], "stderr": [], "unknown": [], "bad": []}
    for key, value in DIRECTIVE.findall(text):
        if key not in KNOWN:
            spec["unknown"].append(key)
            continue
        if key in ("stdout", "stderr"):
            m = QUOTED.match(value)
            if m:
                spec[key].append(
                    (m.group(1) or "exact", unescape(m.group(2))))
            else:
                spec["bad"].append(
                    "неизвестная форма %s: %s" % (key, value[:40]))
        elif key == "stdin":
            m = STRING.match(value)
            if m:
                spec["stdin"] = unescape(m.group(1))
            else:
                spec["bad"].append(
                    "неизвестная форма stdin: %s" % value[:40])
        elif key == "exit-code":
            spec["exit"] = int(value)
        else:
            spec[key] = value
    return spec, [m.strip() for m in INLINE.findall(text) if m.strip()]


def read_list(path):
    """Read probe names from a list file, one per line; `#` starts a comment."""
    out = set()
    if not os.path.exists(path):
        return out
    for line in io.open(path, encoding="utf-8"):
        line = line.split("#")[0].strip()
        if line:
            out.add(line.replace(BS, "/"))
    return out


def discover(root, ext=".ft"):
    """Discover probe files by three rules:

    1. directly inside the corpus root;
    2. named `main` (entry point of a multi-file probe);
    3. in a subdirectory with no `main` in its ancestor chain up to root,
       so it is not a helper module of another probe.
    """
    main_name = "main" + ext
    out = []
    for cur, dirs, files in os.walk(root):
        dirs[:] = [d for d in sorted(dirs) if not d.startswith(".")]
        for f in sorted(files):
            if not f.endswith(ext):
                continue
            path = os.path.join(cur, f)
            if cur == root or f == main_name:
                out.append(path)
                continue
            d, module_of_probe = cur, False
            while os.path.normpath(d) != os.path.normpath(root):
                if os.path.isfile(os.path.join(d, main_name)):
                    module_of_probe = True
                    break
                parent = os.path.dirname(d)
                if parent == d:
                    break
                d = parent
            if not module_of_probe:
                out.append(path)
    return sorted(out)


# Echoed source line: `12 | ...` and the caret line underneath.
ECHO = re.compile(r"^\s*(\d+\s*\||\|)")


def said_only(text):
    """Output with echoed source lines stripped."""
    kept = [l for l in text.split(LF) if not ECHO.match(l)]
    return LF.join(kept)


def run_one(compiler, path, spec, inline):
    # Unknown directives and expect values fail instead of defaulting to
    # `run-pass`.
    bad = ["директива `%s` прогонщику неизвестна" % k
           for k in spec["unknown"]]
    bad.extend(spec["bad"])
    want = spec.get("expect")
    if want is not None and want not in MODE:
        bad.append("ожидание `%s` прогонщику неизвестно" % want)
    if bad:
        return bad

    mode, want_fail = MODE.get(spec.get("expect", ""), ("run", 0))
    try:
        p = subprocess.run([compiler, mode, path],
                           input=spec.get("stdin", "").encode("utf-8"),
                           capture_output=True, timeout=60)
    except subprocess.TimeoutExpired:
        return ["не уложился в 60 с"]
    except OSError as e:
        return ["не запустился: %s" % e]

    def dec(b):
        return (b or b"").decode("utf-8", errors="replace")

    out, err, code = dec(p.stdout), dec(p.stderr), p.returncode

    # A compiler panic is not a language rejection. Check this first so
    # nothing else trusts output from a crashed compiler.
    fell = [m for m in CRASH if m in out + err]
    if fell:
        bad.append("упал сам компилятор: %s" % fell[0])
        return bad

    # A rejection must produce a language diagnostic. A nonzero exit code
    # alone could come from an unrecognized compiler failure.
    if want_fail and "exit" not in spec and not SAID.search(out + err):
        bad.append("отказ без диагностики языка")
        return bad

    if "exit" in spec:
        if code != spec["exit"]:
            bad.append("код возврата %d, ждали %d" % (code, spec["exit"]))
    elif want_fail and code == 0:
        bad.append("ждали отказ, получили успех")
    elif not want_fail and code != 0:
        bad.append("ждали успех, получили код %d" % code)

    for stream, text in (("stdout", out), ("stderr", err)):
        for kind, fragment in spec[stream]:
            present = fragment in text
            if kind == "exact" and text != fragment:
                shown = fragment[:40].replace(LF, BS + "n").replace(CR, BS + "r")
                bad.append("в %s не совпало «%s»" % (stream, shown))
            if kind == "contains" and not present:
                bad.append("в %s нет «%s»" % (stream, fragment[:40]))
            if kind == "not-contains" and present:
                bad.append("в %s есть «%s», а не должно" % (stream, fragment[:40]))

    # Match inline expectations against diagnostic text only, excluding
    # echoed source lines where `//=>` would otherwise match itself.
    said = said_only(out + err)
    for fragment in inline:
        if fragment not in said:
            bad.append("нет диагностики «%s»" % fragment[:40])

    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--compiler")
    ap.add_argument("--file")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--bless", action="store_true",
                    help="дописать в список доказанных всё, что прошло")
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()

    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    corpus = os.path.join(root, "probes")
    compiler = a.compiler or os.path.join(root, DEFAULT_COMPILER)

    if not os.path.exists(compiler):
        print("компилятор не собран: %s" % compiler, file=sys.stderr)
        print("соберите: cargo build -p fortis",
              file=sys.stderr)
        return 1
    if not os.path.isdir(corpus):
        print("нет корпуса: %s" % corpus, file=sys.stderr)
        return 1

    proven_path = os.path.join(root, PROVEN)
    proven = read_list(proven_path)

    tests = [a.file] if a.file else discover(corpus, ".ft")
    passed = failed = skipped = 0
    failures = []

    here, done, skipped_names = set(), set(), set()
    for path in tests:
        spec, inline = directives(read(path))
        rel = os.path.relpath(path, corpus).replace(chr(92), "/")
        here.add(rel)
        # `ignore` must give a reason. A skipped probe is unproven by
        # definition because the runner never executed it.
        if "ignore" in spec:
            if not spec["ignore"].strip():
                failed += 1
                failures.append((rel, ["`ignore` без названной причины"]))
                continue
            skipped += 1
            skipped_names.add(rel)
            continue
        bad = run_one(compiler, path, spec, inline)
        if bad:
            failed += 1
            failures.append((rel, bad))
        else:
            passed += 1
            done.add(rel)
            if a.verbose:
                print("PASS %s" % rel)

    # Single-file run: nothing to diff against the proven set.
    if a.file:
        for rel, bad in failures:
            print("НЕ ПРОХОДИТ %s" % rel, file=sys.stderr)
            for b in bad:
                print("    %s" % b, file=sys.stderr)
        print("проба %s" % ("не прошла" if failures else "прошла"))
        return 1 if failures else 0

    # Regressed: listed as proven and now failing.
    broke = sorted((rel, bad) for rel, bad in failures if rel in proven)
    # Stale list: passing, not yet listed.
    fresh = sorted(done - proven)
    # Missing probe: listed, file no longer exists.
    gone = sorted(proven - here)

    if a.bless:
        # Only passing probes. Entries whose files no longer exist are
        # dropped; `--bless` never removes an existing probe.
        names = sorted(done | (proven & (here - set(r for r, _ in failures))))
        io.open(proven_path, "w", encoding="utf-8", newline=chr(10)).write(
            HEAD + chr(10).join(names) + chr(10))
        print("доказанных проб: %d" % len(names))
        return 0

    if broke:
        print("СЛОМАЛОСЬ (доказанная проба перестала проходить):",
              file=sys.stderr)
        for rel, bad in broke[:25]:
            print("  %s" % rel, file=sys.stderr)
            for b in bad:
                print("      %s" % b, file=sys.stderr)
        if len(broke) > 25:
            print("  ... ещё %d" % (len(broke) - 25), file=sys.stderr)
    if fresh:
        print("ПРОХОДИТ, А НЕ ДОКАЗАНО (допишите список):", file=sys.stderr)
        for rel in fresh[:25]:
            print("  %s" % rel, file=sys.stderr)
        print("  python tools/probes.py --bless", file=sys.stderr)
    if gone:
        print("В СПИСКЕ ЕСТЬ, А ПРОБЫ НЕТ:", file=sys.stderr)
        for rel in gone[:25]:
            print("  %s" % rel, file=sys.stderr)

    print("корпус: %d доказано, %d не доказано, %d пропущено"
          % (len(done & proven), len(here) - len(done & proven) - skipped,
             skipped))
    return 1 if (a.check and (broke or fresh or gone)) else 0


if __name__ == "__main__":
    sys.exit(main())
