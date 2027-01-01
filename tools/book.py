#!/usr/bin/env python3
"""Check the examples of Fortis Book against the compiler.

The book is a separate repository, fortis-language/fortis-book. By default it
is expected next to this one; `--book` names another checkout.

Three properties are checked in the English and Russian editions:

  * every example compiles, runs, or is rejected as the page says;
  * every documented diagnostic code is known to `fortis --explain`;
  * both editions list the same pages and the same codes.

`--file` checks the examples of the named pages only. Its paths are relative
to the book.

Usage:  python tools/book.py [--book PATH] [--compiler PATH] [--lang en|ru]
        python tools/book.py --file en/src/types/index.md
"""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from typing import Dict, List, Optional, Tuple


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_BOOK = ROOT.parent / "fortis-book"
DEFAULT_COMPILER = ROOT / "target/debug" / ("fortis.exe" if os.name == "nt" else "fortis")
EDITIONS = ("en", "ru")
ENTRY = "example.ft"
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
LINK = re.compile(r"\[[^\]]*\]\(([^)]+)\)")
CODE_HEADING = re.compile(
    r"^###\s+([EWIR]\d{4})\b[^\w]*([A-Za-z_][A-Za-z0-9_]*)\s*$"
)
CODE_FILES = ("errors.md", "warnings.md", "internal.md", "reasons.md", "retired.md")
DIAGNOSTIC = re.compile(r"(?:error|warning)\[([EWI]\d{4})\]")


@dataclass
class Block:
    info: str
    line: int
    end_line: int
    content: str


@dataclass
class Problem:
    edition: str
    path: str
    line: int
    message: str


def parse_info(info: str) -> Tuple[str, Dict[str, str]]:
    parts = [part.strip() for part in info.split(",") if part.strip()]
    if not parts:
        return "", {}
    attrs: Dict[str, str] = {}
    for part in parts[1:]:
        key, sep, value = part.partition("=")
        attrs[key] = value if sep else ""
    return parts[0], attrs


def parse_blocks(path: Path) -> Tuple[List[Block], List[Tuple[int, str]]]:
    lines = path.read_text(encoding="utf-8").splitlines()
    blocks: List[Block] = []
    errors: List[Tuple[int, str]] = []
    index = 0
    while index < len(lines):
        match = FENCE.match(lines[index])
        if not match:
            index += 1
            continue
        fence = match.group(1)
        info = match.group(2).strip()
        start = index + 1
        closing = re.compile(
            "^ {0,3}" + re.escape(fence[0]) + "{" + str(len(fence)) + r",}\s*$"
        )
        index += 1
        body: List[str] = []
        while index < len(lines) and not closing.match(lines[index]):
            body.append(lines[index])
            index += 1
        if index >= len(lines):
            errors.append((start, "unclosed code fence"))
        content = "\n".join(body) + ("\n" if body else "")
        blocks.append(Block(info=info, line=start, end_line=index + 1, content=content))
        index += 1
    return blocks, errors


def summary_entries(book: Path, edition: str) -> List[Tuple[int, str]]:
    path = book / edition / "src" / "SUMMARY.md"
    entries: List[Tuple[int, str]] = []
    if not path.is_file():
        return entries
    for line in path.read_text(encoding="utf-8").splitlines():
        match = LINK.search(line)
        if match:
            entries.append((len(line) - len(line.lstrip(" ")), match.group(1)))
    return entries


def check_contents(book: Path) -> Optional[str]:
    en_entries = summary_entries(book, "en")
    ru_entries = summary_entries(book, "ru")
    for position in range(max(len(en_entries), len(ru_entries))):
        en_item = en_entries[position] if position < len(en_entries) else None
        ru_item = ru_entries[position] if position < len(ru_entries) else None
        if en_item != ru_item:
            return f"SUMMARY.md differs at entry {position + 1}: en={en_item!r} ru={ru_item!r}"
    return None


def collect_codes(
    book: Path, editions: List[str]
) -> Dict[str, Dict[str, List[Tuple[str, str, int]]]]:
    data: Dict[str, Dict[str, List[Tuple[str, str, int]]]] = {}
    for edition in editions:
        data[edition] = {}
        for filename in CODE_FILES:
            path = book / edition / "src" / "codes" / filename
            entries: List[Tuple[str, str, int]] = []
            if path.is_file():
                for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
                    match = CODE_HEADING.match(line)
                    if match:
                        entries.append((match.group(1), match.group(2), lineno))
            data[edition][filename] = entries
    return data


def explain_code(fortis: Path, code: str, cache: Dict[str, Tuple[int, str]]) -> Tuple[int, str]:
    if code not in cache:
        try:
            result = subprocess.run(
                [str(fortis), "--explain", code],
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=15,
            )
            output = result.stdout.decode("utf-8", "replace").strip()
            cache[code] = (result.returncode, output)
        except (OSError, subprocess.TimeoutExpired) as exc:
            cache[code] = (1, f"failed to run fortis --explain {code}: {exc}")
    return cache[code]


def check_codes(
    book: Path, editions: List[str], fortis: Path
) -> Tuple[List[Problem], Dict[str, Dict[str, int]], List[Tuple[str, str, str, str]]]:
    data = collect_codes(book, editions)
    problems: List[Problem] = []
    stats: Dict[str, Dict[str, int]] = {
        edition: {"active": 0, "retired": 0, "reasons": 0}
        for edition in editions
    }
    parity_rows: List[Tuple[str, str, str, str]] = []
    cache: Dict[str, Tuple[int, str]] = {}

    if set(EDITIONS).issubset(set(editions)):
        for filename in CODE_FILES:
            en_entries = [(code, name) for code, name, _ in data["en"][filename]]
            ru_entries = [(code, name) for code, name, _ in data["ru"][filename]]
            if en_entries != ru_entries:
                parity_rows.append(
                    (
                        "en/ru",
                        "code parity",
                        "FAIL",
                        f"{filename} headings differ between EN and RU",
                    )
                )
            else:
                parity_rows.append(("en/ru", "code parity", "PASS", f"{filename} matches"))

    for edition in editions:
        active_reasons = {code for code, _, _ in data[edition]["reasons.md"]}
        for filename in CODE_FILES:
            rel = f"{edition}/src/codes/{filename}"
            for code, name, lineno in data[edition][filename]:
                if filename == "reasons.md":
                    stats[edition]["reasons"] += 1
                    continue
                retired = filename == "retired.md"
                if retired:
                    stats[edition]["retired"] += 1
                else:
                    stats[edition]["active"] += 1
                if retired and code.startswith("R"):
                    if code in active_reasons:
                        problems.append(
                            Problem(
                                edition,
                                rel,
                                lineno,
                                f"{code} is documented as both active and retired",
                            )
                        )
                    continue
                returncode, output = explain_code(fortis, code, cache)
                first = output.splitlines()[0] if output else ""
                if returncode != 0:
                    problems.append(
                        Problem(
                            edition,
                            rel,
                            lineno,
                            f"{code}: fortis --explain failed (exit {returncode}): {first}",
                        )
                    )
                elif retired:
                    if not first.startswith(f"{code}: retired"):
                        problems.append(
                            Problem(
                                edition,
                                rel,
                                lineno,
                                f"{code}: expected retired code, got {first!r}",
                            )
                        )
                    elif f"({name})" not in first:
                        problems.append(
                            Problem(
                                edition,
                                rel,
                                lineno,
                                f"{code}: retired name mismatch, got {first!r}",
                            )
                        )
                elif not first.startswith(f"{code}: ") or "retired" in first:
                    problems.append(
                        Problem(
                            edition,
                            rel,
                            lineno,
                            f"{code}: not an active explainable code, got {first!r}",
                        )
                    )
    return problems, stats, parity_rows


def run_fortis(
    fortis: Path,
    args: List[str],
    cwd: Path,
    stdin_text: Optional[str] = None,
    env_extra: Optional[Dict[str, str]] = None,
    timeout: int = 30,
) -> Tuple[Optional[int], str, Optional[str]]:
    env = os.environ.copy()
    for name in ("FORTIS_TRACE", "FORTIS_CHECK_LEAKS"):
        env.pop(name, None)
    if env_extra:
        env.update(env_extra)
    payload = stdin_text.encode("utf-8") if stdin_text is not None else b""
    try:
        result = subprocess.run(
            [str(fortis), *args],
            cwd=str(cwd),
            input=payload,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            env=env,
            timeout=timeout,
        )
        return result.returncode, result.stdout.decode("utf-8", "replace"), None
    except subprocess.TimeoutExpired:
        return None, "", f"timed out after {timeout}s"
    except OSError as exc:
        return None, "", f"could not run fortis: {exc}"


def normalize_output(text: str, tmp: Path) -> str:
    text = text.replace("\r\n", "\n").replace("\r", "\n")
    for form in {str(tmp), str(tmp).replace("\\", "/")}:
        if form:
            text = text.replace(form, "<tmp>")
    return text.rstrip("\n")


def compare_output(expected: str, actual: str, tmp: Path) -> Optional[str]:
    expected_norm = normalize_output(expected, tmp)
    actual_norm = normalize_output(actual, tmp)
    if expected_norm == actual_norm:
        return None
    expected_lines = expected_norm.split("\n")
    actual_lines = actual_norm.split("\n")
    for index in range(max(len(expected_lines), len(actual_lines))):
        expected_line = expected_lines[index] if index < len(expected_lines) else "<missing>"
        actual_line = actual_lines[index] if index < len(actual_lines) else "<missing>"
        if expected_line != actual_line:
            return (
                f"output mismatch at line {index + 1}:\n"
                f"      expected: {expected_line!r}\n"
                f"      actual:   {actual_line!r}"
            )
    return "output mismatch"


def diagnostics_only(text: str) -> str:
    """The messages without the two lines that end every refusal alike."""
    kept = [
        line
        for line in text.split("\n")
        if not line.lstrip().startswith("= note: for more information, try `fortis --explain")
        and not line.startswith("error: could not compile ")
    ]
    return "\n".join(kept).rstrip("\n")


def env_from_attrs(attrs: Dict[str, str]) -> Dict[str, str]:
    extra: Dict[str, str] = {}
    value = attrs.get("env")
    if isinstance(value, str) and "=" in value:
        key, item = value.split("=", 1)
        extra[key] = item
    return extra


def write_fixture(tmp: Path, relpath: str, content: str) -> Optional[str]:
    pure = PurePosixPath(relpath)
    if not relpath or pure.is_absolute() or ":" in relpath:
        return f"unsafe fixture path {relpath!r}"
    if not pure.parts or any(part in ("..", "") for part in pure.parts):
        return f"unsafe fixture path {relpath!r}"
    target = tmp.joinpath(*pure.parts)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(content.encode("utf-8"))
    return None


def adjacent(lines: List[str], previous_end: int, current_start: int) -> bool:
    between = lines[previous_end : current_start - 1]
    return all(not line.strip() for line in between)


def solve_example(
    edition: str,
    rel: str,
    pending: Dict[str, object],
    tmp: Path,
    fortis: Path,
) -> Optional[Problem]:
    block: Block = pending["block"]  # type: ignore[assignment]
    attrs: Dict[str, str] = pending["attrs"]  # type: ignore[assignment]
    stdin_text: Optional[str] = pending["input"]  # type: ignore[assignment]
    expected: Optional[str] = pending["output"]  # type: ignore[assignment]
    entry = tmp / ENTRY
    entry.write_bytes(block.content.encode("utf-8"))
    env_extra = env_from_attrs(attrs)

    if "fail" in attrs:
        if expected is None:
            return Problem(edition, rel, block.line, "fail example needs an output block")
        code = attrs["fail"]
        returncode, output, error = run_fortis(
            fortis, ["check", ENTRY], tmp, stdin_text=stdin_text, env_extra=env_extra
        )
        if error:
            return Problem(edition, rel, block.line, f"fortis check failed to run: {error}")
        if returncode == 0:
            return Problem(
                edition, rel, block.line, f"expected failure with {code}, but fortis check succeeded"
            )
        if not re.search(r"\[" + re.escape(code) + r"\]", output):
            preview = output.strip().splitlines()[0] if output.strip() else "<no output>"
            return Problem(
                edition,
                rel,
                block.line,
                f"expected diagnostic {code}, got: {preview}",
            )
        shown = diagnostics_only(normalize_output(output, tmp))
        diff = compare_output(expected, shown, tmp)
        if diff:
            return Problem(edition, rel, block.line, diff)
        return None

    if "cmd" in attrs:
        if expected is None:
            return Problem(edition, rel, block.line, "cmd example needs an output block")
        tokens = attrs["cmd"].split("+")
        if not tokens or not tokens[0]:
            return Problem(edition, rel, block.line, f"bad cmd attribute {attrs['cmd']!r}")
        if "called from:" in expected and "FORTIS_TRACE" not in env_extra:
            env_extra["FORTIS_TRACE"] = "1"
        returncode, output, error = run_fortis(
            fortis, [*tokens, ENTRY], tmp, stdin_text=stdin_text, env_extra=env_extra
        )
        if error:
            return Problem(edition, rel, block.line, f"fortis {tokens[0]} failed to run: {error}")
        diff = compare_output(expected, output, tmp)
        if diff:
            return Problem(edition, rel, block.line, diff)
        return None

    if set(attrs) - {"env"}:
        unknown = ", ".join(sorted(set(attrs) - {"env"}))
        return Problem(edition, rel, block.line, f"unknown fortis fence attribute(s): {unknown}")

    if expected is not None:
        expected_codes = DIAGNOSTIC.findall(expected)
        if expected_codes:
            returncode, output, error = run_fortis(
                fortis, ["check", ENTRY], tmp, stdin_text=stdin_text, env_extra=env_extra
            )
            if error:
                return Problem(edition, rel, block.line, f"fortis check failed to run: {error}")
            missing = [
                code for code in expected_codes if not re.search(r"\[" + re.escape(code) + r"\]", output)
            ]
            if missing:
                return Problem(
                    edition,
                    rel,
                    block.line,
                    f"expected diagnostic code(s) not emitted: {', '.join(missing)}",
                )
            expected_error = "error[" in expected
            actual_error = "error[" in output
            if expected_error and returncode == 0:
                return Problem(
                    edition, rel, block.line, "expected a compile error, but fortis check succeeded"
                )
            if actual_error and not expected_error:
                return Problem(
                    edition, rel, block.line, "fortis check reported a compile error"
                )
            return None
        if "called from:" in expected and "FORTIS_TRACE" not in env_extra:
            env_extra["FORTIS_TRACE"] = "1"
        returncode, output, error = run_fortis(
            fortis, ["run", ENTRY], tmp, stdin_text=stdin_text, env_extra=env_extra
        )
        if error:
            return Problem(edition, rel, block.line, f"fortis run failed to run: {error}")
        diff = compare_output(expected, output, tmp)
        if diff:
            return Problem(edition, rel, block.line, diff)
        return None

    returncode, output, error = run_fortis(
        fortis, ["check", ENTRY], tmp, stdin_text=stdin_text, env_extra=env_extra
    )
    if error:
        return Problem(edition, rel, block.line, f"fortis check failed to run: {error}")
    if returncode != 0:
        preview = output.strip().splitlines()[0] if output.strip() else "<no output>"
        return Problem(
            edition, rel, block.line, f"fortis check failed (exit {returncode}): {preview}"
        )
    return None


def verify_page(
    edition: str,
    rel: str,
    path: Path,
    fortis: Path,
) -> Tuple[List[Problem], Dict[str, int]]:
    blocks, parse_errors = parse_blocks(path)
    lines = path.read_text(encoding="utf-8").splitlines()
    problems: List[Problem] = [
        Problem(edition, rel, line, message) for line, message in parse_errors
    ]
    stats = {"examples": 0, "fixtures": 0}
    with tempfile.TemporaryDirectory(prefix=f"fortis-book-{edition}-") as temp_name:
        tmp = Path(temp_name)
        pending: Optional[Dict[str, object]] = None

        def flush() -> None:
            nonlocal pending
            if pending is None:
                return
            item = pending
            pending = None
            stats["examples"] += 1
            problem = solve_example(edition, rel, item, tmp, fortis)
            if problem:
                problems.append(problem)

        for block in blocks:
            lang, attrs = parse_info(block.info)
            if lang == "fortis":
                flush()
                if "file" in attrs:
                    stats["fixtures"] += 1
                    error = write_fixture(tmp, attrs["file"], block.content)
                    if error:
                        problems.append(Problem(edition, rel, block.line, error))
                    continue
                pending = {
                    "block": block,
                    "attrs": attrs,
                    "input": None,
                    "output": None,
                    "last_end": block.end_line,
                }
                continue
            if block.info in ("input", "output"):
                if pending is not None and (
                    pending["output"] is not None
                    or not adjacent(
                        lines,
                        int(pending["last_end"]),
                        block.line,
                    )
                ):
                    flush()
                if pending is None:
                    problems.append(
                        Problem(
                            edition,
                            rel,
                            block.line,
                            f"{block.info} block without a preceding program",
                        )
                    )
                    continue
                if block.info == "input":
                    if pending["input"] is not None:
                        problems.append(
                            Problem(edition, rel, block.line, "duplicate input block")
                        )
                        continue
                    pending["input"] = block.content
                    pending["last_end"] = block.end_line
                else:
                    pending["output"] = block.content
                    pending["last_end"] = block.end_line
                    flush()
                continue
            flush()
        flush()
    return problems, stats


def verify_snippets(
    book: Path, editions: List[str], files: List[Path], fortis: Path, verbose: bool
) -> Tuple[List[Problem], Dict[str, Dict[str, int]]]:
    problems: List[Problem] = []
    stats: Dict[str, Dict[str, int]] = {
        edition: {"examples": 0, "fixtures": 0} for edition in editions
    }
    for edition in editions:
        src = book / edition / "src"
        pages = [path for path in sorted(files or src.rglob("*.md")) if src in path.parents]
        names = [path.relative_to(book).as_posix() for path in pages]
        # Each page runs in its own temporary directory, so pages are independent.
        with ThreadPoolExecutor(max_workers=max(1, (os.cpu_count() or 2) // 2)) as pool:
            results = list(
                pool.map(lambda rel, path: verify_page(edition, rel, path, fortis), names, pages)
            )
        for rel, (page_problems, page_stats) in zip(names, results):
            stats[edition]["examples"] += page_stats["examples"]
            stats[edition]["fixtures"] += page_stats["fixtures"]
            problems.extend(page_problems)
            if verbose and (page_stats["examples"] or page_stats["fixtures"]):
                print(
                    f"  {rel}: {page_stats['examples']} examples, "
                    f"{page_stats['fixtures']} fixtures, {len(page_problems)} failed"
                )
    return problems, stats


def print_problems(problems: List[Problem], verbose: bool) -> None:
    limit = len(problems) if verbose else 60
    for problem in problems[:limit]:
        print(f"FAIL {problem.path}:{problem.line}: {problem.message}")
    if len(problems) > limit:
        print(f"... and {len(problems) - limit} more failures (use --verbose for all)")


def print_summary(rows: List[Tuple[str, str, str, str]]) -> None:
    header = ("Edition", "Check", "Status", "Details")
    table = [header, *rows]
    widths = [max(len(str(row[index])) for row in table) for index in range(4)]
    line = "  ".join("-" * width for width in widths)
    print("  ".join(header[index].ljust(widths[index]) for index in range(4)))
    print(line)
    for row in rows:
        print("  ".join(str(row[index]).ljust(widths[index]) for index in range(4)))


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--book", type=Path, default=DEFAULT_BOOK)
    parser.add_argument("--compiler", type=Path, default=DEFAULT_COMPILER)
    parser.add_argument("--lang", choices=EDITIONS)
    parser.add_argument("--file", action="append", default=[], metavar="PAGE")
    parser.add_argument("-v", "--verbose", action="store_true")
    args = parser.parse_args()

    book = args.book.resolve()
    fortis = args.compiler.resolve()
    editions = [args.lang] if args.lang else list(EDITIONS)
    for edition in editions:
        if not (book / edition / "src" / "SUMMARY.md").is_file():
            parser.error(f"no {edition} edition of the book in {book}; pass --book PATH")
    if not fortis.is_file():
        parser.error(f"no compiler at {fortis}; build it or pass --compiler PATH")
    files = [(book / name).resolve() for name in args.file]
    for path in files:
        if not path.is_file() or not any(book / e / "src" in path.parents for e in editions):
            parser.error(f"not a page of the checked editions: {path}")

    rows: List[Tuple[str, str, str, str]] = []
    if not files:
        if not args.lang:
            difference = check_contents(book)
            rows.append(
                (
                    "en/ru",
                    "contents",
                    "FAIL" if difference else "PASS",
                    difference or "identical paths and order",
                )
            )
        code_problems, code_stats, parity_rows = check_codes(book, editions, fortis)
        print_problems(code_problems, args.verbose)
        for edition in editions:
            item = code_stats[edition]
            count = sum(1 for problem in code_problems if problem.edition == edition)
            details = (
                f"{item['active']} active, {item['retired']} retired, "
                f"{item['reasons']} reasons"
            )
            if count:
                details += f"; {count} failed"
            rows.append((edition, "codes", "PASS" if count == 0 else "FAIL", details))
        rows.extend(parity_rows)

    problems, stats = verify_snippets(book, editions, files, fortis, args.verbose)
    print_problems(problems, args.verbose)
    for edition in editions:
        item = stats[edition]
        count = sum(1 for problem in problems if problem.edition == edition)
        details = f"{item['examples']} examples, {item['fixtures']} fixtures"
        if count:
            details += f"; {count} failed"
        rows.append((edition, "examples", "PASS" if count == 0 else "FAIL", details))

    print_summary(rows)
    failed = any(status == "FAIL" for _, _, status, _ in rows)
    print("Overall: " + ("FAIL" if failed else "PASS"))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
