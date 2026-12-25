#!/bin/sh
set -eu

usage() {
    printf 'Usage: %s [--diff [git-ref] | --help]\n' "$0"
    printf '%s\n' \
        'Check that TRACKED.txt entries exist and that Formal.lean imports every spec and proof.' \
        'With --diff, also report tracked compiler files changed since git-ref (default: HEAD).' \
        'Exit 1 for missing files or imports. Changes to tracked files are reported for review.'
}

show_diff=false
case ${1-} in
    '') [ "$#" -eq 0 ] || { usage >&2; exit 2; } ;;
    --help) [ "$#" -eq 1 ] || { usage >&2; exit 2; }; usage; exit 0 ;;
    --diff) [ "$#" -le 2 ] || { usage >&2; exit 2; }; show_diff=true ;;
    *) usage >&2; exit 2 ;;
esac

formal=$(CDPATH='' cd "$(dirname "$0")" && pwd)
cd "$formal/.."

status=0
if tracked=$(awk '
    { sub(/^[[:space:]]+/, ""); sub(/[[:space:]]+$/, "") }
    length && !/^#/ { print }
' "$formal/TRACKED.txt"); then
    while IFS= read -r path; do
        [ -n "$path" ] || continue
        case /$path/ in
            //* | */../*) ;;
            *) if [ -f "$path" ]; then continue; fi ;;
        esac
        printf 'TRACKED.txt: missing repository file: %s\n' "$path" >&2
        status=1
    done <<EOF
$tracked
EOF
else
    printf 'Cannot read %s/TRACKED.txt\n' "$formal" >&2
    status=1
fi

if imports=$(awk '
    {
        # Strip Lean line comments and nested block comments across lines.
        active = ""
        rest = $0
        while (match(rest, /\/-|-\/|--/)) {
            token = substr(rest, RSTART, RLENGTH)
            if (!depth) {
                if (token == "--") {
                    rest = substr(rest, 1, RSTART - 1)
                    break
                }
                active = active substr(rest, 1, RSTART - 1) " "
            }
            if (token == "/-") depth++
            if (token == "-/" && depth) depth--
            rest = substr(rest, RSTART + RLENGTH)
        }
        if (!depth) active = active rest
        sub(/^[[:space:]]+/, "", active)
        sub(/^public[[:space:]]+/, "", active)
        if (sub(/^import[[:space:]]+/, "", active)) {
            sub(/^all[[:space:]]+/, "", active)
            split(active, words, /[[:space:]]+/)
            print words[1]
        }
    }
' "$formal/Formal.lean"); then
    for file in "$formal"/Formal/Spec/*.lean "$formal"/Formal/Proofs/*.lean; do
        [ -f "$file" ] || continue
        module=${file#"$formal/"}
        module=$(printf '%s\n' "${module%.lean}" | tr '/' '.')
        if ! printf '%s\n' "$imports" | grep -Fxq "$module"; then
            printf 'Formal.lean: missing import %s\n' "$module" >&2
            status=1
        fi
    done
else
    printf 'Cannot read %s/Formal.lean\n' "$formal" >&2
    status=1
fi

if "$show_diff"; then
    ref=${2-HEAD}
    if ! base=$(git rev-parse --verify --end-of-options "$ref^{tree}"); then
        exit 2
    fi
    if ! changed=$(git -c core.quotePath=false diff --name-only --no-renames "$base" --); then
        exit 2
    fi
    printf 'Tracked compiler files changed since %s:\n' "$ref"
    affected=$(printf '%s\n' "$changed" | awk '
        FILENAME != "-" {
            sub(/^[[:space:]]+/, "")
            sub(/[[:space:]]+$/, "")
            if (length && !/^#/) tracked[$0] = 1
            next
        }
        $0 in tracked { print "  " $0 }
    ' "$formal/TRACKED.txt" -) || exit 1
    printf '%s\n' "${affected:-  (none)}"
fi

if [ "$status" -eq 0 ]; then
    printf '%s\n' 'ok: all tracked files exist and all spec and proof modules are imported'
fi
exit "$status"
