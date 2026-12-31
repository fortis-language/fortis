#!/bin/sh
set -eu

formal=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)

usage() {
    printf 'usage: %s [--verify-file] <file.ft> | --corpus | --emit-cert [--include-imports] <file.ft> <out.lean> | --prove-contracts <file.ft> <out.lean>\n' "$0" >&2
    exit 2
}

case ${1-} in
    --emit-cert)
        if [ "${2-}" = --include-imports ]; then
            [ "$#" -eq 4 ] || usage
            input=$3 out=$4
        else
            [ "$#" -eq 3 ] || usage
            input=$2 out=$3
        fi
        ;;
    --prove-contracts)
        [ "$#" -eq 3 ] || usage
        input=$2 out=$3
        ;;
    --corpus)
        [ "$#" -eq 1 ] || usage
        set -- --verify-corpus "$formal/../probes" "$formal/../examples"
        ;;
    --verify-file)
        [ "$#" -eq 2 ] || usage
        ;;
    *.ft)
        [ "$#" -eq 1 ] || usage
        set -- --verify-file "$1"
        ;;
    *) usage ;;
esac

if ! command -v lake >/dev/null 2>&1; then
    export PATH="$HOME/.elan/bin:$PATH"
fi

# Prevent the Elan proxy from downloading a missing toolchain.
if ! lake_path=$(command -v lake); then
    printf 'lake not found in PATH or %s/.elan/bin; install Lean 4 with Elan first\n' "$HOME" >&2
    exit 1
fi
if elan_path=$(command -v elan) && [ "$(dirname "$lake_path")" = "$(dirname "$elan_path")" ]; then
    ELAN_TOOLCHAIN=$(tr -d '\r\n' < "$formal/lean-toolchain")
    if ! elan toolchain list | awk -v required="$ELAN_TOOLCHAIN" \
        '$1 == required { found = 1 } END { exit !found }'; then
        printf 'Lean toolchain %s must already be installed for offline verification\n' "$ELAN_TOOLCHAIN" >&2
        exit 1
    fi
    export ELAN_TOOLCHAIN
fi

# This package has no external Lean dependencies. Build its imports locally.
(cd "$formal" && lake --no-cache build Formal.Diff)
if [ "$1" = --prove-contracts ]; then
    (cd "$formal" && lake --no-cache build Formal)
    case $out in
        /* | [A-Za-z]:/* | [A-Za-z]:\\*) out_abs=$out ;;
        *) out_abs=$PWD/$out ;;
    esac
    vc_summary=$(cargo run --quiet --manifest-path "$formal/diff-rust/Cargo.toml" -- "$@")
    printf '%s\n' "$vc_summary"
    lake --no-cache --dir "$formal" env lean "$out_abs"
    case $vc_summary in
        *"contracts-vc (complete-entry):"*)
            printf 'ok: entry-file user contracts proof %s -> %s (verified by Lean 4 kernel)\n' "$input" "$out"
            ;;
        *"contracts-vc (complete-program):"*)
            printf 'ok: whole-program user contracts proof %s -> %s (verified by Lean 4 kernel)\n' "$input" "$out"
            ;;
        *)
            printf 'ok: partial user contracts proof %s -> %s (verified by Lean 4 kernel; uncovered calls remain)\n' "$input" "$out"
            ;;
    esac
    exit 0
fi
if [ "$1" = --emit-cert ]; then
    (cd "$formal" && lake --no-cache build Formal)
    case $out in
        /* | [A-Za-z]:/* | [A-Za-z]:\\*) out_abs=$out ;;
        *) out_abs=$PWD/$out ;;
    esac
    cert_summary=$(cargo run --quiet --manifest-path "$formal/diff-rust/Cargo.toml" -- \
        "$@" --lean-exe lake --no-cache --dir "$formal" env lean --run "$formal/Formal/Diff.lean")
    printf '%s\n' "$cert_summary"
    lake --no-cache --dir "$formal" env lean "$out_abs"
    case $cert_summary in
        *"certificate (complete-entry):"*)
            printf 'ok: entry-file certificate %s -> %s (verified by Lean 4 kernel)\n' "$input" "$out"
            ;;
        *"certificate (complete-program):"*)
            printf 'ok: whole-program certificate %s -> %s (verified by Lean 4 kernel)\n' "$input" "$out"
            ;;
        *)
            printf 'ok: partial certificate %s -> %s (verified by Lean 4 kernel; uncovered bodies remain)\n' "$input" "$out"
            ;;
    esac
    exit 0
fi
exec cargo run --quiet --manifest-path "$formal/diff-rust/Cargo.toml" -- \
    "$@" --lean-exe lake --no-cache --dir "$formal" env lean --run "$formal/Formal/Diff.lean"
