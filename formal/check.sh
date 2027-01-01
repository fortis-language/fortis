#!/bin/sh
set -eu

cd "$(dirname "$0")"

if ! command -v lake >/dev/null 2>&1; then
    export PATH="$HOME/.elan/bin:$PATH"
fi

# Prevent the Elan proxy from downloading a missing toolchain.
if ! lake_path=$(command -v lake); then
    printf 'lake not found in PATH or %s/.elan/bin; install Lean 4 with Elan first\n' "$HOME" >&2
    exit 1
fi
if elan_path=$(command -v elan) && [ "$(dirname "$lake_path")" = "$(dirname "$elan_path")" ]; then
    ELAN_TOOLCHAIN=$(tr -d '\r\n' < lean-toolchain)
    if ! elan toolchain list | awk -v required="$ELAN_TOOLCHAIN" \
        '$1 == required { found = 1 } END { exit !found }'; then
        printf 'Lean toolchain %s must already be installed for offline verification\n' "$ELAN_TOOLCHAIN" >&2
        exit 1
    fi
    export ELAN_TOOLCHAIN
fi

# 0. Model-drift guard: verify TRACKED.txt paths and Formal.lean module imports
sh ./check-drift.sh

# 1. Build Lean .olean libraries (no C toolchain required)
lake --no-cache build Formal Formal.AuditTrap Formal.Diff Formal.Audit

# 2. Independent kernel recheck if bundled leanchecker is available
if command -v leanchecker >/dev/null 2>&1; then
    lake --no-cache env leanchecker Formal
fi

# 3. Positive axiom/modifier audit on explicit target list (+ completeness)
lake --no-cache env lean --run Formal/Audit.lean

# 4. Negative self-test: auditor MUST reject sorry and native_decide
if trap_output=$(lake --no-cache env lean --run Formal/Audit.lean --trap 2>&1); then
    printf '%s\n' "$trap_output" 'formal-audit unexpectedly accepted the traps' >&2
    exit 1
else
    trap_status=$?
fi
printf '%s\n' "$trap_output"
if [ "$trap_status" -ne 1 ] ||
    ! printf '%s\n' "$trap_output" | grep -q '^Formal\.AuditTrap\.trap_sorry: forbidden axiom sorryAx$' ||
    ! printf '%s\n' "$trap_output" | grep -q '^Formal\.AuditTrap\.trap_native: forbidden axiom .*native_decide' ||
    ! printf '%s\n' "$trap_output" | grep -q '^Formal\.AuditTrap\.trap_impl: implemented_by attribute on Formal\.AuditTrap\.trap_impl'; then
    printf '%s\n' 'formal-audit failed without rejecting all three traps' >&2
    exit 1
fi

# 5. Differential check: Rust public API (fortis-check, fortis-graph) vs Lean model
cargo run --manifest-path diff-rust/Cargo.toml -- \
    --lean-exe lake --no-cache env lean --run Formal/Diff.lean
