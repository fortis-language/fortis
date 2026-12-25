# Formal Verification

Track A models compiler invariants in Lean 4 and differentially checks the model
against the Rust implementation. `--emit-cert` emits a standalone Lean 4
certificate for the supported program fragment. Track B (`--prove-contracts`)
proves `requires` preconditions at call sites. Coverage is printed on the
summary line of each command.

All checks work offline with Lean `v4.37.1` installed and a populated Cargo
cache. There are no Mathlib dependencies. Run all commands from the repository
root:

```sh
sh formal/check.sh
sh formal/check-drift.sh [--diff]
sh formal/verify.sh --corpus
sh formal/verify.sh --emit-cert [--include-imports] <file.ft> <out.lean>
sh formal/verify.sh --prove-contracts <file.ft> <out.lean>
cargo test -p fortis-codegen --test test_machine_layout_lean
```

Square brackets denote optional flags. `--diff` lists changes to tracked
compiler source files in `TRACKED.txt`; review the corresponding Lean model
whenever a tracked file changes.

## Trusted Computing Base

`Formal/Audit.lean` audits transitive dependencies of the specification and
proof modules. `Formal/AuditTrap.lean` verifies that the auditor rejects
forbidden declarations. `sorry`, `admit`, `axiom`, `unsafe`, `partial`,
`extern`, `implemented_by`, and `native_decide` are prohibited in models and
proofs, and `Formal/Spec/` and new proofs require zero `Classical.choice`
dependencies.
