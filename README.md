<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/fortis-logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/fortis-logo-light.svg">
    <img alt="Fortis" src="assets/fortis-logo-light.svg" width="320">
  </picture>
</p>

# Fortis Programming Language (`0.1.17`)

Fortis is a statically typed, compiled programming language built around three core guarantees:

- **Memory safety without GC or lifetime annotations** — compile-time ownership, region inference, and arenas.
- **Zero hidden cost** — explicit allocations, copies, and checked effect contracts (`pure`, `no_alloc`, `stateless`, `idempotent`, `parallel`).
- **Defined behavior** — checked arithmetic, explicit absence (`~T`), and deterministic runtime traps.

## Layout

- `crates/` — compiler workspace (`fortis` CLI, `fortis-lexer`, `fortis-parser`, `fortis-check`, `fortis-lint`, `fortis-interp`, `fortis-graph`, `fortis-codegen`, `fortis-runtime`, `fortis-diagnostics`, `fortis-trap`, `fortis-tree`)
- `std/` — standard library modules written in Fortis (`.ft`)
- `examples/` & `probes/` — example programs and language test corpus
- `bench/` — benchmark suite
- `tools/` & `spec/` — corpus runner (`probes.py`), native parity check (`native.py`), baseline snapshot (`baseline.py`), benchmarks (`bench.py`)
- `formal/` — Lean 4 formal specifications, kernel-checked proofs, and differential checker (`diff-rust`)

## Building & Testing

Requires Rust (edition 2024) and LLVM 21.1 (`LLVM_SYS_211_PREFIX`).

```sh
cargo build --workspace
cargo test --workspace
cargo doc --workspace --no-deps
python tools/probes.py --check
python tools/native.py --check
python tools/baseline.py
sh formal/check.sh
```
