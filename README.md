<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/fortis-logo-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/fortis-logo-light.svg">
    <img alt="Fortis" src="assets/fortis-logo-light.svg" width="320">
  </picture>
</p>

<p align="center">
  <a href="https://discord.gg/gCNUeMjNHj">
    <img alt="Join Fortis on Discord" src="https://img.shields.io/badge/Discord-Join%20Community-5865F2?style=for-the-badge&amp;logo=discord&amp;logoColor=white">
  </a>
  <a href="https://www.reddit.com/r/fortis_language/">
    <img alt="Join r/fortis_language on Reddit" src="https://img.shields.io/badge/Reddit-r%2Ffortis__language-FF4500?style=for-the-badge&amp;logo=reddit&amp;logoColor=white">
  </a>
  <a href="CONTRIBUTING.md">
    <img alt="Contributing Guide and CLA" src="https://img.shields.io/badge/Contributing-Guide%20%26%20CLA-941242?style=for-the-badge">
  </a>
  <a href="COPYRIGHT">
    <img alt="License: MIT or Apache-2.0" src="https://img.shields.io/badge/License-MIT%20%2F%20Apache--2.0-241820?style=for-the-badge">
  </a>
</p>

# Fortis Programming Language (`0.1.29`)

Fortis is a statically typed, compiled programming language built around three core guarantees:

- **Memory safety without GC or lifetime annotations** — compile-time ownership, region inference, and arenas.
- **Zero hidden cost** — explicit allocations, copies, and checked effect contracts (`pure`, `no_alloc`, `stateless`, `idempotent`, `parallel`).
- **Defined behavior** — checked arithmetic, explicit absence (`~T`), and deterministic runtime traps.

## Layout

- `crates/` — compiler workspace (`fortis` CLI, `fortis-lexer`, `fortis-parser`, `fortis-check`, `fortis-lint`, `fortis-interp`, `fortis-graph`, `fortis-llvm`, `fortis-runtime`, `fortis-diagnostics`, `fortis-trap`, `fortis-tree`)
- `std/` — standard library modules written in Fortis (`.ft`)
- `examples/` & `probes/` — example programs and language test corpus
- `bench/` — benchmark suite
- `tools/` & `spec/` — corpus runner (`probes.py`), native parity check (`native.py`), baseline snapshot (`baseline.py`), benchmarks (`bench.py`)
- `formal/` — Lean 4 formal specifications, kernel-checked proofs, and differential checker (`diff-rust`)

## Building & Testing

Requires Rust (edition 2024). Native object and executable builds use LLVM 21.1 command-line tools. Set `FORTIS_LLVM_BIN` if they are outside the usual search paths.

```sh
cargo build --workspace
cargo test --workspace
cargo doc --workspace --no-deps
python tools/probes.py --check
python tools/native.py --check
python tools/baseline.py
sh formal/check.sh
```

## License

Licensed under either of

* Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or <https://www.apache.org/licenses/LICENSE-2.0>)
* MIT license ([LICENSE-MIT](LICENSE-MIT) or <https://opensource.org/licenses/MIT>)

at your option.

See [COPYRIGHT](COPYRIGHT) for summary licensing and copyright details.

## Contribution

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in the work by you, as defined in the Apache-2.0 license, shall be
dual licensed as above, without any additional terms or conditions.

All contributions are also subject to the Fortis Contributor License Agreement
([CLA.md](CLA.md)). See [CONTRIBUTING.md](CONTRIBUTING.md) for details.
