# Contributing to Fortis

This document describes how to build and check the Fortis compiler, and the
licensing requirements for submitting changes.

## Building

- Rust with edition 2024 support.
- LLVM 21.1 command-line tools (`opt`, `llc`). If they are not in `PATH`, set
  `FORTIS_LLVM_BIN` to the directory that contains them.
- A system linker: the Visual Studio C++ tools on Windows, `cc` on Linux.
- Python 3 for the scripts in `tools/`.
- Lean 4 for `formal/` and for one test of `fortis-llvm`. The version is in
  `formal/lean-toolchain`.

```sh
cargo build --workspace
```

The compiler is written to `target/debug/fortis`.

## Checks

Build the workspace first. Run the commands from the repository root.

| Command | What it checks |
|---|---|
| `cargo test --workspace` | Unit and integration tests of the compiler. |
| `python tools/probes.py --check` | Every program in `probes/` is accepted, rejected, or prints what its `//@` header says. |
| `python tools/native.py --check` | Programs built by `fortis build` at `-O0` and `-O3` give the same output and exit code as `fortis run`, and leak no memory. |
| `python tools/baseline.py` | The full output of `check` and `run` for all examples and probes still matches `spec/baseline.txt`. |
| `sh formal/check.sh` | The Lean proofs hold, and the Lean model agrees with the compiler. |

A change to the language or to diagnostics changes the recorded results in
`spec/`. Rewrite them with `--bless` (`probes.py`, `native.py`, `baseline.py`)
and review the difference before committing: every changed line is a change in
behavior.

`python tools/bench.py --paths` measures the programs in `bench/`. Its results
stay in `build/` and are not committed.

## Repository layout

| Path | Contents |
|---|---|
| `crates/fortis` | Command-line tool |
| `crates/fortis-lexer`, `fortis-parser`, `fortis-tree` | Tokens, grammar, syntax tree |
| `crates/fortis-check`, `fortis-lint` | Types, ownership, effects; warnings |
| `crates/fortis-graph` | Control-flow graph and the points where memory is freed |
| `crates/fortis-interp` | Virtual machine behind `fortis run` |
| `crates/fortis-llvm`, `fortis-runtime` | Native code and its runtime library |
| `crates/fortis-diagnostics`, `fortis-trap` | Diagnostic codes, runtime trap codes |
| `std/` | Standard library, written in Fortis |
| `examples/`, `probes/`, `bench/` | Example programs, language tests, benchmarks |
| `spec/` | Recorded results that the checks compare against |
| `install/` | Installation scripts and their tests |
| `formal/` | Lean 4 model of the compiler and its proofs |

## Licensing

The Fortis project is dual licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or
  <https://www.apache.org/licenses/LICENSE-2.0>)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or
  <https://opensource.org/licenses/MIT>)

at your option. See [COPYRIGHT](COPYRIGHT) for a concise summary.

## Contributor License Agreement (CLA)

Before a pull request can be merged, **every contributor** (individual or
corporate/entity) must accept the Fortis Contributor License Agreement
([CLA.md](CLA.md)).

In summary, the CLA confirms that:

- You have the right to submit the contribution (including employer permission
  where applicable).
- You grant the Project a perpetual, worldwide, non-exclusive, royalty-free,
  **irrevocable** copyright license (with rights to sublicense and relicense)
  and a corresponding patent license (with patent retaliation).
- You provide your contribution **"AS IS"**, with no obligation of ongoing
  support.

When opening a pull request, follow the CLA acceptance instructions in
[CLA.md](CLA.md#9-how-to-accept-this-agreement).

## Inbound Contributions (Apache-2.0 Section 5)

In accordance with Section 5 of the Apache License, Version 2.0, unless you
explicitly state otherwise, any contribution intentionally submitted for
inclusion in the work by you, as defined in the Apache-2.0 license, shall be
dual licensed as `MIT OR Apache-2.0` (and governed by [CLA.md](CLA.md)),
without any additional terms or conditions.

If your submission includes third-party code, specifications, or assets that
are not your original creation, clearly identify the source, copyright holder,
and license in your pull request description before merging.

## Submitting Pull Requests

1. Keep line endings as LF and files encoded in UTF-8.
2. Run the [checks](#checks) that the change affects: `cargo test --workspace`
   and `python tools/probes.py --check` always, `python tools/native.py --check`
   when modifying the compiler, the runtime, or the standard library.
3. Include a clear description of the change and confirm acceptance of
   [CLA.md](CLA.md).
