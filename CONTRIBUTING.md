# Contributing to Fortis

Thank you for your interest in contributing to Fortis. This document summarizes
the licensing and legal requirements for submitting changes to
`https://github.com/fortis-language/fortis`.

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
2. Run the relevant checks documented in [README.md](README.md) before opening
   a pull request (for example `cargo test --workspace`,
   `python tools/probes.py --check`, and `python tools/native.py --check` when
   modifying the compiler or standard library).
3. Include a clear description of the change and confirm acceptance of
   [CLA.md](CLA.md).
