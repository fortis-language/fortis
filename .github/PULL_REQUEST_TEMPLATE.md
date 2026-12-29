Closes #

## What changes and why

## Checks
- [ ] `cargo test --workspace`
- [ ] `python tools/probes.py --check`
- [ ] `python tools/native.py --check` (for compiler, runtime, or `std/` changes)
- [ ] `sh formal/check-drift.sh --diff` (when modifying files listed in `formal/TRACKED.txt`)
- [ ] Added a regression test or probe that fails without this change
- [ ] Updated `CHANGELOG.md` for user-visible changes

## AI assistance (if any)

## Contributor License Agreement
I have read the Fortis CLA (`CLA.md`) and I hereby sign it.
