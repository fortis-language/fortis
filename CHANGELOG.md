# Changelog

## Unreleased — 0.1.31

### Fixed

- fix(maps): `m[k] op= v` and `m[k]::field = v` on a `Map` or `TreeMap`
  only read the key. Before, a built program freed a `string` or `List`
  key during the assignment, and a field assignment reported `E5001` when
  the key was used again. Both forms change an existing entry, so they do
  not need `alloc` and have no `growth` line in `fortis cost`. If the right
  side removes the key, the write stops with `R1005`; before, it put the key
  back.
- fix(decimal): dividing `decimal` values stops with `R1001` only when the
  rounded quotient does not fit. Before, chained divisions such as
  `10d / 3d / 3d / 3d` stopped although the result fits. The scale and
  rounding of the result have not changed.
- fix(match): a `match` without a value can be a whole arm of another
  `match`, or the last expression of an arm block. Such programs passed
  `check` and then failed with `I1001` or `I1004`.
- fix(chains): `.when` on a `Ref<T>` or `MutRef<T>` whose `T` is not optional
  is `E5015` with a hint; before, it was the internal error `I1004`.
- fix(chains): `.when` on a `Ref<~T>` or `MutRef<~T>` keeps a present value in
  a built program. Before, the chain continued as if the value were absent.
- fix(diagnostics): `E4006` lists an unnamed fault as `~` in `missing
  faults:`; before, the list could be empty. Hints show the index of a place,
  as in `parts[i].copy()`, in place of `parts[…].copy()`.
- fix(reports): `fortis live` and `fortis free` treat a name as needed only
  until its value is replaced. Before, a block that assigned a name and then
  returned it, or branched on it, was shown as needing the old value, and
  `fortis free` listed releases on paths where the name had no value.

## 2027/01/02 — 0.1.30

### Added / Changed

- feat(install): install and update Fortis from released archives with
  `install/install.sh` (Linux x86-64) and `install/install.ps1` (Windows
  x86-64), and add `fortis update [X.Y.Z]`. The scripts place the
  compiler, runtime archive and LLVM tools in `~/.fortis`, verify the
  SHA-256 checksum, replace files with rollback, and add
  `~/.fortis/bin` to `PATH`; `fortis update` runs the current install
  script and accepts an optional exact version.
- feat(faults): allow `struct` and `enum` fields of type `Ref<T>`; such
  types may be named faults in function and method results, local
  declarations, and fault arms. A view stored in a fault tracks the
  places it looks into through constructors, calls, field reads, copies,
  widening, and rethrows. Changing a live source reports `E5020`. The
  new `E5030` reports a view that cannot stay valid: a fault leaving with
  a view of a local or by-value value, a carrier stored in a wider scope,
  a rollback or `~{ ... }` change that destroys a viewed place, or a view
  with no known source.
- feat(types): only an `entity` may hold itself. A `struct` or `enum` that
  reaches itself through `~T`, `T ~ E`, another type, or a generic argument
  is `E4036`; before, the compiler kept such a field in a heap block that
  the source did not show. Declare the type as `entity`, or put the nested
  part into one: its only allocation is the visible construction. `E5029`
  is retired, and editing the parts of such a value through `MutRef` or
  `match` now works.
- feat(types): a generic type that holds itself with a growing argument, as
  in `entity N<T> { next as ~N<List<T>>; }`, is `E4043`. It used to pass
  `check` and hang the native build.
- feat(pointers): pointers to a type without size cannot be compared
  (`E4019`), also through a type parameter: different values of such a type
  may share one address.
- feat(faults): a constructor of a `struct`, `entity`, or `cell` may name
  its faults, `make(...) as State ~ Fault`. The caller of `Name(...)` or
  `create Name(...)` handles them as the faults of a function; before, the
  constructor could only refuse with an unnamed `~State`.
- feat(generics): a value of a type parameter declared `copyable` has
  `copy()`, so `return [value.copy(), value];` needs no list in between.
  The copy is always the flat one, even when the substituted type has its
  own method `copy`. Without `copyable` the call is `E5016`.
- feat(formal): extend the moves specification and proofs with carrier
  projection, rollback overlap, and fault-view root eligibility, and add
  differential checks for them.
- fix(codegen): a string literal passed as `Ref<string>` now uses a static
  address cell instead of a stack slot, so a fault returned with a view
  of the literal stays valid after the call returns.
- fix(ownership): temporary lifetime and free plans, and the ownership
  verifier, follow view fields through constructed values and calls.

### Fixed

- fix(check): a list or map given away before a `?` exit and assigned
  again before `push~`/`put~` is no longer rejected with `E5001`. The
  exit precedes the rollback, so nothing on it needs the old value.
  Regression in 0.1.29 (#40).

#### Memory and rollback

- fix(vm): `find` on a `MutRef<List<T>>` returns the element itself. Writes
  through it used to be lost or stopped the VM.
- fix(codegen): `arena.alloc` copies a `string` or `~string`; machine code
  used to take it from its owner.
- fix(cells): a cell owner written as `(~Cell<C>)` closes its cell.
- fix(assign): `break`, `continue`, `return`, or a fault inside an assigned
  value leaves the old value of the target untouched.
- fix(ownership): a part taken out of an unwrapped value is moved, as in
  `x?::name` and `x.or(y)::name`. Machine code used to copy it, also in a
  `no_alloc` function. After `x.or(y)::name` gives an owning part away, `x`
  and `y` are no longer available (`E5001`).
- fix(codegen): the program stack holds all 120 permitted calls whatever
  their frame size, on Windows and Linux.
- fix(codegen): `sort` in a generic function, a tail after `~?`, `&&`/`||`
  with a fallible right side, and a recursive field behind two wrappers no
  longer break the native build.
- fix(atomic): an `atomic` handler no longer copies the state of its cell
  on entry. A fault undoes only what the handler says how to undo, so a
  call costs what its body shows, and the `snapshot` place is gone from
  `fortis cost`.
- fix(atomic): `sort`, a write through `find`, and `state::x~;` in the first
  block of a transactional `match` need an undo as every other write; a
  caught fault used to leave them changed.
- fix(rollback): what the argument of `push~` or `put~` commits is kept
  when that change is undone, and a compensation declared outside an arena
  runs outside it. A compensation may read the changed list or map through a
  local reference, and may restore `state` in every branch of `if` or
  `match`.
- fix(codegen): a function with `(no_capture)` is copied in machine code, as
  the checker and the VM do. A second use used to find the variable empty,
  which gave a wrong answer or a crash. A variable declared `() as T` owns
  what its type may hold, also when its first value captures nothing.
- fix(codegen,vm): a value is freed at any nesting depth. A long `entity`
  chain, a deep tree of lists or maps, or a function that captures a
  function used to overflow the stack and end the program without a
  message: in machine code from several hundred thousand levels, and for
  captured functions also in `run`. Freeing now uses the same small stack
  for every depth and allocates nothing in machine code.

#### Checks

- fix(check): types shared by many fields, large numbers of enums, and long
  runs of `match` are checked in linear time instead of exponential or
  quadratic time.
- fix(check): a `match` over an enum with hundreds of variants and a long
  chain of functions with contracts are checked in linear time.
- fix(codegen): long functions with many list actions build in a few
  seconds instead of minutes, with the same code. `fortis run` builds
  records without generic parameters several times faster.
- fix(check): a struct that holds itself by value through generic wrappers
  is `E4036`, and such a struct as a map key is `E4005`, instead of an
  internal error, a stack overflow, or a hang.
- fix(check): capabilities apply to concrete types as well as to type
  parameters, in `print`, `==`, patterns, and value searches.
- fix(check): literal types follow generic arguments, struct fields, range
  bounds, range subjects, and the expected type of `[...]` results.
- fix(check): `pure`, `no_alloc`, and the other contract words of a passed
  function are kept when `(E)` is substituted. `no_capture` is not one of
  them: it is checked where the type is written.
- fix(check): constant expressions accept the built-in `.or` of a `~T`, and
  functions that are never called no longer make a constant invalid.
- fix(check): a private field cannot be read through a fault pattern, and a
  private name is refused in a scenario by default.
- fix(cost): `{~}` in a string is an allocation and a flat record copy is
  not. `cost` reports writes, pointer dereferences, nested functions, and
  one allocation per object made through `make`.
- fix(check): a function returned, assigned, or kept as `~(() as T)` or
  `(() as T) ~ E` takes the contract of that type, as does an optional of a
  function with a stricter contract. It used to end in an internal error.

#### Parser

- fix(parser): deeply nested patterns are `E2013` instead of a compiler
  stack overflow.
- fix(lexer): a quoted brace inside a nested string no longer closes the
  outer `{...}` substitution, and a token after an invalid symbol is
  reported at its own place.
- fix(parser): struct literals and blocks are allowed inside `match` arms
  within an `if`, `while`, or `for` header.

#### Input, output, and traps

- fix(runtime): write, read, out-of-memory, and closed-stream failures are
  `I1003` with exit code 101 in the VM and in machine code, and the bytes
  are the same on Windows and Linux.
- fix(runtime): `print` with substitutions, `print` of a float, and printing
  a list of strings no longer allocate memory.
- fix(trap): call traces of machine code match the VM at every optimization
  level; an index trap shows the original `u64` or `i128` index; an `f32`
  literal is rounded once.
- fix(print): each part of an interpolated string shows the value at its own
  turn: `"{c} {c.pop().or(0)}"` prints the list before the `pop`. Such a
  string allocates for the early text, so it is not allowed in a `no_alloc`
  function. Where a list or map is an operand, as in
  `c == [c.pop().or(0)]`, changing it later in the expression is `E5020`.
- fix(codegen): a write behind a map key, as in `m[1][2] = 8`, builds, and an
  absent key stops it with `R1005` as in `fortis run`.
- fix(trap): the place in a trap message keeps its opening bracket, as
  in `KeyNotFound: (*r)[4]`.
- fix(codegen,vm): `==`, `!=`, a search by value, `print`, and interpolation
  take a value nested up to 100 000 levels; one more stops the program with
  `R1003` at the operation, in `run` and in machine code alike. A level is an
  entity, a list, or a map that is entered; structs, enums, and optionals add
  none. Parts are compared from left to right, so an earlier difference is
  found however deep the rest is. Such values used to overflow the stack and
  end the program without a message.
- fix(check): a function of a used module that takes the name of a builtin,
  such as `public print()`, is refused with `E3006`. It used to be dropped
  without a message.

#### Tools

- fix(explain): every example that `fortis --explain` prints is a complete
  program that gives its code, and texts that differed from the compiler are
  corrected.
- fix(cli): a relative input path under `std` is read from disk, and module
  names must match file names exactly on every system.
- fix(cli): `build` and `object` refuse an output path that is an input,
  replace the output atomically, remove temporary directories on
  interruption, and refuse unknown `FORTIS_OPT` values.
- fix(llvm): all LLVM tools come from one directory and must be 21.1
  (`E0006`); `FORTIS_LLVM_BIN` is exclusive. `opt` no longer verifies the
  module after every pass.
- fix(lint): `forbid` cannot be lowered later; `W1002`, `W1003`, `W2002`,
  and `W3004` no longer report used or unreachable code.
- fix(cli): `graph`, `live`, `free`, and `regions` cover nested and anonymous
  functions; `layout` shows generic declarations and cell fields; usage
  errors honor `--format json`.
- feat(formal): the models cover named faults, fallible layout, `atomic`
  outcomes, ordered rollback, action chains, constant patterns, and writes
  through `*mut` and `MutSpan`.

### Breaking changes

1. `push` into the list a `for` loop walks is `E5020`, as `pop`
   and `sort` already were. The program always stopped with `R1010` before.
2. Changing a place read by a chained comparison inside that comparison, and
   reading the sorted list in its own sort key, are `E5020`.
3. A name in an `invariant` cannot be moved later in the scenario (`E5001`).
4. A view that leaves an arena through `?`, a reference, or a pointer is
   `E5003`.
5. A typed pattern that hides an outer name needs `shadow`; a `match` arm
   covered by an earlier range is unreachable; the key type of a `Map` in an
   enum payload is checked.
6. A `scenario` sees only `public` names of its own file (`E8003`), also
   when a declaration carries no visibility word.
7. An `enum` without variants and a variant with empty parentheses are
   refused.
8. In an `atomic` handler that may answer a fault, a change of `state`
   that a fault may still follow is `E6007` unless it is undone by `push~`,
   `put~`, or a `~{ ... }` that writes the same place. Check first and
   write last, or add the undo. A call that may write `state` is refused in
   the same position.

## 2026/12/30 — 0.1.29

### Added / Changed

- feat(match): add transactional `match { ... } { ... }`. The first block
  has its own rollback frame, its tail and `?` exits form the subject
  `T ~ Δ`, and its arms receive the shared fault channel. Local exits
  `~?;` and `~E { ... }?;` target the nearest body. A block that never
  succeeds needs no success arm, and one with no faults reports `E4007`.
- feat(rollback): support nested rollback frames with per-frame slots
  initialized on entry to each block. `push~` arms a shared saved length
  once for every enclosing tracking frame, `~{ ... }` runs in strict LIFO
  order, and a function fault unwinds every active frame. Successful
  `return`, `break`, and `continue` that cross a possibly armed local
  frame report `E5023`; checks inside `~{ ... }` follow the nearest body.
- feat(atomic): in an `atomic` handler, the first block of a local
  `match` may change `state` through `push~/put~` or through a direct
  write immediately followed by a `~{ ... }` restoring the same place.
  Other writes, calls that may write `state`, and `emit` inside that
  block report `E6007`; writes and `emit` in its branches and writes in
  its compensation remain allowed.
- feat(cells): `ask()` carries the handler's full `T ~ Δ` answer; `post`
  and `emit` reject fallible handlers with `E6010` because an
  asynchronous message cannot return a fault to its caller.
- fix(cells): `~{ ... }` at the top level of a cell handler is accepted,
  and a reversible change in one handler no longer leaks into the next
  handler's `E5024` checks.
- fix(undo): a normal write before `push~`/`put~` in the same loop body
  is now rejected with `E5024` on every iteration, not only after the
  textual reversible change.
- fix(lexer): restrict identifiers to ASCII `[A-Za-z_][A-Za-z0-9_]*` and
  reject non-ASCII letters and symbols in identifier names with `E1004`.
  UTF-8 remains supported in comments, string literals, and character
  literals, and `_` wildcards remain unchanged.
- fix(mir): `leave~` uses the local frame's subject type, and cell
  ownership is merged across both local dispatch paths.
- feat(formal): extend `Rollback.lean` with local frames, shared cut
  slots, epoch rollback, and whole-stack unwinding, and add an `RB FRAMES`
  differential scenario set that executes generated Fortis programs.

### Breaking changes

1. `E5024` now rejects a non-reversible write inside a loop whose body
   also contains `push~`/`put~` later in the same loop, because a later
   iteration can reach the write after an earlier iteration armed the
   rollback. Make the write undoable as well, or move it before the first
   undoable change or outside the loop.
2. Identifiers are now restricted to ASCII `[A-Za-z_][A-Za-z0-9_]*`.
   Non-ASCII Unicode letters and mathematical or scientific symbols in
   variable, function, type, field, or module names now fail at lexing
   with `E1004`. Rename non-ASCII identifiers to ASCII; comments, string
   literals, character literals, and `_` patterns are unaffected.

## 2026/12/30 — 0.1.28

### Added / Changed

- feat(faults): declare named and unnamed faults in function results,
  for example `int ~ Stock | Closed | ~`. A function can also succeed
  without a value by returning `() ~ Stock`.
- feat(try): use postfix `?` to continue with the success value or leave
  with the original fault. Member access, method calls, and indexing can
  follow it. Use `? ~E` to replace a fault, and interpolate `{~}` while
  computing the replacement to read the original cause.
- feat(try): use `e?;` for a fallible operation that succeeds with `()`,
  `e?~;` to discard a success value, and `~?;` to leave with an unnamed
  rejection. A fault exit runs the function's armed rollbacks.
- feat(match): match successful unit values with `() =>` and handle named
  or unnamed faults in fault arms.
- fix(codegen): `?` and `.or_return()` now park the whole optional once,
  extract the success payload into its own binding, and build the failure
  value before the rollback ladder, carrying it through the ladder in its
  own binding. This fixes wrong values and use-after-free or double-free
  crashes in native code when an optional value was passed through `?` or
  `.or_return()` and a rollback changed its base place.

### Breaking changes

1. `value?.field` now means `(value?).field`: an absent value can leave
   the enclosing function. To keep recovery local, use `match` or an
   appropriate recovery step. Check assignments that stored the lifted
   result, since a fallible function can still compile after this change.
2. Retired diagnostics E2007 and E2014. A method can follow a successful
   `?` as in `value?.method()`.
3. Using a value after `?` or `.or_return()` consumed its success payload
   now reports `E5001`, including through a field or an index. Reading an
   owning success or fault payload through `Ref` or `MutRef` with `?` or
   `.or_return()` reports `E5015`. A rollback that reads a value already
   gone before it reports `E5022`, including after `?`, `.or_return()`, or
   `.or(...)`.

## 2026/12/29 — 0.1.27

### Added / Changed

- feat(contracts): move `requires` and `ensures` clauses into the contract
  section between the signature and `{` (C2): `requires condition` and
  `ensures condition` (or `ensures match ... { ... }`). A function may carry
  several clauses of either kind. `requires` no longer requires the result
  to be `~T`; a false condition stops the program with `R1020` before the
  body runs. Old spellings `(requires(...))`, `(ensures)`, and in-body
  `ensures ...;` report `E2015` with a rewrite hint; clauses in the wrong
  place report `E6024`; clauses or a result name on `main`, `test`, or
  `scenario` report `E3008`. `requires` and `ensures` remain contextual
  words and ordinary identifiers elsewhere.
- feat(contracts): support `||` in `ensures`, desugared to `!(!a && !b)`
  with `!!` collapsed so flat chains stay a single conjunction. Parse
  `within` at comparison precedence, tighter than `&&` and `||`, instead
  of only after a whole condition.
- feat(language): add `return ~;` for an explicit absence in a `~T`
  function. The returned `~` carries the `R1012 Rejected: return ~` cause,
  works inside `~{ ... }` rollbacks, with `ensures`, and under `no_alloc`;
  a non-optional result reports `E4001`, and a missing result type reports
  `E4029`.
- feat(mir): add `Op::Require` as a first-class guard. Move
  `Reason::ContractUnmet` (`R1020`) from `Cause` to `Trap`: an unmet
  condition exits with status `101` and prints `requires ... at <callee>`
  in English. Diagnostics and `FORTIS_TRACE=1` traces match across the
  MIR-VM, `-O0`, and `-O3`.
- feat(effects): `requires` now adds an unconditional `panic` effect, so
  any function with a condition must declare `panic` (`E6001` otherwise).
  Retire `E6017`; `E6018` now reports that the call would stop the program.
- feat(facts): R3 imports entry facts from `requires` into the function
  body without re-learning them after calls and excludes float comparisons
  from learning. Constant-false `requires` at a call or in a constant
  initializer reports `E6018`.
- feat(lint): add `W3005` (`unproved_requires_in_atomic`) for direct calls
  inside an `atomic` body whose `requires` condition is not proved. Calls
  through helpers, nested functions, and anonymous functions are not
  reported, preserving the module boundary.
- feat(std): `std/math.ft::clamp`, `clamp_i64`, `clamp_i8`,
  `clamp_decimal`, and `clamp_f64` return `T` instead of `~T` and declare
  `(pure) requires low <= high`. `clamp_f64` returns a `NaN` input
  unchanged; `NaN` bounds fail the condition (`R1020` at run time,
  `E6018` for constants). `std/list.ft::slice_u8` keeps `(alloc)` and
  returns `~List<u8>` with an explicit `return ~;` for invalid ranges.
- feat(generics): apply `<T: printable>` identically to string
  interpolation `"{item}"` and `print(item)`, reporting `E4006` with a
  `<T: printable>` hint when the capability is absent.

### Breaking changes

1. Old contract forms `(requires(...))`, `(ensures)`, and in-body
   `ensures ...;` now fail with `E2015`; `E6017` is retired;
   `requires`/`ensures` on `main`, `test`, or `scenario` fail with `E3008`.
2. `requires` always adds the `panic` effect (`()`/`(alloc)`/`(io)`
   without `panic` now fail `E6001`), and `R1020` is a `Trap` (exit code
   `101`) that cannot be caught as an absence.
3. `std/math.ft::clamp*` return `T` instead of `~T`; `NaN` bounds in
   `clamp_f64` produce `R1020` (`E6018` for constants).
4. `m[k] = v`, non-empty recursive boxed `~T` fields (including defaults),
   `post`, and `emit` require `alloc` (`E6002`/`E6001`).
5. Direct `List.first()`/`last()`/`at(i)` on an owning `List` with
   non-inline elements give `E5028`; use `.ref()` instead.
6. `for` over a field (`state.xs`, `v`) forbids `mut` methods on the owner
   (`E5020`).
7. Moving or returning an element out of `.find[…](…)` (including via
   `.then`, `.when`, `.with`, `match`, `.or_else`, or
   `find.when { … }?.v` with an owning field) moves the source list
   (`E5001` on a later read). `match state.xs.find…`,
   `match (*p).find…`, and escaping parts of `state`/`Ref`/`*p` from a
   giving `.then` now consistently report `E5015`.

### Fixed (soundness & memory safety)

- fix(P0-1): `facts.rs` tracks projections and `.mut_ref()` in
  `addressed`, preventing stale facts after mutation or reset through a
  `MutRef`.
- fix(P0-2, B1, R1): track mutable-handle aliasing across calls, methods,
  closures, and cells; keep `retain = true` on `Index` and string
  interpolation `Str`. Fixes use-after-free crashes (`0xC0000005` /
  `I1003`) while preserving `E5001` on `xs[eat(xs)]`.
- fix(P0-3): detect `MutRef`/`MutPtr` aliasing introduced by `Store`
  bindings.
- fix(P0-4, B2): `.or(...)` preserves both the `loans` and `place` of its
  fallback argument.
- fix(P0-5, B3, B4, R2, P2-3): extend `for`-walk protection across
  `walk.value.loans`, `Ref`/`MutRef`/`*mut` aliases, `entity`/`state`
  fields, and `Map`/`TreeMap.put` at any nested path. Fixes silent memory
  corruption (`1 88 99`).
- fix(P1-1, B5): remove hidden `@ft.text_copy` on owning
  `List.first`/`last`/`at`; rejected by `E5028` and `.with` consumption.
- fix(P1-2, B6a-B6d, R3): account for hidden heap allocations in
  `m[k] = v`, recursive boxed `~T` literals, assignments, defaults,
  `post`, and `emit`; remove hidden `@ft.copy`/`@ft.text_copy` on pointer
  dereference reads (`for x in *p`, `(*p)[0]`, `.any`/`.find`) restoring
  VM==native `R1010`; remove the empty-branch `@fortis_alloc` on
  `return n.next;`.
- fix(P1-3): support `(*p)~;` and `(*q).b~;` reset without leaking owned
  heap values, with `E4039`/`E5005` on invalid places.
- fix(P2-1): unify negative arena budget reporting (`R1006`) across VM and
  native.
- fix(N1, N2, M1, M2, K1, B2/finds()): complete ownership and borrow
  tracking for `.find[…](…)` across `.then`, `.when`, `.with`, `match`,
  and `.or_else`, nested `find`, generic `<T>` and `W<T>`, and scalar
  field extraction (`held(*span)`), with zero hidden copies under
  `no_alloc` (verified on 1,045 chain combinations).

### Formal verification (Lean 4)

- formal: `Spec/Trap.lean` maps `R1020` to `.Trap`.
- formal: `UserContracts.lean` uses a three-state `GuardOutcome`
  (`done | unmet | fault`) and `CallOutcome.unmet`; `observed` and
  `stateAfter` treat `unmet` as a program stop, and the `UC CALL` query
  checks `R1020` against `R1002`.
- formal: `Cells.lean` records `alloc` for `post` and `emit` and proves
  `post_requires_alloc` and `emit_requires_alloc`.
- formal: `Audit.lean` passes for `918 + 71` audited declarations and
  helper theorems, with 0 `sorry` and 0 new axioms.

## 2026/12/28 — 0.1.26

- fix: check `E5023` recursively at every depth inside `~{ ... }`.
  `return` and `.or_return()` are rejected anywhere inside a rollback,
  and `break` or `continue` cannot target an outer loop.
- fix: keep `push~` and `put~` rollback epochs separate across nested
  `~{ ... }` blocks (`Formal/Proofs/Rollback.lean`,
  `rollbackEpochs_observes`). Evaluate `put~` in the order key, value,
  `find~`, `swap~`, so a failing argument leaves no partial change.
- feat: pack `Cause` into 8 bytes with 16/24/24 fields: `code: u16` in
  bits 48–63, `site: u24`, and `received: u24`. A program whose site
  table exceeds 24 bits reports `E9014` (`cause_table_overflow`).
  `Formal/Proofs/Trap.lean` proves the tag shift is lossless.
- fix: count an `atomic` snapshot on a `may_fail && writes` path as an
  `alloc` effect and report `snapshot` in `fortis cost`. Check
  `decimal_comparison` on `Ty::Map(K, V)` against `V` only.
- feat: add `FORTIS_TRACE=1` call traces from `!dbg` metadata
  (`CodeView` and `.pdb` on Windows, `Dwarf Version 4` on Linux),
  compiled with `llc -pick-merged-source-locations`.
  `Backtrace::force_capture()` reports `.ft` and `.lang` callers, and
  the MIR-VM prints matching traces.
- feat: add `TreeMap<K: ordered, V>`, an honest order-statistic B-tree
  (`t = 8`) in `fortis-runtime/src/tree.rs` with 5 new exports (25 in
  total). `Ty::Map(K, V, MapKind)` distinguishes maps and tree maps,
  `Glue::Cmp` orders keys through a total `Decimal::key_cmp`
  (`@ft.dec_key_cmp`, proved `keyCmp_exact` in Lean). The MIR-VM uses a
  sorted `Vec` as its oracle, and `Capabilities.lean` covers both map
  kinds.

## 2026/12/28 — 0.1.25

- feat: round integer and `decimal` conversions exactly once, to nearest
  with ties to even (IEEE-754). This covers `i128.to_f64()`,
  `i128.to_f32()`, integers of up to 64 bits to `f32`, and
  `decimal.to_f64()` / `decimal.to_f32()`. Wide integers use pure LLVM IR
  (`@ft.wide_f64`, `@ft.wide_f32`), with no calls to `__floattidf` or
  `__floattisf` on MSVC or Linux. Decimals use the 19th runtime export,
  `fortis_decimal_to_f64`, which works in a stack buffer, allocates
  nothing, and is safe under `no_alloc`.
- feat: add `Map.remove(k) -> ~V`, which takes the value out of the map
  and allocates nothing (`no_alloc`). It lowers to the MIR operation
  `take~`. A missing key is the absence `R1005` (`KeyNotFound`), and an
  optional value type gives `~(~T)`. Misuse is reported as `E7010`,
  `E5005`, `E5020`, `E5024`, or `E5027`.
- feat: add map loops with two names, `for k, v in view` and
  `for _, v in view`, with no new keywords and no allocations. For scalar
  keys the loop establishes the `WithinMap` fact, so lookups by `k` are
  `[checked: static]`. Nested `for _` loops now work.
- feat: give `Map<K, V>` a hash index (`IndexMap`) behind a 48-byte
  header. It is built above 16 pairs; inserts into smaller maps do not
  hash. The index uses open addressing with linear probing and backshift
  deletion, and its growth path enforces a limit of `2^32 − 1` pairs.
  Hashing is the 20th runtime export, `fortis_hash` (`no_alloc`,
  `memory(argmem: read)`). `Map::with_seed(seed)` and
  `Map::<K, V>::with_seed(seed)` pass `seed` through every component of
  the key. `bench_map` runs about 11.9 times faster.
- fix: treat `decimal` keys whose scales cannot be aligned without
  overflow as unequal in `Map` lookups. Whether a lookup stopped with
  `R1001` no longer depends on collisions. The `==` operator still
  reports `R1001`, and the MIR-VM now matches native code for `==` on
  `Map<int, decimal>`.
- fix: reject writes through `mut Ref<T>` and `mut Span<T>` bindings
  (`writable` in `fortis-check/src/methods.rs`). This closes a
  use-after-free and a way around `(pure)`.
- formal: prove `sticky_round_correct` and `keyEq_iff_canon_eq` in Lean 4
  (`Formal/Proofs/Decimal.lean`) with no `sorry` and no new axioms. Add
  the `D F64`, `D F32`, `D I128_F64`, `D I128_F32`, `D KEYEQ`, and
  `D CANON` queries to `formal/diff-rust`, and `UC` cases for
  `Map.remove` and `for k, v` (9,193 audited cases in total).
  `Audit.lean` passes without forbidden axioms.

## 2026/12/27 — 0.1.24

- feat: replace `fortis-codegen` and its `inkwell` / `llvm-sys` bindings
  with the zero-dependency textual LLVM IR backend `fortis-llvm`. Remove
  all 18 crates.io dependencies from `Cargo.lock` and the `LLVM_SYS_211_*`
  settings in `.cargo/config.toml`. `cargo build` needs no LLVM SDK.
- feat: emit canonical `.ll` with an explicit target triple and data
  layout. Verify with `opt -passes=verify`, compile through `opt | llc`,
  and link with MSVC `link.exe` or `cc`. On Linux, `-relocation-model=pic`
  supports PIE without `-no-pie`. Check `layout.rs` independently against
  Lean `ML SIZE`, `ML RECORD`, and `ML WRITE` and native offset probes.
  Add the `fortis_finish` C-ABI hook as the 18th runtime export, with
  `FORTIS_CHECK_LEAKS=1` reporting leaked allocations as `I1004`.
- feat: remove `fortis jit`. With `FORTIS_CHECK_LEAKS=1`, `tools/native.py`
  checks MIR-VM, `-O0`, and `-O3` parity for all 558 cases, with zero
  mismatches and zero leaks. `tools/bench.py` reports native build and run
  times separately. Extend `E0006` (`native_toolchain_failed`) to cover
  native toolchain and linker failures.
- fix: discard queued cell messages during MIR-VM unwind after a fatal
  trap, matching native execution under Law #1. Preserve declared `~T`
  types for field defaults and `FieldUnset` for unset optional fields.
  Keep owning temporary arguments safe from double frees in `requires`.
- refactor: link `formal/diff-rust` directly against `fortis` through
  `fortis::load_path`. Remove the final two of five `#[path]` shims.

## 2026/12/27 — 0.1.23

- feat: add postcondition contracts to free functions. The word
  `(ensures)` in the header announces them, and `ensures condition;`
  clauses open the body before its first statement. The result can be
  named with `out as T`. No keywords are added: `ensures` stays an
  ordinary name elsewhere. New codes are `E6021` (not proved), `E6022`
  (unsupported condition), `E6023` (result name used in the body), and
  `E6024` (wrong placement).
- feat: prove every `ensures` clause on typed MIR at each `return`, body
  end, and `.or_return()`, after the armed rollbacks have run
  (`fortis-graph/src/ensures.rs`). Nothing is checked at run time. A
  direct caller imports only proved clauses, under
  `Entered(f) ∧ Returned(f) ⇒ Ensures(f)`: an absence caused by a failed
  `requires` (`R1020`) teaches nothing. Across an `R1` module boundary a
  caller sees the clauses, never the body. Later writes invalidate the
  imported facts.
- feat: erase postconditions completely. `verify_graph` rejects any name
  that exists only in `ensures`, and tests confirm that `fortis graph`,
  `fortis cost`, and LLVM output match the program without clauses.
- fix: report `E5020` when a value bound by `match` through `MutRef<S>` or
  `Ref<S>` is used after the matched place changes. The borrow is also
  tracked through local reference aliases, `.then`, and
  `.first()`/`.get()` (`fortis-check/src/moves.rs`).
- refactor: make `Known::merge` in `fortis-graph/src/facts.rs` iterative,
  so aliases that contain each other terminate. Share result and contract
  parsing between functions, methods, constructors, and closures, and
  report a late `ensures (...)` clause as `E6024`.
- formal: extend the Lean 4 `UserContracts` model with `ensures` (R4) and
  22 audited theorems. They cover exit proofs (`exitVC_sound`), caller
  import, version invalidation, erasure, and witnesses for `R1020`,
  `Present(Empty)`, and rollback. Add the `UC CALL`, `UC LEARN`, and
  `UC FACT` queries to `formal/diff-rust` (8,613 audited cases in total).
  `Audit.lean` passes without forbidden axioms.

## 2026/12/27 — 0.1.22

- feat: add a forward must-analysis of facts on verified typed MIR in
  `fortis-graph/src/facts.rs` (`CheckDisposition` and `FactResult`).
  Mutable places are versioned, and facts are dropped conservatively on
  mutations, aliased writes, `*mut` access, calls to functions
  (including those across the `R1` module boundary), and rollbacks.
  `Pool` membership never proves a handle.
- feat: use the same check decisions in `fortis graph`
  (`[checked: static]` and `[checked: runtime R####]`), the MIR-VM, and
  LLVM for `R1002`, `R1004`, `R1005`, and `R1020`. Overflow checks
  (`R1001`, `MIN / -1`), the LLVM `srem` guard for `MIN % -1`, `Map` key
  lookup, and the fault and evaluation order of `requires` clauses are
  preserved.
- refactor: replace the AST `settle_entries` pass with an `E6018` check
  on MIR. Each call is evaluated as `$call:<NodeId>` on the MIR-VM with
  its own `CONST_BUDGET`. Remove `fixed`, `eval_fixed_expr`,
  `mark_settled`, `requires_bodies`, `lower_requires`,
  `Resolution::settled`, and `ConstValues::settled`. This fixes a false
  `E6018` on `may(8)` with `n as ~int` and `requires(n.or(0) > 5)`.
- feat: extend the Lean 4 `UserContracts` model with
  `guard_removal_preserves`, `guard_removal_iff_ok`,
  `guard_removal_fault_witness`, `callVC_guards_removable`,
  `guard_removal_uses_earlier_guards`, and `evalResult_ok_iff_holds`.
  Add 20 `UC GUARD` differential cases to `formal/diff-rust` (8,526
  audited cases in total) and targeted tests in
  `crates/fortis/tests/test_facts.rs`.
- fix: treat reads of owning temporary cells emitted by `guarded_into`
  as moves (`given_reads` in `fortis-graph/src/owning.rs`). This fixes
  an `I1003` double free in `jit` when an owning argument is passed to a
  function with `requires`.
- fix: correct the `formal` directory paths in
  `test_machine_layout_lean` and `test_rollback_lean`.

## 2026/12/27 — 0.1.21

- feat: enforce opaque cross-module write boundaries (`R1`) in
  `fortis-check/src/write_analysis.rs`. Build public module interfaces
  once from signatures (`summary_of_signature`) and judge foreign calls
  only by the declared signature and the `(E)` substitution at the call
  site, with `UnknownExternal` when either is missing. A declared mutable
  parameter now counts as written even if the foreign body never writes
  it (`E6002`). Determine boundaries by owner module, including
  `requires` and `field_defaults`, which `ProgramMir::defaults` stores as
  `(file, MirBody)`. Separate direct write places from stored views
  (`Reach.at` and `Reach.held`).
- fix: make mutable-type reachability (`may_mutate` and the shared
  `Ty::is_borrowed_mut_or_opt`) recursive through nested `~T`, struct
  fields, enum variants, and collections, with growth-bounded cycle
  termination. Treat unconstrained type parameters as mutable; the
  `ordered`, `copyable`, and `printable` bounds exclude mutable views.
- fix: check all pairs of mutable arguments (`MutRef`, `MutSpan`, and
  `MutPtr`) in `fortis-check/src/moves.rs` by MIR origin and projection,
  including temporaries, method receivers, and constructors. Accept a
  pair without `E5020` only when its places are proven disjoint.
- feat: extend the Lean 4 `WriteProof` model with `boundaryOrigins`,
  `boundaryOrigins_external`, `r1_declared_mut_param_witness`, and the
  `WP CALL` query, and add matching `formal/diff-rust` differential
  checks (`WP=42`). Add multi-module and pointer-pair probes
  (`probes/50_*` and `probes/51_*`) and sync
  `spec/{baseline,native,probes-proven}.txt`.

## 2026/12/26 — 0.1.20

- refactor: reverse the dependency to `fortis-check -> fortis-graph`,
  keeping 12 workspace crates. Move shared MIR data (`ty.rs`,
  `decimal.rs`, `primitives.rs`, `contracts.rs`, `sites.rs`,
  `lower/meta.rs`, and `lower/nodes.rs`) into `fortis-graph`, retain
  `fortis-check` re-exports, and sync `formal/TRACKED.txt`.
- refactor: share verified typed MIR through `ProgramMir` in
  `fortis-check/src/mir.rs`, `lower_body_for_analysis`, `MirMeta`,
  and `verify_graph_analysis`. Lower functions, constructors, methods,
  field defaults, closures, `requires` conditions, and `.when` bodies
  once per check for reuse by the analyses.
- refactor: move `write_analysis.rs` and `moves.rs` from raw AST onto
  verified typed MIR. `MirWalker` computes a monotonic CFG fixpoint.
  Move analysis follows reachable edges, tracks partial field moves and
  restores and liveness-based borrows, checks rollbacks in reverse order,
  and reports diagnostics after convergence. Remove about 3,800 lines
  of legacy AST walker code and preserve all 1,918 baseline results
  in `spec/baseline.txt`.
- fix: exclude locally shadowed calls in `Resolution::checks_entry`
  and guard `run_armed` against recursive erroneous
  `~{ ... .or_return() ... }` blocks. Normalize numeric index steps
  (`0_0 == 0`, `E5020`), record `meta.scopes` in `edge_use`, and
  restore bindings after field-default analysis.

## 2026/12/26 — 0.1.19

- feat: `fortis-tree` / `fortis-parser` / `fortis`: assign dense
  `NodeId(u32)` values during parsing and densify them with
  `reassign_ids` after module linking (`link.rs`). Store node data in
  `NodeTable<T>(Vec<Option<T>>)` and ignore IDs in semantic `PartialEq`.
- refactor: `fortis-check` replaces span-keyed
  `HashMap<(u32, u32, u32), ...>` entries in `CheckArtifact` and `Notes`
  with dense O(1) `NodeTable<T>` lookups for `types`, `injections`,
  `instances`, `nested`, `undo_old`, `resets`, `peels`, `shown`,
  `lazy_stops`, `predicates`, and `variant_fields`. Remove the six
  metadata copies from `Notes` to `Resolution` and their span maps.
  Reuse the existing resolution in `cost.rs` and `static_arena.rs`,
  remove the `typed.clone()` in cost analysis, and replace zero-length
  `edge()` undo spans with explicit `undo_old: NodeTable<Ty>` entries.
- refactor: `fortis-graph` emits the exact `Op::WrapMaybe` operations
  in typed MIR lowering. `fortis-interp` removes `compute_store_wraps`,
  `store_opt_depths`, `return_wraps`, and `span_key` from the VM.
- refactor: `fortis` / `fortis-interp`: replace full `CheckArtifact`
  clones (`copy_checked` in both backends and `cond_checked`) with lazy
  `substituted(..., bound)` and `condition_bound` in `bodies.rs` and
  `vm/lower.rs`.
- fix: preserve `root_id` when lowering `r~;` through `MutRef<~T>` so
  optional resets work in both MIR-VM and LLVM.
- fix: restore `E8003` private-field checks in `arena` and `match`
  expressions, closures, and chains by looking up `root_id` directly.
- fix: use the active `condition_bound` for `graph.stepped` types and
  remove the redundant second substitution in `fn_sig_of`.
- fix: restore `static_arena::check` in `formal/diff-rust`'s
  `verify_files` and resolve the release-build `dead_code` warning
  for `Builder::strict_verify`.

## 2026/12/26 — 0.1.18

- refactor: `fortis-check` splits the monolithic `lib.rs` into domain
  modules (`api`, `arena`, `artifact`, `cells`, `chains`, `collections`,
  `data`, `effects`, `functions`, `generics`, `infer`, `methods`,
  `patterns`, `proof`, `reach`, `types`) and extracts tests into
  `src/tests.rs` and `tests/test_basics.rs`; `fortis-parser` extracts
  unit tests into `src/tests.rs`.
- refactor: `fortis-graph` splits `lower.rs` into
  `lower/{core,expr,flow,patterns,stmt,undo,loop_walk}`, moves
  `owning.rs` from `fortis` into `fortis-graph`, and drops the three
  `#[path]` shims (`lifetimes.rs`, `freeing.rs`, `owning.rs`) from
  `formal/diff-rust` with `formal/TRACKED.txt` synced.
- fix: `fortis-check` / `formal/diff-rust`: `check_typed()` now
  populates all resolution metadata (`mark_peel`, `mark_shown`,
  `mark_lazy_stop`, `mark_predicate`) while keeping
  `static_arena::check` in `check()`, eliminating all 128
  `bodies_untranslated` entries in `formal/verify.sh --corpus`
  (`bodies_untranslated = 0`, `mismatches = 0`).
- fix: `fortis-graph` / `fortis-check`: MIR typing and lowering fixes
  for synthetic loop counters, `leave~`/`?.`/`.then`/`Stmt::Return`
  optional wrapping, `(E)` effect erasure on typed MIR,
  `Ref<~T>`/`MutRef<~T>` in `Op::Inside`/`Op::Present`, and pattern
  field types.
- feat: `fortis-graph` adds typed MIR metadata (`params`, `result`,
  `reg_types`, `binding_types`, `site_ids`, `Op::WrapMaybe`,
  `Op::EmptyMaybe`), post-pass `materialize_drops` emitting
  `Instr::Drop`, and the structural MIR verifier (`verify.rs`: CFG,
  SSA/dominators, types, generic and effect erasure, `SiteTable` bounds,
  ownership completion, and `bodiless_from`) with zero changes to Lean
  4 proofs (`formal/Formal/`).
- feat: `fortis-interp` adds the unified typed `MIR-VM`
  (`vm/{mod,lower,ops}`) executing `run`, `const_eval`, `test`/`scenario`
  proofs, and rollbacks on verified MIR, replacing the legacy AST
  interpreter and removing `checked_types.rs` (`thread_local!`),
  `resolved.rs`, `scenario_steps.rs`, and dead `Value::Nested`.
- fix: `fortis-interp` propagates queued cell faults during implicit
  close (`stop_addr_implicit`) in both `Op::Drain { explicit: false }`
  and `call_body` LIFO owner draining while always closing the slot.
- fix: `fortis-interp` keys generic struct `field_defaults` by
  specialized copy name `(copy, field)` across lowering and execution.
- feat: `fortis-codegen` / `tools/native.py`: differential oracle
  (`--diff`) comparing `MIR-VM` (`fortis run`), `LLVM -O0`, and
  `LLVM -O3` (`FORTIS_OPT=0|3`) across the corpus.
- docs: add vector SVG logos (`assets/fortis-logo-light.svg`,
  `assets/fortis-logo-dark.svg`) to `README.md` with automatic
  light/dark theme switching.
- chore: dual-license the workspace and `formal/diff-rust` under
  `MIT OR Apache-2.0` (`LICENSE-APACHE`, `LICENSE-MIT`, `COPYRIGHT`,
  `Cargo.toml` across workspace and all 12 crates), and add `CLA.md`
  and `CONTRIBUTING.md`.

## 2026/12/26 — 0.1.17

- feat: standalone Fortis compiler workspace (`fortis` CLI, `.ft` source
  files, `fortis_*` runtime ABI, and 12 `fortis-*` crates: `fortis`,
  `fortis-diagnostics`, `fortis-trap`, `fortis-lexer`, `fortis-tree`,
  `fortis-parser`, `fortis-check`, `fortis-lint`, `fortis-interp`,
  `fortis-graph`, `fortis-codegen`, `fortis-runtime`).
- chore: English `rustdoc` comments across all 12 workspace crates with
  zero warnings.
- chore: standalone test tooling (`tools/`), snapshot corpus (`spec/`),
  and Lean 4 formal verification suite (`formal/`).

## 2026/12/25 — 0.1.16

- fix: `fortis-check` move diagnostics (`moves.rs`) for `Cell<C>` and
  `~Cell<C>` owners no longer suggest invalid `.copy()` (`E4012`) or
  `.ref()` (`E5019`); they now advise taking a copyable address `&w` of
  type `Addr<C>` or extracting the owner first.
- fix: Lean 4 formal model sync (`formal/`): `ContractSpec.common`
  preserves `writeBit` when merging `()` and `(E)` (with proofs for
  `valid_fromEffects`, `valid_substituted`, `valid_common`,
  `forbids_disjoint_permits`, `common_accepts_left`/`right`,
  `common_keeps_write_left`/`right`, and counterexample
  `accepts_not_transitive_open`); `ContractSpec.words` matches Rust
  alphabetical order (`no_alloc` before `no_capture`); `WriteProof`
  models conditional writes via bit 20 (`writeBit = 1 <<< 20`) and the
  fail-closed signature boundary (`summaryOfSignature`,
  `applyForeignCall`, `applyCallWithBoundary`); `UserContracts` adds
  three-valued `EvalResult` (`ok`, `false`/`R1020`, `fault`) and six
  `i64` arithmetic agreement theorems (`*_eq_of_inI64`).

## 2026/12/22 — 0.1.15

- fix: `fortis-codegen` zero-extends unsigned integers (`u8`, `u16`,
  `u32`) across indexing and sizing paths (`place_address`, `bytes`,
  `list_ask::at`, `list_index`, `write_through`, `replace`,
  `replace_nested`, `within`, `alloc_zeroed`), fixing `run` vs `jit`
  divergence for values with the high bit set; list `within` drops
  temporary operands to fix JIT internal error `I1004`.
- fix: `fortis-check` aligns the static `least()` lower bound for empty
  dynamic `~string` in arenas to `1` byte (matching interpreter and
  native codegen); `fortis-graph` (`regions.rs`) traverses reachable
  blocks from each store stopping at overwrites, removing false
  positives on overwritten bindings (synced with constructive
  `Formal.Spec.Graph` and `Formal.Proofs.Graph`).
- fix: `fortis-diagnostics` aligns `E2015` guidance with the parser
  (`ok`/`fail` trigger `E2015`, separate from `present`/`empty` history).
- fix: `fortis-check` unifies body traversal (`walk_body`) across
  expression blocks (`Block`, `Match`, `ChainCall`, `Arena`, `If`,
  `While`, `For`, `Undo`, pattern expressions, `SearchCall`) while
  stopping at nested and anonymous function boundaries: rejects immediate
  `post`/`drain` inside `match`/blocks in `atomic` (`E6007`), requires
  `conc`/`panic` (plus `wait` for `drain`) for `post`/`drain` inside
  `match`/blocks under `()` (`E6001`), and recognizes deferred `emit`
  inside `match`/blocks in `atomic` without spurious `E6007`.
- fix: `fortis-check` fixes contracts, effects, field defaults, and
  `atomic` checking: `callback_facts` preserves all conditional
  `(word, Some(id))` sources across `match` merges; `struct` field
  defaults are tracked in `own_effects`, `atomic` deal checks,
  `requires`/`.when` purity, and `write_analysis` (with cycle guard,
  `copy()` in `capture(s.copy())`, `receivers` collection, and
  `Resolution`-aware lookup ignoring local callbacks/nested functions);
  direct `create` in `atomic` fails with `E6007` and local
  function-variable calls are checked via `cost.callback(e)`;
  `ContractSpec::common` keeps the `write` bit when merging `()` with
  `(E)`; specialization `full_key` uses `Ty::key()` preserving bounds
  and `EffectParamId` on `FnType`; `Stmt::Assert` records `e.span` in
  `panics`.
- feat: Lean 4 formalization of `Rollback` (`~{}`/`push~`/`put~`
  per-frame undo logs, inverse theorems, nested commit/abort
  independence, shadowed map-key restoration, and differential tests
  against `fortis-interp`), `Cells` and `atomic` (`Cell<C>` placement,
  payload boundary, `post`/`ask`/`emit`/`drain` effect rules, `atomic`
  isolation, `ready`/`busy`/`stopped` lifecycle, `R1008`/`R1009`
  outcomes, and differential checks against `fortis-check`), and
  `UserContracts` checked `i64` arithmetic (`tdiv`/`tmod`, `MIN / -1`
  to `none`, `MIN % -1` to `some 0`, scalar `const`/`let` equalities,
  literal-list `for` disjunctions); full contract-effect scope closed in
  corpus verification (`contracts_outside_fragment = 0`).

## 2026/12/21 — 0.1.14

- feat: standalone Lean 4 (v4.37.1, without Mathlib) formal
  verification suite (`formal/`) with kernel-checked specs, constructive
  proofs, TCB auditor (`Audit.lean`/`AuditTrap.lean` rejecting `sorry`,
  `native_decide`, `unsafe`, `partial`, `extern`, and `implemented_by`,
  verified by `leanchecker`), differential Rust checker (`diff-rust`),
  drift guard (`check-drift.sh` against `TRACKED.txt`), standalone
  certificate export (`--emit-cert` with `--include-imports`),
  contract-obligation prover (`--prove-contracts`), and full-corpus
  verification (`verify.sh --corpus`).
- feat: formalized modules for `Contracts`, `Graph`, `Decimal`, `Trap`,
  `Layout`, `Capabilities`, `Arena`, `Freeing`, `Moves`, `LostCost`,
  `ConstSpec`, `WriteProof`, `LayoutRec` (separating `.dynamic` from
  `.unknown`), `FreeingViews`, `MetaProperties`, `FreeingReg` (closing
  `bindings_outside_fragment`), `MachineLayout`, `Match`, and
  `UserContracts`.
- fix: `fortis-check` soundness fixes found during formalization:
  `List.pop` is registered as a built-in mutation in `write_analysis.rs`
  so `(pure)` cannot mutate `MutRef<List<T>>`;
  `ContractSpec::substituted` widens unclosed static `trace.mask`
  before merging while preserving identity and avoiding double-widening
  normalized callback bounds; `Layout::measure` for `Ty::Optional` uses
  checked `Size::add` instead of `n.max(8) + 1`; `static_arena.rs`
  tracks loop context (`exits_in`, `expression_exit_in`) so `return` in
  `while`/`for`, `.or_return()`, `ChainCall`, `If` conditions, and
  `Assign` paths stop lower-bound counting while `break`/`continue` do
  not truncate statements after loops (fixing spurious `E5009`).
- fix: `fortis-check` closes four static bypasses: `ConstScan` walks
  `f.requires` and `make` constructors, with post-inference
  `check_indirect_method_consts` catching forward `const` reads via
  `pure` methods; `specializations.rs` enqueues `const` initializers,
  struct field defaults, and omitted generic struct field defaults;
  `visibility.rs` checks `capture(...)` names in `ExprKind::Fn` to
  prevent `E8003` bypasses; `proof_lifetimes.rs` runs
  `check_fn_captures` inside `Stmt::Invariant` so short-lived captures
  fail checking instead of trapping with `I1001`.
- fix: `fortis-codegen` (`body.rs`) fixes memory corruption when writing
  through pointers to recursive boxed fields (`~Node`): frees the old
  slot contents and writes an 8-byte `Handle` instead of an inline
  `Maybe(Node)`, and preserves element types across nested list
  indexing (`items[0][0].next = ...`) and destination layout selection
  during deep replacement.
- fix: `fortis-graph` (`lower.rs`) evaluates both bounds of `a..b`
  range patterns left-to-right before comparing (matching interpreter
  side effects and `R1002`) and limits `prepare_loop_cuts` to the
  current function body so nested/anonymous functions no longer trigger
  spurious `Cut` and `I1004`; `fortis-check` notes `ArithmeticOverflow`
  on range upper bounds.
- fix: `fortis-check` and `fortis-interp` `match`/`const` fixes:
  `pattern_text` uses typed prefixes (`int:`, `name:`, `member:`,
  `str:`, including `-CONST`) so duplicate constants and ranges report
  `E7002` and duplicate enum variants report once; matrix
  exhaustiveness/usefulness checking (`PatCell`, `variant_covered`,
  `pattern_useful`) handles nested `bool`, records, tuple arguments, and
  nested enums for `E7001`; `settle_entries` in `const_eval.rs` uses
  `fortis_tree::walk::expressions` covering nested/anonymous functions,
  field defaults, and `requires` expressions (`E6018`).

## 2026/12/18 — 0.1.13

- fix: `fortis-interp` and `fortis-graph` check list length on every
  step and early exit in `find`/`any`/`count` so `R1010` matches across
  `run`, `jit`, and `exe`.
- fix: `fortis-interp` preserves write targets across `MutRef` alias
  chains on `for` loop elements (`item -> q -> r`).
- fix: `fortis-check` (`root_param`) tracks `.or(...)`,
  `.or_else { ... }`, and `.or_stop(...)` inside `requires`, reporting
  `E6019` instead of overflowing the stack in `jit`.
- fix: `fortis-graph` (`operands`) and `fortis-check` (`moves`)
  evaluate and park early arguments before branches under a synthetic
  binding, eliminating `run` vs `jit` divergence when mutating via
  `.or_else` or `&&`.
- fix: `fortis-check` (`apart_note`) limits suggestions to swap a left
  literal to the right side to commutative operations.
- fix: `fortis-diagnostics` updates `--explain` guidance across 13
  codes (`E4004`, `E4006`, `E4019`, `E5010`, `E5018`, `E5019`, `E5020`,
  `E6003`, `E6006`, `E6007`, `E7001`, `E9003`, and related codes).
- chore: removed dead `generatable`/`Unsupported` paths and unused
  `signatures_of`/`kind_of` wrappers.

## 2026/12/17 — 0.1.12

- fix: nested patterns and `List`/`Map` handle fields in `match`
  through `MutRef`/`Ref` work across `fortis-check`, `fortis-graph`,
  `fortis-interp`, and `fortis-codegen`: nested `Pattern::Record` and
  `Pattern::VariantWith` preserve reference kind; `Op::Field` yielding
  `Ty::MutRef` produces `Kind::Handle`; `.ref()` dereferences slot
  addresses without double indirection; `match_arm` and `bind_ref_paths`
  support `Value::Entity`; `record_field` returns slot address `f_ptr`
  for `MutRef` bindings of all kinds; variant fields are encoded as
  `Variant.field` so identically named fields resolve to the matched
  variant without wrong offsets, crashes, or spurious `E9005`.
- fix: `fortis-check` (`moves.rs`) holds walked `MutRef<Map>` and
  `MutRef<List<string>>` places across `for` and `SearchCall`
  (`find`/`any`/`count`) via shared `hold_walk`/`loan_places`,
  statically rejecting mutations (`put`, `put~`, indexed writes, and
  `MutRef` passing, including aliases) with `E5020` instead of
  reallocating live buffers in native code; `loans_in` tracks `match`
  bindings through `Ref`/`MutRef` by exact field path (including nested
  records and enum variants).
- fix: Linux portability for native linking and tooling:
  `test_backends_agree` compares full `stdout` from `lli` instead of
  POSIX 8-bit exit codes and auto-builds the dynamic runtime; a shared
  native linking helper uses `fortis object` + `cc -no-pie` +
  `libfortis_runtime.a` on Linux with unique temporary directories;
  removed Windows-only guards from 18 integration suites; `tools/`
  scripts pick `fortis`/`fortis.exe` per OS and add `--compiler` and
  `--no-build` to `baseline.py`.

## 2026/12/15 — 0.1.11

- feat: higher-order owning functions in `std::list`:
  `map<T, U, (E)>`, `fold<T, R, (E)>`, `filter_map<T, U, (E)>`, and
  `filter<T, (E)>`, forwarding callback effects `(E)` and declaring
  `alloc` on list-building functions with no runtime ABI changes.
- fix: `fortis-check` (`check_var_reach`) deduplicates `E6002`/`E6001`
  when an effect such as `alloc` comes from both an explicit callee
  contract and `(E)`, keeping separate `E6002` reports for `write`.
- fix: `fortis-check` (`Layout::constructor_types`, `struct_lit`) and
  `bodies.rs` specialize generic `make` results for `State`/`~State`,
  unwrap `Ty::Optional` when inferring type arguments from `expected`
  for empty `State { }` literals, and preserve the specialized layout ID
  when boxing entity handles into `~State` (fixing JIT `I1004`).
- fix: `fortis-tree`, `fortis-parser`, and `fortis-check` represent
  `Make.effects` and `Method.effects` as `Option<Vec<(String, Span)>>`
  so explicit empty contract boundaries `()` on methods and constructors
  are preserved and checked for `E6001`/`E6005`.
- fix: `fortis-check` checks `self.effect_scope` in `words_ok` for
  explicit `::<(int) as int (E)>`; `check_effects` rejects direct calls
  to unpermitted `(E)` callbacks inside `(pure)` with `E6002`;
  `call_local` checks arguments in a single loop.
- chore: simplified capability and contract helpers across
  `fortis-check` (shared `data_fields`/`enum_parts` traversal, unified
  `call_local`/`type_arity`/`cap_env`/`write_bit`/`type_names`/
  `type_pairs`/`skip_capability_bounds`, and removed dead `Bound.span`,
  `spec_of_nested`, and unused `VariantLit.generic_args` branches).

## 2026/12/14 — 0.1.10

- feat: explicit type arguments `::<...>` in expressions (calls,
  `Map::<K, V>()`, constructors, struct literals) with no new keywords:
  two-token `::<` disambiguation preserving comparisons and shifts, `>>`
  closing nested `List<List<int>>`, postfix expressions such as
  `Box::<int> { value = 1 }.value`, `E2001` when struct literals are
  disallowed, `E3006` for `State::<...>`, arity checking (`E4004`),
  `binding_fits` (`E5018`), phantom and nested `Map` key checks
  (`E4005`), `E5029` boxed-place checks, and `E8003` visibility checks.
- feat: contract polymorphism `<T, (E)>` and explicit empty boundary
  `()` in `Function.effects` and `TypeExpr::Fn` with no new keywords:
  `EffectParamId`, `EffectSet`, normalized `ContractSpec`, strict
  incompatibility across distinct `EffectParamId`s, rejection of
  `(pure) -> ()`, forbidding inference of `(E)` via `T` (`E4002`),
  machine specialization keys preserving `no_capture` while erasing
  trace, transitive `facts_of` for `atomic` and `requires`/`.when`,
  preservation of `stateless`, `idempotent`, `thread_safe`, `parallel`,
  and `reentrant`, conditional write propagation, and
  `std::pool::inspect<T, R, (E)>` declared with `(panic, E)`.
- feat: capability bounds `<T: ordered/equatable/copyable/printable>`
  (`ordered` implies `equatable`) with no new keywords: `:` bound syntax
  (`E3003` on duplicates, `E4002` on unknown capabilities, `E2001` on
  type declarations and `(E)`), `has_capability`/`caps_of`/`check_bound`,
  `Span`/`MutSpan` equality by offset and length, flat `copyable`,
  recursion guards, specialization re-checks including `f.requires`, and
  specialization of nested `requires` conditions.
- feat: generic `std::math::{min, max, clamp}<T: ordered>` (`clamp ->
  ~T` with `requires(low <= high)`), delegating scalar wrappers while
  keeping dedicated `min_f64`/`max_f64`/`clamp_f64`.

## 2026/12/13 — 0.1.9

- fix: `fortis-graph` (`freeing.rs`) extends owner lifetimes across
  borrowed pipeline steps: `views_of` tracks `Op::Inside` unpacking into
  single-assignment `.then` parameters, empty-path placeholders from
  `given` no longer keep owners alive past the read, and `overwritten`
  tracks all view bindings and ownership transfer from `reach.into` so
  overwritten owners are freed cleanly (including in loops).
- fix: `fortis-codegen`, `fortis-interp`, and `fortis-check` fix
  equality for arena views (`Span`/`MutSpan`) and nested views via
  `Form::View`, `Inner::View`, `Leaf::View`, and shared `views_equal`
  (comparing offset, length, and arena ID across direct comparisons,
  lists, struct fields, maps, and optionals); arena allocation advances
  by `size.max(1)`; `same_one` handles zero-sized types and text slots;
  `checked.injections` fills `forms`/`map_types`/`list_types`/
  `arena_costs` for `~Span<int>`; `carries_owned` tracks owning edges
  across containers carrying views.
- feat: `fortis-check` adds `E5029` (`boxed_field_no_place`) rejecting
  address-taking (`.mut_ref()`, `&`/`&mut`, `match` through
  `Ref`/`MutRef`, and post-specialization generics) on recursive boxed
  fields via unified `Layout::is_boxed_field`; `fortis-codegen` reads
  boxed fields through `MutRef<Node>` via `shape.boxed[idx]` with
  explicit `unbox` rejection on non-`Maybe` types; `owning.rs` keeps
  unbranched borrowed bindings in `looking_names`.
- fix: `fortis-codegen` and `owning.rs` fix field addressing in `match`
  through `MutRef<R>` over slot-backed `~T` fields (preventing LLVM
  `phi` mismatches `I1004`), add `text_handle` for reading
  `MutRef<~string>`/`MutRef<string>` while narrowing
  `drop_temporary_if_needed` to `Kind::Text`, and add `ref_bindings`
  (for `Op::Field` yielding `Ty::Ref`/`Ty::MutRef`) to avoid
  prematurely freeing owners of heap-allocated strings inside `match`
  branches.

## 2026/12/09 — 0.1.8

- feat: `std::pool` module with owning `Pool<T>` and generational
  `Handle<T>` (16 bytes with private `pool_id` and packed `bits`),
  private `Slot<T>`, `insert`/`remove`/`has`/`len`/`with_mut` (retiring
  slots at generation `u32::MAX` to prevent overflow and ABA reuse), and
  free function `inspect<T, R>` returning `~R` with `R1023 StaleHandle`
  on stale or foreign handles.
- feat: `R1023 StaleHandle` (`Channel::Cause`) in `fortis-trap` and
  `std`-only primitives `pool_next_id() as u64` (atomic monotonic
  counter with `nondet` effect: `E9008` in `const`, `E6002` under
  `pure`/`stateless`/`idempotent`, `E6001` without declaration, `E6007`
  in `atomic`) and `stale_handle() as ~bool` (restricted to `std::`,
  `E8013` outside).
- feat: generic type inference for empty constructors from expected type
  (`p as mut Box<Node> = Box()`, `return Box();`, still `E4004` without
  an expected type).
- fix: `fortis-codegen` handles `.then` through `MutRef<~T>` on the
  empty path by reading the cause behind the address (fixing `I1004`),
  and treats `inside` directly from a borrow as a view onto the same
  place so the owner lives until read and is freed once.
- feat: `fortis-check` capability/property registry (`capabilities.rs`)
  unifying `ref_issue`, `ptr_issue`, `arena_issue`, and `holds_fn`
  before and after `<T>` specialization; rejects
  `Ref`/`MutRef`/`Ptr`/`MutPtr` on `Ty::Fn` (unwrapping `~` layers so
  `Ref<~Fn>` is rejected everywhere) and scalars; rejects heap owners
  (including structs containing `string`) in `arena.alloc` while
  allowing flat values, `string`, and `~string`; `std::pool::has` avoids
  `Ref<~T>` so `Pool<int>.has` and `Pool<Fn>.has` work.
- feat: `fortis-check` contract registry (`contracts.rs`) with
  `EffectMask`, `ContractSpec`,
  `effect_bit`/`is_effect_word`/`contract_forbids`, `FnType` storing
  `ContractSpec`, and `E4002` for catalog effects in function types;
  moved `copy_name` into `fortis-check`.
- fix: `fortis-check` checks nested type nodes via `check_ty_refs`
  (closing `~Ref<Fn>` from `Ref<List<Fn>>.at(0)`), checks field
  defaults, `const` values, and `requires` in
  `contracts::check_program`, checks all executable `CallValue` sites
  (including `emit` arguments) in `check_deals` without entering
  uncalled nested/anonymous bodies, adds `Layout::slot_size` matching
  `fortis_codegen::kind_size`, includes `test` bodies in
  `plain_bodies`, fixes `fortis cost` closure environment sizing
  (`8 + sum of capture sizes`), stops `fortis-lint` from emitting false
  `W2002` on shadowing parameters or local functions, and stops `E5016`
  on `List<F>`/`Map<K, F>` from suggesting unavailable `.copy()`.

## 2026/12/08 — 0.1.7

- feat: native LLVM codegen and runtime ABI for `cell` concurrency:
  slot/generation table (`fortis_cell_open`, `fortis_cell_get`,
  `fortis_cell_close`) with LIFO reuse, slot retirement at generation
  `u32::MAX`, `live_cells`, and `reset_cells`; `Ty::Cell` as a 64-bit
  address with copyable `&c`; `Op::Create` constructing state via
  constructor (`State`/`~State`) or zeroed field defaults with mailbox;
  `Op::Drain` closing the slot, dropping state/mailbox, and trapping
  `R1009` on explicit double drain; `fortis-graph` distinguishes
  explicit `drain` from block-exit closing and checks
  `R1009`/`R1008`/`R1003` sites.
- feat: native FIFO mailbox queue and typed alignment-1 message adapters
  for `post` and `ask`: checks liveness and busy state before entering
  handlers, drains queued messages before closing slots, preserves
  depth-trap call sites, verifies handler bodies exist before JIT, and
  displays `Addr<C>` with index and generation.
- feat: native `atomic` transactions and `emit`: creates a
  deferred-letter frame on every transaction entry (including direct
  `state` calls), delivers queued letters in FIFO order on commit and
  drops them on empty exit while preserving trap location and cause;
  deep-clones state only for mutating `atomic` transactions returning
  `~T` (copying back on commit, freeing clone and fields on rollback);
  resets `in_atomic` inside nested/anonymous functions so `emit` there
  fails with `E6009`.
- fix: `fortis-codegen` internalizes user function linkage after
  optimization passes (leaving only `main` and `fortis_main` external),
  eliminating native linker collisions (`LNK2005`/`LNK1169`) with C
  runtime symbols such as `connect`, `atoi`, `exit`, and `puts`.
- fix: `fortis` CLI emits accumulated warnings via `before_run` right
  before executing JIT code instead of after execution (preventing lost
  warnings on runtime traps and misleading reports on pre-execution
  failures such as `E9005`).
- chore: removed unused `Body::Running`/`occupy`/`release`/`is_busy`
  protocol from `fortis-interp`.

## 2026/12/07 — 0.1.6

- feat: structural type records (`TypeExpr`) in `fortis-tree` with
  source spans for named, optional, pointer, and grouped types,
  decoupling `fortis-check` and `fortis-interp` from `fortis-parser`
  outside tests and reporting closed-type `E8003` with a single span.
- feat: first-class function values (without capture): function type
  syntax `(T) as R` with contracts, postfix calls, call-site contract
  compatibility (including `cell` constructors), `match`-arm signature
  intersection, type-parameter substitution under `Span`/`MutSpan`,
  16-byte `{ fn_ptr, env_ptr }` LLVM closure layout, private
  trampolines, shared call-depth accounting, and environment freeing.
- feat: nested functions inside blocks (without capture): block-scoped
  visibility from declaration to block end, shadowing checks (`E3004`),
  direct self-recursion bounded by `R1003`, `invariant` disallowed
  inside nested bodies (`E5011`), unified effect/deal graph inclusion,
  `Value::Nested` in `fortis-interp`, and lifted `{signature.name}${no}`
  bodies with `Linkage::Private` in native codegen.
- feat: anonymous functions without capture (`(x as int) as int { ... }`)
  with lookahead distinguishing functions from grouped expressions and
  calls; values carry `(no_capture)`, copy on read, and integrate across
  `specializations`, `link`, `visibility`, `unused`, `recursion`,
  `cost`, `moves`, `static_arena`, and `proof_lifetimes`.
- feat: explicit closure capture lists (`capture(a, b.copy())`,
  contextual keyword with trailing comma support): immutable captured
  bindings (`E5005` on write, `E3004` on parameter clash), moves vs
  `.copy()` (reusing `method_on`, `E5016` on non-copyable enums with
  storage), forbidden capture of views/pointers/arenas/`Cell<C>`
  (`E5018`), `Addr<C>` allowed as copyable handle, heap allocation
  tracked as `closure` in `fortis cost` and checked by `no_alloc`/`pure`,
  `Op::FnValue.captured` environment layout `[drop_fn, fields...]` with
  alignment-1 loads/stores and single drop, and signature checks
  (`check_ref_types`/`check_cell_types`/`check_ptr_types`) on nested and
  anonymous functions.
- fix: `fortis-codegen` (`body.rs`) checks `places[reg] == Kind::Handle`
  in `handle_ref` so synthetic `i64` loop counters in `for` loops over
  `MutRef<List<...>>` are not dereferenced as pointers (fixing `I1004`).

## 2026/12/06 — 0.1.5

- feat: path-based borrowing for `Ref` and `MutRef`: extends owner
  lifetime to the last use of a field reference (including reborrowing
  through a record reference), takes addresses of inline fields for
  `MutRef`, rejects addresses of tagged-pointer recursive fields, checks
  all pairs of `MutRef` argument paths, and names the occupied path in
  `E5020`.
- feat: partial field moves along static paths (`Given` maps names to
  moved path lists): reading or moving sibling fields is allowed while
  moved paths report `E5001`, whole-name read/move after a partial move
  reports `E5001`, assigning a moved field refills it, `+=` reads only
  its path, branch/loop merges combine moved paths (`merge_given`),
  indexing stops paths (`p.xs[0]` moves `xs`, `xs[i]` moves the whole
  name), and `state`/reference receivers still report `E5015` (armed
  rollbacks `E5022`).
- fix: `fortis-check` (`static_field_path`) descends through nested
  `ExprKind::Index` so `p.grid[i][j]` moves only field `grid` instead of
  all of `p`, preserving sibling reads and `E5001` on `p.grid` or `p`
  until refill.
- fix: `fortis-codegen` separates assignment through `MutRef` from
  reference binding: writes to the underlying slot address, frees the
  previous value, preserves `~T` presence tags, passes handle-slot
  addresses for lists/maps/entities, and safely rejects native
  compilation for references to tagged-pointer recursive fields.
- fix: native `.with` ownership and rollback fixes: records list
  length at first insertion ordered against explicit rollbacks,
  initializes `put~` flags and saved values at function entry, transfers
  `.with` receiver values after both checks, frees remaining receivers
  on empty paths, and initializes local owner slots whose declaration
  may be bypassed.
- feat: `fortis-check` enforces a static cap of 256 generic
  function/method specializations per program via `E4043`
  (`too_many_specializations`), stopping polymorphic recursion during
  checking rather than hanging or dropping functions (`E9005`).
- fix: `fortis-check` catches argument moves inside `requires` through
  fields, elements, `~T` payloads, literals, and `.then` steps
  (`E6019`), and resolves `MutRef`/`*mut T` alias chains and `(*p)` to
  canonical places for `E5024` (with `List.pop` treated as mutation
  alongside `push`).

## 2026/12/05 — 0.1.4

- fix: `Ref`/`MutRef` copies (including `MutRef` parameter copies)
  propagate the loan to the root place so passing two aliases of one
  place to a call reports `E5020`.
- fix: `statements_of` traverses step blocks, parsing blocks, arenas,
  nested blocks, and all subexpressions.
- fix: assignment (including `(*p) = rhs`) holds the target loan through
  evaluation of the right-hand side.
- fix: `r[0] = v` through `MutRef<List<T>>` (`replace` and
  `replace_deep`) takes ownership from `behind` when `held_places` is
  `Flat`, freeing replaced dynamic elements.
- fix: early `return` inside `.then` no longer marks its owning
  parameter as looking; `rewritten` stops at `.when` join blocks and
  `placeholders` forwards `other` so unused `.when` blocks are no longer
  misclassified as placeholders.
- fix: `(*p)[0].field` and `(*p).f[i].field` resolve element layouts and
  list-field kinds accurately.
- fix: imported `public (pure)` functions carry `panic` as an upper
  bound so callers omitting `panic` receive `E6001`.
- fix: `first_abort` sees traps in compound assignments; conditional
  bodies in steps, rollbacks, and search conditions are excluded from
  static arena lower bounds.
- fix: `MutRef<List<T>>.pop()` is permitted and frees the removed
  element (`Ref<List<T>>.pop()` remains `E5015`); `E5007` message now
  describes writing to a cell field rather than reassigning the owner.

## 2026/12/04 — 0.1.3

- feat: unified `StdPrimitive` table (`fortis-check/src/primitives.rs`)
  with signatures, argument ownership, trap/cause reasons, effects, and
  `E8013` guidance; `static_view` accepts flat string literals for
  `Ref<string>`; `owning.rs::is_given_reg` checks argument indices via
  `builtin_reads` so `utf8_from_bytes` does not double-free moved lists;
  standard loader resolves `std/` modules directly and collects paths
  inside `StrPart::Expr`.
- feat: `std::text` and `std::parse` modules with UTF-8 primitives
  (`utf8_byte_len`, `utf8_byte_at`, `utf8_char_at`, `utf8_from_bytes`),
  byte slicing/split/replace/repeat/concat/join, strict and lossy
  UTF-8/UTF-16/UTF-32 codecs, Unicode `White_Space` trimming, Unicode
  17.0.0 case folding (`equals_ignore_case` without allocation), and
  full-syntax `int`/`u64`/`float`/`decimal` parsing (bases 2–36, `R1012`
  over `R1001` priority, rejecting `NaN`/`inf` on the short path and
  normalizing up to 768 significant digits with sticky rounding).
- feat: `std::math` and `std::list` modules with math constants (`PI`,
  `E`, `INF`, `NAN`), IEEE `f64` primitives (`ieee_div_f64`,
  `ieee_sqrt_f64`, `parse_f64` without fast-math), strict
  integer/`decimal` math, pure `wrapping_*`/`saturating_*` ops,
  `slice_u8`/`concat_u8`/`reverse_u8`/`compare_u8`, and built-in
  `List<T>.pop()` (moving out the element with `E5005`/`E5015`/`E5020`
  and `R1004` on empty lists).
- feat: `std::io` expansion with primitives `stdin_byte`, `stdin_char`,
  `write_text`, `ewrite_text`, and `resource_bytes` (RFC 3629
  maximal-valid decoding, shared `INPUT` cursor for `line`/`byte`/`char`,
  `Resource` `saturating_add(1)` limits, `fortis_read_line` clamping
  negative lengths to zero), adding `byte`, `char`, `chunk`, `exact`,
  `bytes_to_end`, `write`, `eprint`, and `eprintln`; runtime ABI expanded
  for `fortis_utf8_char_at`, `fortis_utf8_from_bytes`,
  `fortis_parse_f64`, `fortis_read_byte`, `fortis_read_char`, and
  `fortis_write_err`.
- fix: `fortis-graph` (`freeing.rs` `gives_binding`) treats `given`
  placeholder stores as giving ownership only for `to == binding`, and
  `bodies.rs` (`placed_frees`, `empty_inside_edges`) restricts
  `Where::OnEdge` removal to the step's own empty branch — preventing
  leaked blocks and `I1004` across nested `.then` chains.

## 2026/12/02 — 0.1.2

- feat: module visibility system replacing `surface`: contextual point
  and section `public`/`private` modifiers, mandatory visibility markers
  inside imported modules (`E8014`/`E8015`), member privacy, checking
  public signatures for private types (`E8009`), qualified resolution of
  functions/types/enums/constants, cross-module contract visibility
  boundaries (`E6005`), and removing legacy `E8005`–`E8008`.
- feat: `use` dependency DAG and deterministic `const` initialization
  order: three-color DFS cycle detection (`E8016 module_cycle`,
  including self-imports), mandatory `m::Name` qualification for
  imported declarations (`E8017 unqualified_module_name`, replacing
  retired `E3011`), stable `program.consts` sorting by dependency order,
  and checking indirect forward `const` reads inside same-file `pure`
  functions (`E9007`).
- fix: `fortis-check` strips module prefixes before checking reserved
  `state`/`State` names (`E3006`), allows `scenario` blocks in a single
  standalone `.ft` file to see unmarked declarations while still
  rejecting explicit `private` (`E8003`), and refines `const_rules.rs`
  to use `resolution.use_at` (`BindingKind::Constant`), omit unnecessary
  explicit `(pure)` requirements on same-file helpers in `reads_consts`,
  and walk omitted `StructLit` field defaults with a cycle guard.

## 2026/12/02 — 0.1.1

- feat: cell runtime slot/generation table (`CellAddr` packed `u64`
  index/generation, `CellTable` with LIFO reuse, generation retirement
  at `u32::MAX`, FIFO queue, and two-phase close, `OwnerStack` LIFO
  closing preserving primary traps): `Cell<C>` is move-only, `Addr<C>`
  is a copyable 8-byte non-owning handle (`&c` creates `Addr<C>` without
  borrowing, `&mut c` is rejected), `create`/`drain`/closing carry
  `conc`/`wait`/`alloc`/`panic`, and `fortis-graph` emits LIFO closing
  across block exits and early exits (`return`, `break`, `continue`,
  `.or_return()`, branches) plus temporary `create C()`, `Stmt::Drain`
  from any frame, and branch-merged `cell_frames`.
- feat: physical pointers `*T` and `*mut T` across parser, checker,
  graph, interpreter, lint, and LLVM codegen: grammar rules for
  `*T`/`*mut T`, unary `*`, and deref assignment LHS (`*p = v`,
  `(*p).f = v`, `(*p)[i] = v`); affine 8-byte non-owning types with
  escape restrictions (fields, returns, containers, `~(*T)`, generics,
  nested `**T`, `*Cell<C>`, `*Addr<C>`, `*Ref<T>`, `Ref<*T>`, rebinding
  `p = ...` rejected with `E5005`); unified `Loan` analysis (field
  paths, conservative indexing, reborrows `&*p`/`&mut *p`);
  `write_analysis` tracking writes through `*mut T` (`E6002`);
  `Op::WriteThrough` in `fortis-graph`; symbolic pinned-cell
  `Value::Ptr` in `fortis-interp`; stack `alloca` slots and
  `write_through` in `fortis-codegen`.
- fix: `fortis-graph` (`freeing.rs` `used_until`) treats unary `Addr`,
  `AddrMut`, and `Deref` as views keeping pointees alive until last use,
  fixing pointer use-after-free in native code.
- fix: `fortis-interp` (`read_at`, `behind`, `pointed`, `lookup`) checks
  list slots and returns `Outcome` (`IndexOutOfBounds`) instead of
  panicking on stale reference paths; verifies `part_address` for
  `Kind::Handle` loads entity handles from slots before GEPing fields.
- fix: `fortis-interp` (`place_path`) collects and reverses
  `Member`/`Index` steps before evaluating nested indices strictly
  left-to-right (matching `eval` and `fortis jit`).
- fix: compound assignment (`x += y`, `xs[next()] += 1`) stores
  `op: Option<BinOp>` and path `ends` in AST so the left-hand side place
  is evaluated once across `fortis-check`, `fortis-graph`,
  `fortis-interp`, and `fortis-lint` (eliminating duplicate side effects
  and spurious `W1003`).
- fix: `fortis-graph` guards cells closed conditionally with a live-flag
  set once per cell lifetime and clears join frames when all branches
  return, eliminating spurious double-close `R1009` on conditional
  `drain`.
- fix: `fortis-check` rejects `E5005` on `mut` bindings/parameters of
  `*T`/`*mut T` (mutability applies to `*mut T`'s pointee, not
  rebinding the pointer variable).

## 2026/11/29 — 0.1.0

- fix: Strings and characters inside composite values are now
  displayed in quotes with literal escape sequences. Standalone text
  is still printed verbatim; `print` and string interpolation share
  the same formatting. This changes observable output only, not
  values, equality, or ownership. Structural rejection E4006 is
  preserved. Direct native formatting of text leaves allocates no new
  heap blocks; the runtime ABI is unchanged.

- fix: E6001 on `(write)` now explains that `write` is a trace fact,
  not a catalog effect; mutation permission is declared by the
  signature, while actual writes are inferred by place-provenance
  analysis. Other unknown words retain their previous diagnostics.

- fix: Refined `write` semantics for `cell` handlers: a cell owns its
  state memory across its lifetime, but an individual handler does
  not own that state's history, so an actual write to persistent
  `state` (including `+=`, nested collections, helpers, and `atomic`)
  counts as `write` (`E6002` under `pure`, `idempotent`, and
  `parallel`). Reading `state`, `mut` without actual writes, local or
  moved-in values, and constructing a new `State` in `make` (`alloc`
  and other effects are tracked separately) do not produce a `write`.
- fix: Conservative provenance tracking for `MutRef`/`MutSpan` in
  `let`, `match`, and pipeline steps guarantees `UnknownExternal`
  when no known source exists (invariant S7); shortest witness-path
  selection is now deterministic on ties in length and target names;
  removed linear body scanning during SCC computation.
- fix: Self-recursion with permuted arguments no longer hides writes
  from contracts: a function's self-edge is preserved in the
  dependency graph, its summary converges via a local fixed point
  just like mutual recursion, and writes propagated between
  parameters through recursive calls reach callers (`E6002`). Writes
  to owned places under argument permutation and mutual recursion
  remain non-external.
- fix: Writes through a `for` loop element over a borrowed list are
  no longer hidden from contracts: an element of a reference is a
  reference of the same kind, so writing through it is external
  whether direct or through a call chain (`E6002`). Unknown binding
  provenance never proves ownership: unclassifiable bindings are
  treated as external.
- chore: Write summaries are computed over strongly connected
  components in topological order instead of recomputing all bodies
  until stability; diagnostic paths are shortest and independent of
  call order in a body. `fortis check` on a 640-function call chain:
  ~4.9 s → ~0.22 s, with linear scaling.

## 2026/11/28

- fix: Precise interprocedural write-to-external-state analysis
  (`write_analysis`): contracts (`pure`, `idempotent`, `parallel`),
  `requires(...)`, and `.when` track writes through `MutRef`, `MutSpan`,
  and `state` receivers across all branches (`match`, `if`), loops,
  pipeline steps, rollback blocks `~{}`, drops `~;`, arenas, and call
  chains (`E6002`). Eliminated false positives from `shadow` over an outer
  parameter, calling a `mut` method on an owned argument (`as mut`),
  reading through `MutRef`, and writing to local `MutRef`/`MutSpan`.

- fix: `for x` loop variables, step-block parameters `|v|`, `match` arm
  bindings, and `.find` slots `[n]` no longer silently shadow a live outer
  name (including constants) — checking reports `E3004` and suggests
  choosing a different name (`shadow` is disallowed in these positions).
  Consecutive non-overlapping loops reusing a name remain valid. Improved
  the `E3004` explanation.
- fix: Disallowed operator expressions in `match` pattern positions (`1 |
  2 =>`, `n + 1 =>`, `!flag =>` — code `E7011`); for `|`, the hint
  suggests writing separate arms. Literals (including `-1` and
  interpolated strings), constant names, variant paths, ranges, bindings,
  and `_` remain supported.
- fix: Calling `m.get(k)` directly on an owned `Map<K, V>` when `V` owns
  memory (`string`, list, map, struct with string) is now rejected at the
  first call with `E5028`, advising taking a view `m.ref()` and calling
  `view.get(k)` (`~Ref<V>`). `Map<K, int>.get(k)` and `Ref<Map<K,
  V>>.get(k)` continue to work as before.
- fix: Restricted `requires(...)` preconditions: `.or_return()`,
  `.or_stop(...)`, blocks/arenas `{ ... }`, and block steps are forbidden
  inside (code `E6020`); possible traps and calls inside `requires(...)`
  propagate the `panic` effect to the function and its callers (`E6001`
  when `panic` is omitted from the effect list); statically false
  `requires(...)` in `const` initializers is also rejected with `E6018`.
- fix: Cell messaging (`post`, `ask`, `emit`) and closing the queue
  (`drain`) now add the `panic` effect (`R1008`, `R1009`) alongside
  `conc`, `alloc`, and `wait`; only the stack-depth limit `R1003` remains
  outside `panic`.

## 2026/11/23

- fix: Native codegen: iterating over an indexed list element — `for
  n in rows[0] { ... }` on `List<List<int>>` — freed the iterated
  element on loop exit even though it remained in the list, causing a
  double free at list teardown: `jit` crashed with `Segmentation
  fault`, while `run` printed the right result. An iteration source
  taken from an owning name now only borrows the element, leaving the
  list to free it; iterating over a temporary (`for n in mk()`) still
  takes ownership. The same root cause triggered stack overflow in
  `for n in rows[idx()]` followed by `rows[idx()].find`.

## 2026/11/22

- fix: Iteration tracks its target by place path, not just by name.
  Replacing a field walked by `for` — `box.items = [7, 8]` inside `for n
  in box.items` — or replacing the walked place inside `.find` fails with
  `E5020` "`box.items` is walked: it is not replaced until the walk
  ends". Previously this slipped through checks, causing `run` and `jit`
  to diverge (`1 2` vs `1 8`). `.find` holds its place just like `for`.
  Writing an element or sibling field is allowed. Places indexed by
  distinct integer literals are distinguished: walking `rows[0]` does not
  block replacing `rows[1]`; replacing via a computed index is rejected.
- fix: Native codegen checks the iterated list length on every exit from
  a loop: `.or_return()`, `return` and `continue` from `.find`, and
  `break` — from innermost loop to outermost, before rollbacks.
  Previously, after growing the list, `jit` exited silently while `run`
  trapped with `R1010 CollectionModifiedDuringIteration`.
- fix: A trap inside a `.find` block propagates with its own cause:
  growing the list and dividing by zero in the same block reports
  `R1002`; a nested walk inside the block reports its `R1010`. Previously
  `run` overwrote it with `.find`'s own `R1010`, diverging from `jit`.
- fix: `fortis --explain E5020` describes `for` and `.find` iteration,
  place paths, and the indexing rule.

## 2026/11/21

- fix: Dropping a name with `xs~;` ends its value: the name is retired,
  subsequent reads fail with `E5001`, and dropping a referenced name
  fails with `E5020`. Previously the move pass treated `xs~;` as a read,
  so `xs~; print(xs.len());` compiled and both `run` and `jit` printed
  `1`. For numbers without memory, ending simply discards the value.
- feat: Enum variants use `::`: `Color::Red`, `Shape::Circle { r = 3 }`,
  pattern `Shape::Circle(r) =>`; formatting matches — `Color::Red`,
  `Shape::Circle { r = 3 }` — in `run`, `jit`, and `fortis graph`. Dot
  syntax is removed: `Color.Red`, `Shape.Circle { ... }`, and
  `Shape.Circle(r) =>` emit `E2015` hinting `::`. Using `::` on a
  non-enum (`p::x`) emits `E4011`.
- fix: Comma-separated `Outcome<T, E>` (familiar from other languages)
  now reports `E2015` "`Outcome` was removed", matching `Outcome<T !
  E>`; previously it reported `E2001` "expected `!`".

## 2026/11/20

- fix: `state.n += 1` inside a mutating method: native codegen freed the
  receiver inside the method body — `jit` printed garbage and crashed
  with I1003 "freed twice", whereas `state.n = state.n + 1` worked.
  Compound assignment expands to its full form, so the LHS read overlaps
  the write; ownership analysis mistook field replacement for a new
  owning value. Replacing a part no longer transfers ownership.
- fix: `main<T>()` now reports `E3008`, like all `main` signatures other
  than `main()`; previously checking accepted it, `run` executed it, and
  `jit` reported "no entry point".
- fix: Duplicate words in a contract list (`(io, io)`, `(pure, pure)`)
  now report `E3003` "`io` is already in the list"; previously the
  message referred to a module surface ("is in the face").
- fix: Expected types now flow into literal expressions: `x as i8 = 1 +
  1;`, `y as f64 = 1 + 2;`, calls `f(2 * 3)` taking `i8`, and `a as ~i8 =
  1 + 1;` were previously rejected because `1 + 1` defaulted to `int`.
  The left operand of an arithmetic operator now inherits the expected
  numeric type; the right operand still takes the left's type. The hint
  "a literal on the left becomes `int`" remains where no numeric
  expectation exists: `print(200 + a)`, `200 + a > a`.
- fix: Empty maps now print as `Map {}`, matching empty lists `[]`;
  previously they printed `Map {  }` with two spaces, in `run` and `jit`.
- fix: A keyword in variable-name position reports `E2004` naming that
  keyword even at statement start: `if as int = 1;`, `return as int =
  1;`, and `shadow as int = 1;` previously emitted `E2001` or blamed
  `as`.
- feat: On a view-query result (`~Ref<string>`), `.or("none")` and
  `.or_else { "none" }` now accept a plain literal without interpolation:
  it yields a view into the program image with no allocation and no
  binding. An interpolated literal emits `E4001`, noting it is built at
  runtime.
- feat: `empty`, `discard`, and `present` are no longer keywords — they
  are ordinary identifiers; the closed list now has 25 keywords: `as mut
  shadow true false if else while for in break continue return match enum
  arena create atomic emit use surface test scenario assert invariant`.
  Absence arises only at a decision point, always with a cause: entry
  precondition `requires(cond)` on a function returning `~T` (when false,
  the body is skipped and `R1020 ContractUnmet` is returned; non-`~`
  return gives `E6017`; statically false condition gives `E6018`),
  `.when` on any value with a pure predicate (`E6002`), collection
  queries, unset fields (`Node { v = 1, next~ }`, `R1021 FieldUnset`),
  and explicit place release (`node.next~;`, `R1022 LetGo`).
- feat: Trailing `~` after an expression is an end/drop statement:
  `half(4)~;` intentionally discards the result; `place~;` empties a `~T`
  place and frees its value. Space before `~` gives `E2018`; non-optional
  targets give `E4039`; void calls give `E7009`.
- feat: Discarded absence is now an error `E7010` (previously warning
  `W3003`); overwriting an unread absence also triggers `E7010`.
- feat: Causes explain why a value is absent: `failed: v > 10` for
  `.when`, `no x where x > 5` for `.find`, `requires(n % 2 == 0) in half`
  for preconditions, `unset: next on Node` for fields, and `released:
  n.next` for dropped places. The suffix `; received: file:line` names
  the first call that propagated the absence outward.
- feat: There is no program-visible cause type: `.or_else { ... }` takes
  no parameter (`E4008`); the cause is formatted with `{~}` in strings
  inside `.or_else`, `~` / `b as ~T` arms, rollback blocks, and
  `.or_stop` messages; outside those places it gives `E4038`. Equality on
  type parameters is no longer prohibited.
- feat: `match` on `~T` destructures layers: `v as T`, `b as ~T`, `~`;
  incomplete matching gives `E7001`. Each arm is an expression or a block
  yielding a value.
- feat: `.or_stop` accepts any string; the message is evaluated only on
  trap, printing `empty because: ...` alongside the cause. Runtime adds
  the symbol `fortis_trap_because`.
- feat: Rollback blocks `~{ ... }`: armed at the top level of a function
  returning `~T` and run in reverse order on every subsequent empty exit
  (`E5022`, `E5023`, `E5026`). Reversible inserts `push~` and `put~` are
  automatically undone by the compiler (`E5024`, `E5025`, `E5027`).
  `E5024` also catches a place passed as `MutRef` after a reversible
  insert: the callee may mutate it without `~`, so undoing on an empty
  exit would silently revert its change.
- feat: `std::io::line` now returns `~(~string)`: outer absence means
  EOF, inner absence means line exceeded the limit or invalid UTF-8.
- feat: Querying through a view yields a view: `get`, `at`, `first`, and
  `last` on `Ref<...>` with memory-owning elements return `~Ref<V>`; the
  source stays borrowed while the view is alive (`E5020`).
- feat: Better hints: `E4013` suggests `next~` for an omitted `~T` field;
  `E4001` on bare `return;` in a `~T` function names the three absence
  sources.
- chore: Removed `R1013 NoValue` and `E4031 empty_type_unclear`; `E4017`
  no longer mentions comparing against `empty`.
- fix: Queries through references (`p.get(k)` on `Ref<Map<...>>`, and
  `at`, `first`, `last` on `Ref<List<...>>`) now capture the cause
  location just like owned queries. Previously the interpreter printed
  "at an unknown place" and native codegen reported another site's cause.
- fix: Native codegen: empty recursive fields allocate nothing; `?.` on a
  `~Node` field does not steal it from the owner; `put` via `MutRef` does
  not leak the old value; `.or_return()` propagates the actual incoming
  absence; a name under `.or(name)` stays alive until the result is read
  (`x.or(s).len()` previously read freed memory); querying an owned
  receiver moves the element out rather than returning a view (previously
  `.or` dropped the fallback or double-freed).
- fix: Field defaults that construct their own type directly or via other
  struct defaults (`next as ~Node = Node {}`) now fail with `E4040` at
  declaration time, checking both branches of conditionals. Previously
  `check`, `cost`, `run`, and `jit` overflowed the stack.
- fix: `fortis build` on Windows links `synchronization.lib`: the runtime
  calls `WaitOnAddress` and `WakeByAddress*`, and without it linking
  failed with `LNK1120` when the environment did not supply the library.

## 2026/11/13

- chore: Tree-walking execution (`fortis run`) is faster on calls and
  loops: 23.7M recursive calls 29.0 → 21.4 s, summation loop 12.3 → 9.6 s.
  Frames and scopes are pooled instead of allocated per call, branch, and
  iteration; runtime name/type tables use fast hashing; `~` substitution
  lookup skips the table when the program has no substitutions. Results
  and traps are unchanged.
- feat: Native `jit`, `object`, and `build` run LLVM's `default<O2>`
  pipeline before instruction selection and register allocation. Program
  results and traps are unchanged; `fortis llvm` still prints the
  unoptimized generated module.
- chore: Printing an enum variant reads `Type.Variant` from the name table
  by tag and emits branches only for payload variants. A 65,537-variant
  enum now finishes in seconds under `fortis jit`.
- fix: Reading a field of a temporary entity now frees the entity:
  `print("{Counter(7).n}")` under `jit` ended with `I1004` "machine code
  left 1 blocks unfreed at exit" — the temporary object block stayed in
  the heap. The read field moves to the reader, its slot is zeroed, and
  the remainder is freed immediately, matching temporary structs. Named
  entities did not leak.
- feat: Constructor `make` is a contract-bound function that declares its
  return type and returns a literal of its own type: `make(id as int, name
  as string) as State { State { id = id, name = name } }`. The return type
  must be `State` or `~State`; any other or missing type gives `E4037`. A
  self-type literal is valid only as the return value of its own `make`
  (body tail or `return` argument); anywhere else it gives `E4034`. There
  is no receiver in `make`: using `state` fails with `E3001`, hinting to
  build the value with a literal. Completeness is enforced by the literal:
  missing required field gives `E4013`, duplicate field gives `E4014`;
  non-`mut` fields are set by the literal. Early empty exit
  (`.or_return()`) requires `as ~State` — otherwise `E4006`, so the call
  type `T(...)` is visible in the signature rather than inferred from the
  body. The old `make(...) { state.f = ...; }` form is rejected.
- feat: Removed constructor field-filling rules ("the constructor does not
  fill field", "field is not filled in (yet)", and first-write permission
  for non-`mut` fields), replaced by the literal rule.
- feat: Fields explicitly listed in `make`'s literal no longer evaluate
  their default expression; previously `make` received default-initialized
  fields and overwrote them. Omitted fields still evaluate their default
  on every construction, and their effects propagate to `T(...)`.
- feat: Implicit return. The last expression of a function or method body
  with a declared return type, written without `;`, is returned: `add(a as
  int, b as int) as int { a + b }`. Its type is checked against `as`, just
  like `return`; `return` remains for early exits. Ending a typed body
  with `a + b;` still gives `E4028`, now hinting to drop `;`. In a void
  body, a trailing expression without `;` gives `E2001` hinting to add `;`
  or declare a return type. `if` branches and loop bodies do not take a
  tail value: omitting `;` there gives `E2001`.
- fix: `if` branches and loop bodies inside a step or arena block used to
  accept a trailing expression without `;` and execute it silently. Now
  this is `E2001`, matching elsewhere: only the block itself may end with
  a value.
- fix: A cell message as the last statement in a step or arena block now
  requires `;`: `c.drain()` and `c.post()` before `}` without `;` give
  `E2001`. Previously `;` was silently optional even though the message
  did not become the block's result.
- fix: `fortis build` searches for `fortis_runtime.lib` upward from the
  running compiler directory — both in it and in its `deps/` — rather than
  only next to the binary. Previously compilers placed deeper than the
  profile directory (such as cargo test binaries) failed with `E0006`.
- feat: Method and constructor receivers are named `state`, not
  `receiver`: `state.n = state.n + 1;`. Inside `struct`, `entity`, and
  `cell`, the self type is `State` (in signatures `as State`, field types
  `next as ~State`, literals `State { ... }`, and calls `State(...)`); for
  generic `Box<T>` it denotes `Box<T>`. Diagnostics display the actual
  type name. Using `State` or `State<T>` outside a declaration gives
  `E3006`.
- feat: `state` and `State` cannot be declared anywhere — not as a
  function, type, field, method, parameter, variable, or step parameter:
  `E3006` names what may not use that identifier. Previously only a
  `receiver` parameter was rejected.
- chore: Native codegen copies bytes with LLVM's `llvm.memcpy` instead of
  a byte loop, zeroes arena storage with `llvm.memset`, and counts UTF-8
  characters for `.len()` eight bytes at a time (`ctpop`). Pre-run
  verification no longer rejects LLVM intrinsics as bodyless functions.
  Outputs are unchanged; string concatenation under `jit` beats the
  interpreter, and `.len()` on long strings is several times faster.

## 2026/11/12

- feat: Native codegen allocates strings and `~string` in arenas: `w as
  Span<string> = a.alloc(name(i));`. Cost matches the interpreter: string
  bytes (minimum 1); `~string` adds 1 byte, empty costs 1; exhaustion traps
  with `ArenaExhausted` at the same site. Each string owns a heap block
  linked into the arena list and freed when the arena ends. `get` and
  `copy_out` return copies so read strings outlive the arena. Previously
  `jit` rejected this with `E9005` "a value of varying cost in an arena is
  not generated yet"; structs and variants holding strings in arenas are
  still rejected with `E9005`.
- feat: Backslash escapes in string and char literals: `\"`, `\'`, `\\`,
  `\n`, `\t`, `\r`, `\0`, `\{`, `\}` for literal chars, and `\u{...}` for
  Unicode scalar values (`"100\u{A0}pts."`). The set is closed: unknown pairs
  give `E1007` (`"a\qb"`, `"\x41"`); invalid or unbraced code points give
  `E1008` (`\u{D800}`, `\u41`). A trailing backslash continues a line onto
  the next, omitting the newline and leading indentation. Previously
  backslashes were literal characters: `"\u{41}"` parsed as `\u` plus
  interpolation `{41}`, and `'\n'` gave `E1005`.
- fix: An escaped quote inside a nested string interpolation no longer
  terminates the interpolation: `"{f("a\"b")}"`.
- feat: Compiler inspection outputs (`parse`, `graph`, `live`, `regions`, and
  `free`) now print in English, matching diagnostics, help, `cost`, and
  `const`: one uniform language for all compiler output (`function main`,
  `block 0`, `goto block 1`, `return r7`, `needs`, `ends`, `free`). Body
  kinds print as `function`, `method`, `constructor`, `test`, and `scenario`.
- fix: Internal lowering names (`place`, `parked`, `branch`) are now
  identified by numeric ID rather than spelling. Previously a user variable
  with the same name was mistaken for an internal slot: a string named
  `place` was treated as a loop counter in native codegen, rejecting `.len()`
  and leaking its memory.
- fix: Type, enum, and constant names share no namespace with anything else
  in the program, including functions: collisions report `E3002` on the
  second declaration ("`F` is already declared as a function"), leaving the
  first in effect. Usage sites cannot disambiguate kinds (`F()` may construct
  a type, `F.V` may read a constant field), and module surfaces held one
  entry per name: a private function could be called via an exported constant
  of the same name, or an exported function blocked by a private enum.
  Different modules may still share function names. On collision, surface
  checking is skipped to avoid cascading errors.
- fix: Module surface: a private type from another module inside an exported
  enum variant payload is now rejected (`E8003` in the enum's file), matching
  struct fields; previously it leaked out and its fields could be accessed
  externally.
- fix: Module surface: a private enum name at the base of a data-bearing
  pattern `Secret.X(n)` is checked like a payloadless one; every unresolved
  bare name is checked.
- fix: Module surface: declaring a variable of a private type inside an arena
  body or step block is now rejected just like in a function body: `s as
  ~Secret = empty;` already references the private type even with no value.
- feat: Module paths use `::` in `use` as well: `use shop::cart;`. `use
  shop.cart;` is removed and emits `E2015` with a hint, while still loading
  the module to prevent error cascades. Dots are now only for fields and
  methods on values.
- feat: Modules are identified by full path, with the last segment as their
  short name. Two modules may share a short name (`shop::cart` and
  `bank::cart`). `E8012` now fires at an ambiguous short-name call site and
  suggests the full path; it no longer fires on `use`.
- feat: Qualified module calls support arbitrary path depth:
  `shop::cart::total()`. The last segment is the function; everything before
  it is the module path.
- feat: Built-in standard library `std`: modules written in Fortis and
  embedded into the compiler. No `use` is required — `std::...` names the
  module directly; `use std::io;` introduces the short name `io`. Any local
  `std/` directory next to the program is ignored.
- feat: `std::io::line(bytes(N))` reads a UTF-8 input line up to `N` bytes
  without its newline, returning `~string`. Absence carries a cause: `R1017
  EndOfInput`, `R1018 LineTooLong` (remaining line bytes are discarded),
  `R1019 NotUtf8`. `\r\n` is trimmed; an empty line is a valid value.
  Interpreter and native codegen share one implementation; the runtime ABI
  grows to seven symbols, adding `fortis_read_line`.
- feat: The `read_line` primitive is visible only inside `std` files; calling
  it from user code gives `E8013`.

## 2026/11/10

- feat: Compound assignment operators: `x += y`, `-=`, `*=`, `/=`, `%=`,
  `&=`, `|=`, `^=`, `<<=`, `>>=` — strictly `x = x op y`. The parser
  desugars them to ordinary assignment with the operator, so types,
  checked arithmetic, `mut` permissions, and native codegen match the
  full form; the left-hand side is evaluated twice, just like the full
  form. Previously `x += 1` gave `E2001 expected expression, found =`.

## 2026/11/09

- feat: `fortis --help` and bare invocations now print commands in a
  column with a one-line description of what each command does or
  prints. The flat list of names was replaced by the table; the
  command set is unchanged.

## 2026/11/08

- feat: Cell messaging is now a pipeline link rather than a prefix
  keyword: `c.post().handler(args);` instead of `post
  c.handler(args);`, `c.ask().query(args)` instead of `ask
  c.query(args)`, and `c.drain();` instead of `drain c;`. Chains
  continue directly without parentheses: `acc.ask().take(30).or(0)`.
  `post`, `ask`, and `drain` are no longer keywords; the old syntax
  emits `E2015` with migration hints. Semantics are unchanged, and
  closed-cell traps report the operation in its new spelling:
  `w.post().bump()`.
- chore: The runtime poisons freed blocks with `0xDD` across their full
  size: use-after-free previously saw stale bytes and went unnoticed,
  whereas now native output diverges from the interpreter. Block
  tracking records allocation size.
- fix: Native codegen moves values retrieved from temporary maps: `get`
  and `[]` without a binding previously read from an already-freed map,
  and `.or` with a fresh default rejected it with `E9005`. The found
  entry's slot is zeroed before freeing the map, and the reader frees
  the value (`print`, concatenation, `.len()`, `.or`).
- fix: Native codegen used to free a binding before all reads finished:
  `print("{g} {g.len()}")` freed `g` after `g.len()` while
  interpolation still read `{g}`; `print(x.or("none"))` freed the
  string inside `x` before printing. Bindings now stay live through
  every subsequent read and view over them, including results of `.or`,
  `.or_stop`, `.when`, `get`, `first`, `last`, and `at`. Earlier
  outputs matched only by luck; poisoning caught regressions in
  `list_basics` and `leetcode/0013_roman_to_integer`.

## 2026/11/07 — 0.0.51

- feat: Numeric conversions are methods named after the target type:
  `to_i8` ... `to_i128`, `to_u8` ... `to_u64`, `to_f32`, `to_f64`,
  and `to_decimal`. Infallible widening returns the value directly
  (`b.to_i64()` on `byte` gives `int`); narrowing returns `~T`, empty
  with an overflow cause (`n.to_i8()` for 200). Float/decimal to
  integer truncates toward zero; integer/decimal to float rounds to
  nearest; `f64` to `f32` returns `~f32`. No conversion exists from
  float or decimal to decimal (`E4012`). Both `run` and native
  codegen match; 128-bit conversions are emitted inline without
  helpers like `__floattidf`.
- feat: The `E4018` hint for two numeric types now names a lossless
  conversion method: "`.to_i64()` turns the `i32` one into `i64`: it
  always fits"; if none exists, both options are listed. Previously
  it said "the language has no casts: declare both of one type".
  Other types keep "declare both of one type". `E4001` in numeric
  declarations gains a second note mentioning the conversion method.
- feat: Map keys with custom equality are supported natively:
  `decimal` keys compare by value; lists, maps, structs containing
  them, and `~T` compare structurally. String, integer, and bool keys
  compare inline; everything else uses the general `==` equality
  helper. Decimal keys, like decimal `==`, require a trap site,
  tracked at the call. Previously `jit` rejected any key beyond
  string, int, bool, or plain structs of those with `E9005`
  "unsupported key type in map".
- fix: Moving a binding inside a `while` condition is now rejected
  with `E5001` "value was moved; name still needed", just like inside
  the loop body: the condition runs before every iteration and on
  exit. Checking now walks the condition together with the body on
  each pass. Previously it checked the condition once, and `jit`
  double-freed a moved temporary string (`I1003`).
- fix: Moving an outer binding inside a `.find` block is now rejected
  with `E5001` "value was moved; name still needed", just like inside
  a loop body: `.find` invokes the block for each element, so a
  binding moved on one element is gone on the next. Checking now
  visits the block twice like a loop body and catches the second
  pass. Previously this move slipped past checking.
- fix: Map queries free temporary keys and temporary maps:
  `m.get("{1}k")`, `m["{1}k"]`, `"{1}k" within m`, and
  `mkm().get("k")` under `jit` ended with `I1004` "left blocks
  unfreed" — the temporary key and map stayed on the heap.
  `.is_empty()` on a call result now frees it just like `.len()`.
- fix: `.or` over a field or element of a temporary owns the inner
  value, just like over a returned `~T`: the owner ended at the read.
  Previously the inner string leaked (`I1004`) in `mk()[0].or("no")`
  and `mk().o.or("no")` on a `~string` field of a temporary struct.
- fix: Extracting a part of a temporary struct or list frees the
  parent: reading a temporary struct field moves that field out and
  frees the remaining owning fields using layout ownership info. `s
  as string = mk().y` is no longer `E9005` "taking a part of a part",
  and `print("{mk().y}")` and `mk()[0]` no longer leak (`I1004`): the
  read element slot is zeroed and the read frees the entire list. A
  part of a temporary is itself temporary, freed by its consumer.
- feat: Native codegen implements shallow `.copy()` on enums: with or
  without payloads, nested, in struct fields, in list elements, and
  thus on structs containing them and `~E`. Enums reaching native
  codegen are flat: copying reproduces the same bytes and tag. Owning
  enums are still rejected with `E5016`. Previously `jit` failed with
  `E9005` "method `copy` on this type is not generated yet".
- feat: Native codegen implements shallow `.copy()` through
  `MutRef<T>` for strings, structs, enums, and `~T` over them: the
  value is loaded through the pointer and copied by its ownership
  layout. Previously `jit` failed with `E9005` "list of unknown
  items".

- fix: Writing a field through `MutRef<T>` now frees the old field
  value: `h.f = [3]` inside a function taking `h as MutRef<H>` ended
  with `I1004` "left 2 blocks unfreed at exit" for every
  memory-owning field kind. The field ownership kind now comes from
  the struct layout rather than the argument value (a reference
  argument has no kind). Direct `h.f = ...` writes did not leak.
- fix: Step failure frees the source value even when the result flows
  directly into another step or `.or`: `m.when { |v| no() }.or(B)`
  under `jit` ended with `I1004` — nothing freed `m` along the
  failure path. The same applied to two-step chains with `.when` in
  either position. When bound to a name first, the failure path did
  not leak.
- fix: Interpolating into a value frees temporaries computed for it:
  `s as string = "{name()}"` under `jit` ended with `I1004` — the
  block returned by `name()` leaked at exit. `print` with the same
  interpolation already freed it.

## 2026/11/06 — 0.0.50

- feat: `fortis build file.ft` builds an executable
  alongside the source file, linking the object with the
  static `fortis_runtime.lib` of the same profile as the
  compiler so it runs without `fortis_runtime.dll`. Targets
  Windows MSVC x64 only, invoking `link.exe` from Visual
  Studio 2022 and its/Windows SDK libraries. Missing tools
  or linker failure report `E0006` with a hint or linker
  output (exit code 1). Other targets fail with the same
  code. `fortis object` is unchanged.
- feat: Native codegen implements `.or` over a borrowed value with a
  fresh default whose result is shallow-copied: strings
  (`words.at(5).or("{k}b")`), `~string`, and maps with non-owning
  keys and values (`mm.get(1).or(Map())`). The result copies the
  found value and frees the default on that path. Previously `jit`
  failed with `E9005` "`.or` with a default of its own over a
  borrowed value"; only lists without owning elements had byte
  copying.
- feat: Native codegen implements shallow `.copy()` on `~T`:
  `~string` (tag plus string copy when present), `~int`, `~Rect`,
  and other non-owning types. Previously `jit` failed with `E9005`
  "method `copy` on this type is not generated yet".
- feat: `fortis --version` and `-V` print `fortis` and the version
  number (`fortis 0.0.N`) on one line and exit with code 0. The
  version comes from `[workspace.package].version` at build time.
  Like `--help`, the flag responds immediately regardless of other
  arguments. Previously it failed as an unknown flag (`E0004`).
- feat: Native codegen evaluates non-literal field defaults (`x as
  int = next();`): each field gets a zero-argument function
  `Type.field=` invoked on every construction so side effects repeat
  just like in the interpreter, for both struct literals and
  constructors. Previously `jit` failed with `E9005` "this field
  default is not generated yet". Generic types instantiate one
  default function per monomorphization (`Box<string>.n=`), and its
  return type may contain `T` (`slots as List<~T> = [empty,
  empty];`), queued alongside generic functions. Literal defaults on
  generic types are also emitted now; previously they failed with
  `E9005` too.
- feat: Native codegen supports self-referential structs via `~`
  (`struct Node { v as int; next as ~Node; }`) and mutual cycles
  through other structs: fields reside in heap blocks like recursive
  enum payloads and are built, read, moved, overwritten, compared,
  and freed. Previously `jit` failed with `E9005` "values of type
  `Node` are not generated yet".
- feat: Native codegen supports arbitrary `~` nesting: `~(~(~int))`,
  `~(~(~(~int)))`, `~(~(~string))`. Previously a third layer failed
  with `E9005` "the result type is not generated".

- feat: Native codegen builds SSA directly for bindings that do not
  need a memory address: writes bind the current value, reads use
  it, and phis are placed at merge points. Stack slots remain for
  addressable bindings (any method, field, index, or inner take
  reads through the address) and constructor receivers. `fortis
  llvm` now prints values and phis instead of allocas, loads, and
  stores; `run`, `jit`, and `object` behavior is unchanged.
- feat: `fail` and `try` are no longer keywords. The closed list has
  30 words: `as mut shadow true false if else while for in break
  continue return match empty enum discard arena create post ask
  drain atomic emit use surface test scenario assert invariant`.
  `fail` and `try` are ordinary identifiers: `fail as int = 1;` and
  `try as int = 1;` declare variables (previously `E2015` and
  `E2004`). Removed forms are recognized by the token immediately
  following — `fail E.X;`, `fail` as an arm result, pattern `fail
  E.X =>`, `try { ... }`, `try f()` — and emit the same `E2015`
  message. `try f()` emits one diagnostic instead of two (previously
  `E2015` followed by `E2001` about a missing `{`).
- feat: A single-name pattern `fail =>` compares against the
  variable `fail` like any variable pattern; previously it emitted
  `E2015`.
- feat: Native memory layout matches the sizing model (`fortis
  layout`, `Layout`). `decimal` is 20 bytes: `<{ i128, i8, [3 x i8]
  }>`, mantissa, scale, and 3 padding bytes (previously 17). Variant
  tags up to 256 variants are `i8` with payload starting at byte 1
  (previously `i32` with payload at byte 4; wider tags below).
  Single-variant enums have no tag, payload at offset 0: `enum Only
  { One(n as int) }` is `<{ [8 x i8] }>`, 8 bytes. Struct fields
  after decimals or variants, list elements, and `~T` slots shift
  accordingly. Old object files (`fortis object`) are incompatible
  with the new layout.
- feat: Variant tags scale with variant count identically in the
  sizing model (`fortis layout`, `Layout`) and native codegen: 1
  variant — no tag; up to 256 — 1 byte (`i8`); up to 65,536 — 2
  bytes (`i16`); more — 4 bytes (`i32`). Layout changes for enums
  with >256 variants: `fortis layout` previously printed 1 byte and
  now prints 2 or 4, shifting subsequent struct fields. `fortis
  llvm`, `fortis jit`, and `fortis object` lay out and execute these
  enums just like `fortis run`; the `E9005` rejection is gone.

- fix: Native codegen implements `.or` with a fresh default over an
  owned step result (`.when`, `.then`, `.with(...).then`, `?.`) even
  when the result is only read: lists, strings, structs. Step
  results pass to `.or` without copying; borrowed results are still
  byte-copied or rejected by `E5016`, and named defaults stay with
  their owner. For `.with`, the first argument is also freed when
  the second receiver is empty; previously that path leaked its heap
  blocks.
- fix: Native codegen stores step results into `~(~T)` bindings as a
  wrapped layer. `found as ~(~int) = xs.find { |x| x.or(0) > 2 }` on
  `xs = [1, empty, 3]` printed `0` instead of `3` via
  `.or(empty).or(-1)`, and `r as ~(~int) = a.then { |v| b }` with `a
  = 5`, `b = empty` printed `7` instead of `-1` via `.or(7).or(-1)`:
  the found element and block result took the same path as a skipped
  receiver's absence, keeping only the tag and 8 bytes of payload.
  `.when`, `.or_else`, `.with`, `?.`, `.or_return()`, and steps
  whose `~T` result is stored into `~(~T)` failed similarly; strings
  leaked heap blocks (`I1004`). The graph now marks step writes as
  value vs propagated absence with the full step span
  (`Graph::stepped`), so native codegen wraps values and forwards
  absences. `.find` into `~(~(~T))` previously failed under `jit`
  with `I1004` "is not an integer" because loop index/check received
  the step's layer flag.
- fix: Native codegen iterates lists of any element kind. The `for`
  loop counter stepped on the element binding's span and took its
  sum kind from there: for `List<~int>`, `List<~string>`,
  `List<~(~int)>`, and `List<~P>`, addition ran as `~T`, leaving the
  index stuck so `jit` printed the first element forever — `for x in
  xs { print("{x.or(0)}"); }` on `[1, empty]` printed `1` repeatedly
  instead of `1` then `0`. On `List<decimal>`, `jit` failed with
  `I1004` "no site for R1001". The counter and step are now always
  integers, matching `run` across `break`, `continue`, `return`,
  nested loops, and `R1010`.
- fix: Native codegen no longer double-frees values viewed by two
  names after a step. `x.when { |v| v.len() > 1 }` on
  `~List<string>` and `b?.tags` read twice trapped under `jit` with
  `I1003` ("freed twice or never allocated") while `run` succeeded.
  `.when`/`.find` parameters, read-only `?.` branches, and
  `argument` over it now borrow without owning: the owner frees and
  viewers keep it alive until last read. The receiver pre-written
  into the result slot before `.then`/`?.` acts as the empty
  fallback; on the present path it is no longer freed (fixing `y as
  ~List<string> = x.then { |v| v }` and `t as ~List<int> =
  b?.tags`). A field taken via `?.` is zeroed in the receiver slot
  while the receiver frees the rest. An `argument` holding a
  computed owning value awaiting `?.` is freed: `make()?.tags` used
  to leak the rest of the struct (`I1004`). A temporary stored in a
  binding is not freed by its reader: the middle operand of `a <
  mid() < c` was previously freed after the first comparison and
  again by the binding.
- fix: `.when` and `.find` parameters cannot be moved: the predicate
  inspects the value while the value flows to the step result.
  `x.when { |v| take(v) }` fails with `E5015` — "`v` only looks at
  the value the step asks about: the value stays with the answer".
  Previously checking allowed it, `run` executed it, and `jit`
  double-freed it (`I1003`). Reading and shallow copying the
  parameter remain allowed.
- fix: `.or` over a borrowed value with a fresh default whose result
  is only read is rejected with `E5016` when a single word cannot
  copy it: `names.at(0).or(["b"]).len()` on `List<List<string>>`,
  `m.get(k).or([...])`, a `~List<string>` field or binding,
  `b?.tags`, `.find { ... }`, a struct with a string, or an entity.
  Message: "the answer of `.or` would be a copy: one word does not
  copy `List<string>`"; hint: "name the default, `spare as
  List<string> = ...;`, and ask `.or(spare)`". Otherwise the result
  would be sometimes borrowed, sometimes owned, requiring a deep
  copy that `.copy()` does not provide. Previously checking allowed
  it, the interpreter ran it, and `jit` rejected it with `E9005`.
  Strings and lists of non-owning elements are byte-copied and
  remain allowed.
- fix: `.or`'s default moves wherever the result moves: `got as
  List<string> = x.or(spare);` also moves `spare`, so reading
  `spare` afterward gives `E5001`. Previously `spare` was only read:
  the interpreter aliased `got` and `spare` so `got.push(...)`
  mutated `spare`, while `jit` double-freed it (`I1003`).
- fix: Native codegen: a named default in `.or` whose result is only
  read (`print(x.or(spare))` on the last read of `spare`) is freed
  by its owner. Previously the read counted as a move, leaking the
  list and failing `jit` with `I1004`. A moved default is freed on
  the path where the value was found.
- fix: The `E5001` and `E5015` hint for `~List<int>` and `~Map<...>`
  now recommends a reference rather than `.copy()`: only strings
  support shallow copy under `~`, so suggesting `a.copy()` led to
  `E5016`.
- fix: Enum checking is no longer quadratic in variant count:
  duplicate names are tracked in a set. A 65,537-variant enum took
  ~25 s in `fortis run` and ~55 s in `fortis jit`; now both finish
  in a few seconds.
- fix: Native codegen: a struct literal wrapped in `~` (`r as ~P = P
  { x = 1 };`) initializes omitted field defaults. Previously the
  field was uninitialized, so `jit` disagreed with `run`.
- fix: Native codegen: a constant in a `~T` position (`return
  START;` in a function returning `~int`) now receives its value.
  Previously `jit` failed with "constant START has no value".
- fix: Native codegen: a value computed solely for equality
  comparison (`a == P { ... }`, `s == "{1}a"`) is freed after the
  comparison. Previously the block leaked and `jit` failed with
  `I1004`.
- fix: Native codegen: `x.or(...)` whose result is not stored
  (`print(x.or(""))`) leaves ownership with the owner. Previously
  the read counted as a move, so reading the name twice double-freed
  it and crashed `jit` with `I1003`.
- fix: Native codegen: freeing a heap-allocated field builds its
  helper from layout ownership info. Previously, for a struct cycle
  whose type never appeared on a named binding, the free helper had
  no body and the LLVM module was rejected.
- fix: A type containing itself by value is rejected with new code
  `E4036` (`type_holds_itself`): a struct field of its own type
  (`struct Node { next as Node; }`), cycles through other structs
  and enums, generic instantiations (`Box<Node>` inside `Node`), and
  enum variants `X(n as E)` inside `E`. Previously `check` accepted
  these declarations and `jit` failed with `E9005`. Indirection
  through `~`, lists, or entities is not a cycle.
- fix: `.found()` and `.all()` on lists whose elements own nested
  storage (`List<~string>`, `List<~List<int>>`, optional entities)
  are now rejected with `E5016`, matching `.copy()`. Previously
  checking allowed them and the interpreter aliased nested lists, so
  mutating the collected list mutated the immutable original.
- fix: Shallow `.copy()` on a struct recursive through `~` (`struct
  Node { v as int; next as ~Node; }`, `b.copy()`) is now rejected
  with `E5016`, matching recursive enums. Previously copying
  succeeded and shared the tail with the original.
- fix: `discard` over a pipeline step whose block produces no value
  (`discard x.then { |v| k = v; };`, with or without `.or_else`) now
  lowers to the graph as a statement step. Previously lowering
  stalled and rejected the body with `E5021`.
- fix: `?.` and `.or_return()` over a reference to `~T` (`view as
  Ref<~Rect> = f.ref(); view?.width`) are rejected with `E5015`:
  "what is behind `view` stays with its owner", hinting
  `view.copy()` or, when shallow copy is unsupported, `view.then {
  |v| ... }`. Previously this emitted `E4007` about an
  always-present value.
- fix: Indexing into an arena span to write (`buf[1] = 7` on `buf as
  MutSpan<int>`) now reports `E4025` with the note "a view is
  written with `.set(i, v)` and read with `.get(i)`" whether or not
  the binding is `mut`. Previously without `mut` it gave `E5005`
  suggesting `mut`, which fixed nothing. Reading `buf[1]` gives the
  same note instead of "lists and maps have places".
- fix: `E5016` on shallow-copying a self-referential type (`next as
  ~Node`, or lists of them) now calls out the cycle: "`Node` holds a
  `Node` inside: one word would copy every link", hinting "look at
  it through a reference, or build a new value from its parts".
  Previously the hint advised copying nested strings and lists one
  by one, hitting the same cycle.
- fix: `E5001` and `E5015` hints no longer suggest `.copy()` where
  shallow copying would be rejected (types with nested storage or
  cycles): "one word does not copy `Holder`: look at it through a
  reference, `view as Ref<Holder> = h.ref();`". Behind a reference,
  they suggest `.then`. Across a cell boundary, references are not
  suggested: arguments say "build a new value for each letter" and
  handler replies say "build a new value from its parts".
- fix: The `E5005` note on a `mut` method of a value type now reads:
  "a method of a value only reads it: return a new value, or make
  the type an `entity`". Previously it spoke of mutating a copy.
- fix: `E4018` gives syntax-specific hints: `flags & mask > 0` says
  "`>` binds tighter than `&`: put the `&` in parentheses, `(a & b)
  > c`"; a left-hand literal `200 + a` with `a as u8` says "a
  literal on the left becomes `int`: put it on the right, or name
  it, `k as u8 = 200;`". Previously both advised declaring both
  operands the same type.
- fix: `E4029` in `test` and `scenario` now says "a check gives no
  result", noting "drop the value: `return;`". Previously advising a
  type after `as` caused a parse error.
- fix: `E5018` on a `Ref<T>` parameter of a cell handler or
  constructor now says: "a reference does not cross into a cell:
  `Ref<Shared>` would reach the sender's place", noting to declare
  the parameter `Shared`. Previously the message said references
  belong in declarations and parameters — which it already was.

## 2026/11/03 — 0.0.49

First changelog entry: state of the language
and tooling as of this date. Earlier snapshots
were unnumbered.

**The `fortis` tool**

- feat: Invocation `fortis <command> <file.ft> [flags]`. Commands:
  `lex`, `parse`, `check`, `cost`, `run`, `test`, `graph`, `const`,
  `live`, `regions`, `free`, `layout`, `llvm`, `jit`, `object`.
- feat: `run` executes via the tree-walking interpreter, `jit` compiles
  native code via LLVM, and `object` writes an object file next to the
  source (runtime symbols are resolved by the linker).
- feat: `test` runs `test` and `scenario` items in a file and prints a
  summary per check; `run` skips them.
- feat: `cost` shows where the program requests memory; `const` shows
  compile-time evaluation results; `live`, `regions`, and `free` show
  liveness, region lifetimes, and deallocation points; `layout` shows
  declared type layouts; `graph` and `llvm` print the CFG and LLVM IR.
- feat: Flags may appear anywhere: `--format human|short|json`,
  `--allow`, `--warn`, `--deny`, `--forbid <rule>`, `--deny-warnings`,
  `--config <path>`, `--help`.
- feat: `fortis --explain <CODE>` prints the title, explanation, and a
  code example (including for removed codes).
- feat: Exit codes: 0 — success, 1 — compilation failed, 2 — invalid
  invocation, 101 — runtime trap.
- feat: Diagnostic channels: `E` — error, `W` — warning, `I` — internal
  compiler error, `R` — runtime trap cause. Every code has an
  explanation. One error produces one message; up to 100 errors and 100
  warnings are shown, with a summary line for the remainder.
- feat: Warnings `W1001`–`W1004` (unused), `W2001`–`W2002` (unreachable,
  unconditional recursion), `W3001`–`W3004` (constant condition,
  self-comparison, lost absence, unconditional trap). Rule levels are
  set via flags or `fortis.lint`, discovered upward from the input
  file's directory. `unconditional_trap` (`W3004`, literal division by
  zero) defaults to an error.

**Lexing and syntax**

- feat: Closed set of 32 keywords: `as mut shadow true false if else
  while for in break continue return match empty enum fail try discard
  arena create post ask drain atomic emit use surface test scenario
  assert invariant`. `fail` and `try` are reserved; their forms are
  removed.
- feat: Unicode letter/digit/`_` identifiers. Nested block comments.
  Numeric separator `_` and decimal suffix `d`.
- feat: Interpolated strings `"{expr}"`; each interpolation holds one
  expression with no block step (`E2005`). No escape sequences: `\n` is
  two characters.
- feat: Declarations `name as [mut] Type = value;`; redeclaration
  requires `shadow` (`E3004`).
- feat: Statements: `if`/`else`, `while`, `for x in ...`, `break`,
  `continue`, `return`, `discard`. Expression statements without effect
  are rejected (`E7009`).
- feat: Monotonic comparison chains: `0 <= i < n`; `a == b == c` gives
  `E2009`, `a < b > c` gives `E2010`.
- feat: `within`: `if i within xs` tests a list index or map key.
- feat: `match` on enums, integers, and `bool`; matching must be
  exhaustive (`E7001`), unreachable arms give `E7002`.
- feat: Named constants `const NAME as Type = value;`, evaluated at
  compile time; names must be uppercase (`E9006`).

**Types**

- feat: Integers `i8`...`i128`, `u8`...`u64`, `int` (= `i64`), `uint` (=
  `u64`), `byte` (= `u8`); `f32`, `f64` (`float`); `decimal` up to 28
  fractional digits; `bool`, `char`, `string`; ranges `Range<T>`
  (`a..b`, `a..`); `List<T>`, `Map<K, V>`.
- feat: Integer literal width is inferred from context; out-of-range
  literals give `E4003`. No implicit conversions or casts (`E4001`,
  `E2001`); no `u128` (`E4002`).
- feat: Checked arithmetic methods `add`, `sub`, `mul`, `div`, `rem`,
  `neg`, `shl`, `shr` return `~T` instead of trapping.
- feat: List: `len`, `is_empty`, `push`, `copy`, `first`, `last`, `at`,
  and `all`/`found` on `List<~T>`. Map: `len`, `is_empty`, `put`, `get`,
  `keys`, `copy`. Out-of-bounds indexing `xs[i]` traps with `R1004`.
- feat: Structs (`struct`, value type, shallow `.copy()`), entities
  (`entity`, non-copyable, `mut` methods mutate in place), enums (`enum`
  with variant payloads). Single constructor `make` per type (`E2017`);
  types without `make` use literals `Point { x = 1, y = 2 }`. Field
  defaults supported.
- feat: Generic functions and types `<T>`; type arguments are inferred
  from arguments, with no trait bounds or explicit type arguments.
- feat: Interpolation prints composite values too: `Point { x = 1, y = 2
  }`, `[1, 2]`. `~T` values print only after unwrapping (`E4006`).

**Absence `~T`**

- feat: `~T` represents a `T` value or its absence `empty`; nested
  layers require parentheses `~(~T)`. Using `~T` where `T` is expected
  gives `E4006`.
- feat: Pipeline steps: `.or(value)`, `.then { |v| ... }`, `.when { |v|
  ... }`, `.or_else { |why| ... }`, `.find { |v| ... }`, `.or_return()`,
  `.or_stop("reason")`, `.with(other)` (two-parameter step), and
  `x?.field` field propagation.
- feat: Absence carries a `Cause`: printable and passed to `.or_else`,
  not comparable.
- feat: Runtime causes `R1001`–`R1016`: some propagate as values in
  `~T`, others trap with exit code 101.

**Ownership and memory**

- feat: Owning values — strings, structs, entities, data-bearing enums,
  lists, maps — move on assignment, argument passing, `return`, `push`,
  and `put`; reading a moved name gives `E5001`. Scalars and ranges copy
  on read.
- feat: Place references `Ref<T>` (`.ref()`) and `MutRef<T>`
  (`.mut_ref()`): cannot escape their block (`E5018`); while a `MutRef`
  is live, nothing else may access the place (`E5020`).
- feat: Mutation requires a mutable place: `as mut` on declarations,
  fields, or parameters, otherwise `E5005`.
- feat: Arenas: `arena(bytes(N), "label") { |a| ... }`; views `Span<T>`
  and `MutSpan<T>` live only inside the body (`E5003`). Capacity is
  checked statically (`E5008`, `E5009`); runtime exhaustion traps with
  `R1006`.

**Cells `cell` and transactions**

- feat: `cell` — isolated state created with `create Name(...)`, typed
  `Cell<Name>`. State cannot be read from outside (`E5013`).
- feat: Messages: `post` (fire-and-forget), `ask` (request-reply),
  `drain` (finish queue and close cell); self-messages enter the queue.
- feat: `atomic` on a `cell` handler runs as a transaction: returning
  empty rolls back the entire state. Transactions forbid `ask` (`E6003`)
  and external traces (`E6007`); deferred messages use `emit`, allowed
  only in transactions (`E6009`). Only `cell` handlers may be `atomic`
  (`E6006`).

**Effects and contracts**

- feat: Signatures may be followed by a parenthesized list of words:
  contracts `pure`, `no_alloc`, `stateless`, `idempotent`,
  `thread_safe`, `parallel`, `reentrant`, and effects from the closed
  catalog (`io`, `alloc`, `fs`, `net`, `panic`, and others).
- feat: Bodies are checked against the list: contract violation gives
  `E6002`, undeclared effect gives `E6001`, contradictory words (`pure`
  and `io`) give `E6014`. Coarser effects cover narrower ones (`io`
  covers `fs` and `net`).

**Checks**

- feat: `test name { ... }` and `scenario name { ... }`, point-wise
  `assert`, and scenario-long `invariant` (`scenario` only, `E5011`).
  Under `run`, a false `assert` traps with `R1016`.

**Modules**

- feat: Each file is a module: `use shop.cart;` loads `shop/cart.ft`
  relative to the entry file's directory.
- feat: Qualified calls `cart::total(5)`; same-named functions in
  different files are allowed, ambiguous unqualified calls give `E3011`.
- feat: Module surface `surface { name; ... }`: only listed names are
  visible externally (`E8003`).

**Native codegen**

- feat: `jit` and `object` emit code via LLVM 21 for x86. Native code
  supports integers up to `i128`, `f32`, `f64`, `decimal`, strings,
  lists, maps, structs, entities, data-bearing enums (including
  recursive types through `~`, direct or mutual), generic functions and
  types, `~T` and `~(~T)` with pipeline steps, `Ref`/`MutRef`, and
  arenas. Composite values and ranges compare by content, with `decimal`
  scale normalization (`1.50d` equals `1.5d`). Traps use the same codes
  and exit code 101 as `run`.
- feat: Unsupported forms fail with `E9005` naming the form rather than
  falling back. These include all `cell` operations (creation, messages,
  `drain`) and non-literal field defaults. `run` executes all forms.

- feat: Absence is now expressed uniformly via `~T` and pipeline steps;
  the `Outcome` model with `fail` and `try` is replaced.
- feat: Types whose ownership cycle closes through `~` (an enum variant
  holding `~` of another enum that holds the first) own memory and move
  on assignment like strings: reading a name afterward gives `E5001`.

- feat: Legacy absence syntax fails with `E2015` naming its replacement:
  `Outcome<...>`, `fail`, `try`, `present(...)`, `present`/`empty`
  checks in conditions, `.or_value(...)`, `.or_fail()`,
  `.or_return(value)`, and `ok(...)`, `present(...)`, `empty`, `fail`
  patterns in `match`.
- feat: Postfix `?` gives `E2014`.
- feat: Method calls through `?.` give `E2007`; `?.` accesses fields
  only, while methods use `.then { |v| v.m() }`.
- feat: Comparing against `empty` (`x == empty`) gives `E4017`.
- feat: `~~T` gives `E2006`; nested layers require `~(~T)`.
- feat: `const` before a function gives `E2016`; compile-time functions
  are declared as ordinary functions with `pure`.
- chore: Removed `E4030`, `E5002`, `E5006`, `E6011`, `E7003`, `E7004`,
  `E7007`, and `W4001`; `fortis --explain` marks them removed and names
  replacements where applicable.

- fix: Calling a mutating method on a call result (`b.grow().grow()`)
  still fails with `E5005`, but the note now states that a call result
  has no storage slot; previously it advised adding `as mut` to a
  non-existent declaration.
- fix: The hidden-diagnostics summary line now counts errors inside
  string interpolations; previously the count was understated.
