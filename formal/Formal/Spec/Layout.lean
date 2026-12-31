/-!
Specification of declared type sizes and field offsets, mirroring:
- `crates/fortis-check/src/type_sizes.rs` (`Size`, `tag_bytes`, `Layout::offsets`)

No `import Lean`. Total, pure definitions only.
-/

namespace Formal.Layout

set_option backward.match.sparseCases false

def maxU64 : Nat := 2 ^ 64 - 1

inductive Size where
  | fixed (n : Nat)
  | dynamic
  | unknown
  deriving DecidableEq, Repr, BEq, Inhabited

/-- A `fixed` size is valid only when it fits into `u64`. -/
def Size.Valid : Size → Prop
  | .fixed n => n ≤ maxU64
  | .dynamic => True
  | .unknown => True

/-- Byte cost addition with `u64` overflow becoming `unknown`;
`unknown` dominates `dynamic`, which dominates `fixed`. -/
def Size.add (a b : Size) : Size :=
  match a with
  | .unknown => .unknown
  | .dynamic =>
    match b with
    | .unknown => .unknown
    | .dynamic => .dynamic
    | .fixed _ => .dynamic
  | .fixed x =>
    match b with
    | .unknown => .unknown
    | .dynamic => .dynamic
    | .fixed y =>
      if x + y ≤ maxU64 then .fixed (x + y) else .unknown

/-- Maximum of two sizes; `unknown` dominates `dynamic`, which dominates `fixed`. -/
def Size.max (a b : Size) : Size :=
  match a with
  | .unknown => .unknown
  | .dynamic =>
    match b with
    | .unknown => .unknown
    | .dynamic => .dynamic
    | .fixed _ => .dynamic
  | .fixed x =>
    match b with
    | .unknown => .unknown
    | .dynamic => .dynamic
    | .fixed y => .fixed (Nat.max x y)

/-- Tag width in bytes for `variants` enum variants (`type_sizes.rs:408`). -/
def tagBytes (variants : Nat) : Nat :=
  if variants ≤ 1 then 0
  else if variants ≤ 256 then 1
  else if variants ≤ 65536 then 2
  else 4

/-- `~T` slot size: `1 + max(inner, 8)` for a fixed payload, with
`u64` overflow becoming `unknown`; otherwise `inner.add 1` (`type_sizes.rs:279-284`). -/
def optionalSize (inner : Size) : Size :=
  match inner with
  | .fixed n =>
    if Nat.max n 8 + 1 ≤ maxU64 then .fixed (Nat.max n 8 + 1) else .unknown
  | .dynamic => Size.add .dynamic (.fixed 1)
  | .unknown => Size.add .unknown (.fixed 1)

/-- Enum size: largest variant payload plus the tag (`type_sizes.rs:335-347`). -/
def enumSize (variants : Nat) (payloads : List Size) : Size :=
  let data := payloads.foldl (fun acc payload => Size.max acc payload) (.fixed 0)
  Size.add data (.fixed (tagBytes variants))

/-- Next field offset after a field of size `size` starting at `at`,
if it fits in `u64`. -/
def nextOffset (start : Nat) (size : Size) : Option Nat :=
  match size with
  | .fixed n => if start + n ≤ maxU64 then some (start + n) else none
  | .dynamic => none
  | .unknown => none

/-- Total list lookup with explicit recursion equations (no `GetElem?` instance). -/
def listAt? {α : Type} : List α → Nat → Option α
  | [], 0 => none
  | [], _ + 1 => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listAt? xs i

/-- Field offsets from a running offset state. A `none` offset is sticky:
after the first field with dynamic/unknown size or a `u64` overflow,
all later offsets are `none` (`type_sizes.rs:443-459`). -/
def fieldOffsetsFrom (start : Option Nat) (fields : List Size) : List (Option Nat) :=
  match fields with
  | [] => []
  | size :: rest =>
    match start with
    | none => none :: fieldOffsetsFrom none rest
    | some offset => some offset :: fieldOffsetsFrom (nextOffset offset size) rest

/-- Field offsets in declaration order, starting at byte 0. -/
def fieldOffsets (fields : List Size) : List (Option Nat) :=
  fieldOffsetsFrom (some 0) fields

end Formal.Layout
