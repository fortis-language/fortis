import Formal.Spec.Layout

/-!
Recursive type-size specification from scalar descriptions, mirroring:
- `crates/fortis-check/src/type_sizes.rs` (`Layout::uncached`, `Layout::field_sum`,
  `Layout::enum_size`, `Layout::offsets`)

Total structural recursion over `TyDesc`, independent of intermediate Rust field sizes.
No `import Lean`, no `Classical.choice`.
-/

namespace Formal.LayoutRec

open Formal.Layout

/-- Algebraic description of types whose byte size is modeled by `type_sizes.rs`.
    Scalar integer byte widths match `8 | 16 | 32 | 64 | 128` bits (`1 | 2 | 4 | 8 | 16` bytes;
    unsigned 128-bit integers are rejected by the checker before layout).
    Float byte widths match `32 | 64` bits (`4 | 8` bytes).
    Indirect handles (`List`, `Map`, `Cell`, `Addr`, `Ref`, `MutRef`, `Ptr`, `MutPtr`)
    all share the single `handle` representation (8 bytes). -/
inductive TyDesc where
  | unit
  | bool
  | char
  | int (bytes : Nat)
  | float (bytes : Nat)
  | decimal
  | handle
  | resource
  | cause
  | dynamic
  | optional (inner : TyDesc)
  | record (fields : List TyDesc)
  | enumTy (variants : List (List TyDesc))
  | unknown
  deriving Repr, Inhabited

mutual
  /-- Whether `TyDesc` contains no `.dynamic` leaf (`string`/`Span`/`MutSpan`). -/
  def TyDesc.isStatic : TyDesc → Bool
    | .unit => true
    | .bool => true
    | .char => true
    | .int _ => true
    | .float _ => true
    | .decimal => true
    | .handle => true
    | .resource => true
    | .cause => true
    | .dynamic => false
    | .optional inner => inner.isStatic
    | .record fields => fieldsAreStatic fields
    | .enumTy variants => variantsAreStatic variants
    | .unknown => true

  def fieldsAreStatic : List TyDesc → Bool
    | [] => true
    | f :: rest => f.isStatic && fieldsAreStatic rest

  def variantsAreStatic : List (List TyDesc) → Bool
    | [] => true
    | v :: rest => fieldsAreStatic v && variantsAreStatic rest
end

mutual
  /-- Recursive byte-size calculation directly from scalar descriptions,
      mirroring `Layout::uncached`, `Layout::field_sum`, and `Layout::enum_size`. -/
  def measureTy : TyDesc → Size
    | .unit => .fixed 0
    | .bool => .fixed 1
    | .char => .fixed 4
    | .int 1 => .fixed 1
    | .int 2 => .fixed 2
    | .int 4 => .fixed 4
    | .int 8 => .fixed 8
    | .int 16 => .fixed 16
    | .int _ => .unknown
    | .float 4 => .fixed 4
    | .float 8 => .fixed 8
    | .float _ => .unknown
    | .decimal => .fixed 20
    | .handle => .fixed 8
    | .resource => .fixed 8
    | .cause => .fixed 8
    | .dynamic => .dynamic
    | .optional inner => optionalSize (measureTy inner)
    | .record fields => measureFields fields
    | .enumTy variants => enumSize variants.length (measureVariants variants)
    | .unknown => .unknown

  /-- Sum of field sizes for a record or enum variant payload, using `Size.add`. -/
  def measureFields : List TyDesc → Size
    | [] => .fixed 0
    | f :: rest => Size.add (measureTy f) (measureFields rest)

  /-- Payload size for each variant of an enum. -/
  def measureVariants : List (List TyDesc) → List Size
    | [] => []
    | v :: rest => measureFields v :: measureVariants rest
end

/-- Collapse a list of optional field offsets into `some offsets` only when
    every field has a concrete offset (no dynamic/unknown predecessor or `u64` overflow). -/
def sequenceOptions : List (Option Nat) → Option (List Nat)
  | [] => some []
  | none :: _ => none
  | some n :: rest =>
    match sequenceOptions rest with
    | none => none
    | some ns => some (n :: ns)

/-- Field offsets for a record described by `fields`, computed from
    `fieldOffsets (fields.map measureTy)`. Returns `none` if any field lacks a
    concrete offset. -/
def recordOffsets (fields : List TyDesc) : Option (List Nat) :=
  sequenceOptions (fieldOffsets (fields.map measureTy))

end Formal.LayoutRec
