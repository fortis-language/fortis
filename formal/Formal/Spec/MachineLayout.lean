import Formal.Spec.Layout

/-!
Machine layout specification mirroring:
- `crates/fortis-codegen/src/lib.rs` (`Kind`, `Inner`, `Shape`, `kind_size`,
  `tag_bytes`, `shape_of`)
- `crates/fortis-codegen/src/body.rs` (`write_through`, `replace`, `boxed`)

Packed struct layout (LLVM `struct_type(..., true)`): field offsets are the
running sum of slot sizes, with no alignment padding. A field marked `boxed`
occupies an 8-byte `Handle` slot.

Pure, total, constructive definitions only.
-/

namespace Formal.MachineLayout

open Formal.Layout

/-- Machine value kind mirroring `fortis_codegen::Kind` (`fortis-codegen/src/lib.rs`).
    Nested `~(~T)` (`Inner::Nested`) is represented by nested `.maybe`
    constructors; this gives the same `kind_size` recursion
    `1 + max(kind_size inner, 8)`. -/
inductive MachineKind where
  | int (bits : Nat) (signed : Bool)
  | float (bits : Nat)
  | decimal
  | bool
  | handle
  | closure
  | text
  | maybe (inner : MachineKind)
  | fallible (payloadBytes : Nat)
  | range
  | record (id : Nat)
  | variant (id : Nat)
  | view
  | unit
  | other
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Packed layout entry mirroring the geometry-relevant fields of
    `fortis_codegen::Shape`: record `fields`, per-field `boxed` flags, enum
    `variants` (one field-kind list per variant), and the cached widest
    variant payload `payloadBytes`. -/
structure MachineShape where
  fields : List MachineKind
  boxed : List Bool
  variants : List (List MachineKind)
  payloadBytes : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Is field `idx` of `shape` boxed (`shape.boxed[idx]`, default false)? -/
def isBoxedAt (shape : MachineShape) (idx : Nat) : Bool :=
  match listAt? shape.boxed idx with
  | some b => b
  | none => false

/-- Declared machine field kind at `idx` (default `other`). -/
def fieldKind (shape : MachineShape) (idx : Nat) : MachineKind :=
  match listAt? shape.fields idx with
  | some k => k
  | none => .other

/-- The machine slot kind stored for field `idx`: a boxed field always stores
    an 8-byte `Handle`, regardless of its source value kind. -/
def slotKind (shape : MachineShape) (idx : Nat) : MachineKind :=
  if isBoxedAt shape idx then .handle else fieldKind shape idx

/-- Map record fields to their machine slot kinds, pairing each field with
    its `boxed` flag (missing flags default to false). -/
def slotFieldsGo : List MachineKind → List Bool → List MachineKind
  | [], _ => []
  | k :: ks, [] => k :: slotFieldsGo ks []
  | k :: ks, b :: bs => (if b then .handle else k) :: slotFieldsGo ks bs

/-- Machine slot kinds of a record shape. -/
def slotFields (shape : MachineShape) : List MachineKind :=
  slotFieldsGo shape.fields shape.boxed

/-- Byte width of a machine kind, mirroring `fortis_codegen::kind_size`.
    `fuel` bounds recursive descent into the shape table; valid codegen shape
    tables are acyclic because recursive fields are boxed as handles. -/
def kindSizeFuel (shapes : List MachineShape) : Nat → MachineKind → Nat
  | 0, _ => 0
  | _ + 1, .int bits _ => (bits + 7) / 8
  | _ + 1, .float bits => (bits + 7) / 8
  | _ + 1, .decimal => 20
  | _ + 1, .bool => 1
  | _ + 1, .handle => 8
  | _ + 1, .closure => 16
  | _ + 1, .text => 8
  | fuel + 1, .maybe inner => 1 + Nat.max (kindSizeFuel shapes fuel inner) 8
  | _ + 1, .fallible payloadBytes => 1 + payloadBytes
  | _ + 1, .range => 17
  | fuel + 1, .record id =>
      match listAt? shapes id with
      | some s => ((slotFields s).map (kindSizeFuel shapes fuel)).sum
      | none => 0
  | _ + 1, .variant id =>
      match listAt? shapes id with
      | some s => tagBytes s.variants.length + s.payloadBytes
      | none => 1
  | _ + 1, .view => 24
  | _ + 1, .unit => 0
  | _ + 1, .other => 0

/-- Default kind size with 1024 levels of shape recursion. -/
def kindSize (shapes : List MachineShape) (kind : MachineKind) : Nat :=
  kindSizeFuel shapes 1024 kind

/-- Packed field offsets: running sum of slot kind sizes from byte `acc`. -/
def offsetsFrom (shapes : List MachineShape) (acc : Nat) : List MachineKind → List Nat
  | [] => []
  | k :: ks => acc :: offsetsFrom shapes (acc + kindSize shapes k) ks

/-- Packed field offsets of a record shape, starting at byte 0. -/
def fieldOffsets (shapes : List MachineShape) (shape : MachineShape) : List Nat :=
  offsetsFrom shapes 0 (slotFields shape)

/-- Total packed size of a record shape. -/
def recordSize (shapes : List MachineShape) (shape : MachineShape) : Nat :=
  ((slotFields shape).map (kindSize shapes)).sum

/-- Byte offset of field `idx` (0 if out of range). -/
def slotOffset (shapes : List MachineShape) (shape : MachineShape) (idx : Nat) : Nat :=
  match listAt? (fieldOffsets shapes shape) idx with
  | some off => off
  | none => 0

/-- Machine slot size in bytes of field `idx`. -/
def slotSize (shapes : List MachineShape) (shape : MachineShape) (idx : Nat) : Nat :=
  kindSize shapes (slotKind shape idx)

/-- `[offset, offset + slotSize)` byte range of field `idx`. -/
def slotRange (shapes : List MachineShape) (shape : MachineShape) (idx : Nat) : Nat × Nat :=
  (slotOffset shapes shape idx, slotOffset shapes shape idx + slotSize shapes shape idx)

/-- Half-open interval overlap `[a,b) ∩ [c,d) ≠ ∅`. -/
abbrev intervalOverlap (a b c d : Nat) : Prop :=
  a < d ∧ c < b

/-- Does storing `valBytes` bytes into field `idx` fit the slot? -/
def writeFitsSlot (shapes : List MachineShape) (shape : MachineShape)
    (idx valBytes : Nat) : Bool :=
  decide (valBytes ≤ slotSize shapes shape idx)

/-- A write of `valBytes` bytes at field `idx` does not overlap any other
    field's slot. -/
def writePreservesNeighbors (shapes : List MachineShape) (shape : MachineShape)
    (idx valBytes : Nat) : Prop :=
  ∀ j : Nat, j < shape.fields.length → j ≠ idx →
    ¬ intervalOverlap (slotOffset shapes shape idx)
        (slotOffset shapes shape idx + valBytes)
        (slotOffset shapes shape j)
        (slotOffset shapes shape j + slotSize shapes shape j)

/-- Machine kind stored for a write: boxing turns the value into a handle. -/
def storedKind (didBox : Bool) (valKind : MachineKind) : MachineKind :=
  if didBox then .handle else valKind

/-- Box a value before storing if field `idx` is boxed. -/
def boxIfNeeded (shape : MachineShape) (idx : Nat) (valKind : MachineKind) : MachineKind :=
  if isBoxedAt shape idx then .handle else valKind

/-- A write `(fieldIdx, valKind, didBox)` is safe when the index exists, the
    boxing decision matches the field's `boxed` flag, and stored bytes fit the
    machine slot. -/
def writeSafe (shapes : List MachineShape) (shape : MachineShape)
    (idx : Nat) (valKind : MachineKind) (didBox : Bool) : Bool :=
  decide (idx < shape.fields.length) &&
    (didBox == isBoxedAt shape idx) &&
    writeFitsSlot shapes shape idx (kindSize shapes (storedKind didBox valKind))

/-- Executable differential query for a table of shapes and a write
    `(shapeId, fieldIdx, valKind, didBox)`. Returns
    `(slotOffset, slotBytes, valBytes, safe)`. -/
def queryWrite (shapes : List MachineShape) (shapeId fieldIdx : Nat)
    (valKind : MachineKind) (didBox : Bool) : Nat × Nat × Nat × Bool :=
  match listAt? shapes shapeId with
  | none => (0, 0, 0, false)
  | some shape =>
      let offset := slotOffset shapes shape fieldIdx
      let slotBytes := slotSize shapes shape fieldIdx
      let valBytes := kindSize shapes (storedKind didBox valKind)
      let safe := writeSafe shapes shape fieldIdx valKind didBox
      (offset, slotBytes, valBytes, safe)

end Formal.MachineLayout
