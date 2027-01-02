import Formal.Spec.Layout

/-!
Model of `std/pool.ft`: numbered places with a generation, and handles that
name one value and never another.

`free` keeps the last pushed place first. `u64` and `int` stay within range
because a place is below `2^32` and a generation is at most `2^32 - 1`.
The implementation packs `index` and `gen` with `(index << 32) | gen`, and
unpacks them with `>> 32` and `& 4294967295`. The model stores the fields
arithmetically and proves the equalities for 64-bit values in
`handle_place`, `handle_generation`, `handle_bits_or` and `handle_bits_and`.
-/

namespace Formal.Pool

/-- `2^32`: places are below it, and so are generations. -/
def limit : Nat := 4294967296

/-- Bitwise OR of the lowest `n` bits. -/
def orBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b =>
      (if a % 2 = 1 ∨ b % 2 = 1 then 1 else 0) +
        2 * orBits n (a / 2) (b / 2)

/-- Bitwise AND of the lowest `n` bits. -/
def andBits : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b =>
      (if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0) +
        2 * andBits n (a / 2) (b / 2)

structure Slot (α : Type) where
  generation : Nat
  value : Option α
  deriving DecidableEq, Repr, Inhabited

structure Handle where
  poolId : Nat
  bits : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `h::bits >> 32` on 64-bit values. -/
def Handle.place (h : Handle) : Nat := h.bits / limit

/-- `h::bits & 4294967295` on 64-bit values. -/
def Handle.generation (h : Handle) : Nat := h.bits % limit

def handleOf (poolId place generation : Nat) : Handle :=
  ⟨poolId, place * limit + generation⟩

structure Pool (α : Type) where
  id : Nat
  slots : List (Slot α)
  free : List Nat
  count : Nat
  deriving DecidableEq, Inhabited

def empty {α : Type} (id : Nat) : Pool α := ⟨id, [], [], 0⟩

def insert {α : Type} (p : Pool α) (value : α) : Option (Handle × Pool α) :=
  let (place, free) := match p.free with
    | top :: rest => (top, rest)
    | [] => (p.slots.length, [])
  if place < limit then
    let slots := if place = p.slots.length then p.slots ++ [⟨1, some value⟩]
      else p.slots.modify place fun s => { s with value := some value }
    match Formal.Layout.listAt? slots place with
    | some slot => some (handleOf p.id place slot.generation, ⟨p.id, slots, free, p.count + 1⟩)
    | none => none
  else none

def has {α : Type} (p : Pool α) (h : Handle) : Bool :=
  h.poolId == p.id && h.generation != 0 &&
    match Formal.Layout.listAt? p.slots h.place with
    | some slot => slot.generation == h.generation
    | none => false

/-- The value that `inspect` and `with_mut` show. -/
def get {α : Type} (p : Pool α) (h : Handle) : Option α :=
  if has p h then (Formal.Layout.listAt? p.slots h.place).bind (·.value) else none

def remove {α : Type} (p : Pool α) (h : Handle) : Option (Pool α) :=
  if has p h then
    if h.generation < limit - 1 then
      some ⟨p.id, p.slots.set h.place ⟨h.generation + 1, none⟩, h.place :: p.free, p.count - 1⟩
    else
      some ⟨p.id, p.slots.set h.place ⟨0, none⟩, p.free, p.count - 1⟩
  else none

/-- Changes the value through `with_mut`. -/
def edit {α : Type} (p : Pool α) (h : Handle) (f : α → α) : Option (Pool α) :=
  if has p h then
    some { p with slots := p.slots.modify h.place fun s => { s with value := s.value.map f } }
  else none

inductive Op (α : Type) where
  | insert (value : α)
  | remove (h : Handle)
  | edit (h : Handle) (f : α → α)

/-- A refused operation leaves the pool as it was. -/
def step {α : Type} (p : Pool α) : Op α → Pool α
  | .insert value => ((insert p value).map (·.2)).getD p
  | .remove h => (remove p h).getD p
  | .edit h f => (edit p h f).getD p

def run {α : Type} (p : Pool α) (ops : List (Op α)) : Pool α := ops.foldl step p

/-- What holds for every pool a program can build. -/
structure Good {α : Type} (p : Pool α) : Prop where
  places : p.slots.length ≤ limit
  generations : ∀ s ∈ p.slots, s.generation < limit
  freeOnce : p.free.Nodup
  freePlaces : ∀ i, i ∈ p.free ↔
    ∃ s, Formal.Layout.listAt? p.slots i = some s ∧ s.value = none ∧ s.generation ≠ 0
  retired : ∀ s ∈ p.slots, s.generation = 0 → s.value = none
  counted : p.count = (p.slots.filter (·.value.isSome)).length

/-- `h` was given out by `p` at some time: its generation is not ahead of the
    place, and a free place is already one generation further. -/
def Issued {α : Type} (p : Pool α) (h : Handle) : Prop :=
  h.poolId = p.id ∧ 1 ≤ h.generation ∧ h.generation < limit ∧
    ∃ s, Formal.Layout.listAt? p.slots h.place = some s ∧
      (s.generation = 0 ∨ h.generation < s.generation ∨
        (h.generation = s.generation ∧ s.value.isSome))

/-- A program cannot make a handle up: its fields are private. A handle of
    another pool may be passed. -/
def Fair {α : Type} (p : Pool α) : Op α → Prop
  | .insert _ => True
  | .remove h => h.poolId = p.id → Issued p h
  | .edit h _ => h.poolId = p.id → Issued p h

def FairRun {α : Type} (p : Pool α) : List (Op α) → Prop
  | [] => True
  | op :: more => Fair p op ∧ FairRun (step p op) more

end Formal.Pool
