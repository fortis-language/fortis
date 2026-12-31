/-!
Specification of the list sort behind `sort` and `sort_descending`, mirroring:
- `crates/fortis-runtime/src/sort.rs` (`SortState::next`, `SortState::ask`)
- `crates/fortis-graph/src/lower/flow.rs` (`sort_into`)

The compiler asks for one comparison at a time: `next` takes the answer to the
previous question, may rotate two neighbouring blocks, and returns the next
question `(x, y)`, which asks whether item `x` goes strictly before item `y`.
`tick` is one such turn. `sort` is the same algorithm written as a function on
lists; the proofs show that the machine computes exactly it.

No `import Lean`. Total, pure definitions only.
-/

namespace Formal.Sort

/-- Neighbouring blocks `[a, m)` and `[m, b)`. -/
structure Part where
  a : Nat
  m : Nat
  b : Nat
  deriving DecidableEq, Repr

structure Queue where
  len : Nat
  width : Nat
  /-- Start of the next pair of runs. -/
  next : Nat
  /-- Merges that still wait; the head is taken first. -/
  pending : List Part
  deriving DecidableEq, Repr

/-- The question that was asked, with the blocks being merged. -/
inductive Phase where
  | idle
  | edge (p : Part)
  | right (p : Part) (lo hi : Nat)
  | left (p : Part) (lo hi : Nat)
  deriving DecidableEq, Repr

def middle (lo hi : Nat) : Nat := lo + (hi - lo) / 2

/-- Places of the two items that the current question compares. -/
def ask : Phase → Option (Nat × Nat)
  | .idle => none
  | .edge p => some (p.m, p.m - 1)
  | .right p lo hi => some (middle lo hi, p.a + (p.m - p.a) / 2)
  | .left p lo hi => some (p.m + (p.b - p.m) / 2, middle lo hi)

/-- Takes the first waiting merge whose blocks are both non-empty. -/
def popLive : List Part → Option (Part × List Part)
  | [] => none
  | p :: rest => if p.a < p.m ∧ p.m < p.b then some (p, rest) else popLive rest

/-- Next pair of runs, going on to runs of double width at the end of a pass. -/
def nextPair (q : Queue) : Option (Part × Queue) :=
  if q.len ≤ q.width then none
  else if q.next + q.width < q.len then
    let b := min (q.next + q.width + q.width) q.len
    some (⟨q.next, q.next + q.width, b⟩, ⟨q.len, q.width, b, []⟩)
  else
    let w := q.width + q.width
    if q.len ≤ w then none
    else some (⟨0, w, min (w + w) q.len⟩, ⟨q.len, w, min (w + w) q.len, []⟩)

/-- Finds the next merge to do and asks about its edge. -/
def proceed (q : Queue) : Queue × Phase :=
  match popLive q.pending with
  | some (p, rest) => (⟨q.len, q.width, q.next, rest⟩, .edge p)
  | none =>
    match nextPair q with
    | some (p, q') => (q', .edge p)
    | none => (⟨q.len, q.len, 0, []⟩, .idle)

def start (len : Nat) : Queue × Phase := proceed ⟨len, 1, 0, []⟩

/-- Splits a merge at `lo` in the left block and `hi` in the right one: swaps
the inner blocks and queues both halves, the smaller one first. -/
def split (q : Queue) (p : Part) (lo hi : Nat) :
    Option Part × (Queue × Phase) :=
  let mid := lo + (hi - p.m)
  let x : Part := ⟨p.a, lo, mid⟩
  let y : Part := ⟨mid, hi, p.b⟩
  let pending :=
    if mid - p.a ≤ p.b - mid then x :: y :: q.pending else y :: x :: q.pending
  (some ⟨lo, p.m, hi⟩, proceed ⟨q.len, q.width, q.next, pending⟩)

/-- Takes the answer to the current question. The first part of the result is
the pair of blocks to swap. -/
def settle (q : Queue) (phase : Phase) (before : Bool) :
    Option Part × (Queue × Phase) :=
  match phase with
  | .idle => (none, proceed q)
  | .edge p =>
    if before then
      if p.m - p.a = 1 ∧ p.b - p.m = 1 then (some p, proceed q)
      else if p.b - p.m < p.m - p.a then (none, (q, .right p p.m p.b))
      else (none, (q, .left p p.a p.m))
    else (none, proceed q)
  | .right p lo hi =>
    let lo' := if before then middle lo hi + 1 else lo
    let hi' := if before then hi else middle lo hi
    if lo' < hi' then (none, (q, .right p lo' hi'))
    else split q p (p.a + (p.m - p.a) / 2) lo'
  | .left p lo hi =>
    let lo' := if before then lo else middle lo hi + 1
    let hi' := if before then middle lo hi else hi
    if lo' < hi' then (none, (q, .left p lo' hi'))
    else split q p lo' (p.m + (p.b - p.m) / 2)

/-- Swaps the neighbouring blocks `[a, m)` and `[m, b)`. -/
def rotate {α : Type} (p : Part) (xs : List α) : List α :=
  xs.take p.a ++ ((xs.take p.b).drop p.m ++
    ((xs.take p.m).drop p.a ++ xs.drop p.b))

/-- Item at a place, `none` outside the list. -/
def item {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => item xs i

/-- Compares two places of a list; a missing item goes before nothing. -/
def asks {α : Type} (before : α → α → Bool) : Option α → Option α → Bool
  | some x, some y => before x y
  | some _, none => false
  | none, some _ => false
  | none, none => false

def answer {α : Type} (before : α → α → Bool) (phase : Phase) (xs : List α) :
    Bool :=
  match ask phase with
  | some (x, y) => asks before (item xs x) (item xs y)
  | none => false

/-- The machine together with the list it sorts. -/
abbrev Config (α : Type) := (Queue × Phase) × List α

def turn {α : Type} (r : Option Part × (Queue × Phase)) (xs : List α) :
    Config α :=
  (r.2, match r.1 with
    | some p => rotate p xs
    | none => xs)

/-- One turn of the machine: answers its question and swaps the blocks. -/
def tick {α : Type} (before : α → α → Bool) (c : Config α) : Config α :=
  turn (settle c.1.1 c.1.2 (answer before c.1.2 c.2)) c.2

theorem half_lt {n : Nat} (h : 0 < n) : n / 2 < n := by
  refine Nat.lt_of_not_le fun hle => ?_
  have h1 : n / 2 + n / 2 ≤ n / 2 + 0 := by
    have := Nat.div_mul_le_self n 2
    rw [Nat.mul_two] at this
    exact Nat.le_trans this hle
  exact Nat.not_le_of_lt h (Nat.le_trans hle (Nat.le_of_add_le_add_left h1))

theorem half_pos {n : Nat} (h : 2 ≤ n) : 0 < n / 2 :=
  Nat.div_pos h (by decide)

theorem le_middle (lo hi : Nat) : lo ≤ middle lo hi := Nat.le_add_right _ _

theorem middle_lt {lo hi : Nat} (h : lo < hi) : middle lo hi < hi := by
  have := Nat.add_lt_add_left (half_lt (Nat.sub_pos_of_lt h)) lo
  rwa [Nat.add_sub_of_le (Nat.le_of_lt h)] at this

/-- Binary search for the first place in `[lo, hi)` where `f` does not hold. -/
def search (f : Nat → Bool) (lo hi : Nat) : Nat :=
  if lo < hi then
    if f (middle lo hi) then search f (middle lo hi + 1) hi
    else search f lo (middle lo hi)
  else lo
termination_by hi - lo
decreasing_by
  · rename_i h _
    exact Nat.sub_lt_sub_left h (Nat.lt_succ_of_le (le_middle lo hi))
  · rename_i h _
    exact Nat.sub_lt_sub_right (le_middle lo hi) (middle_lt h)

theorem item_lt {α : Type} : ∀ {xs : List α} {i : Nat} {x : α},
    item xs i = some x → i < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: _, _ + 1, _, h => Nat.succ_lt_succ (item_lt h)

theorem asks_true {α : Type} {before : α → α → Bool} {l r : List α} {i j : Nat}
    (h : asks before (item r j) (item l i) = true) :
    j < r.length ∧ i < l.length := by
  cases hr : item r j with
  | none =>
    cases hl : item l i with
    | none => rw [hr, hl] at h; exact absurd h Bool.false_ne_true
    | some y => rw [hr, hl] at h; exact absurd h Bool.false_ne_true
  | some x =>
    cases hl : item l i with
    | none => rw [hr, hl] at h; exact absurd h Bool.false_ne_true
    | some y => exact ⟨item_lt hr, item_lt hl⟩

/-- Both halves of a merge are smaller than the merge. -/
theorem halves_lt {α : Type} {l r : List α} {i j : Nat}
    (hi : 0 < i) (hl : i < l.length) :
    (l.take i).length + (r.take j).length < l.length + r.length ∧
      (l.drop i).length + (r.drop j).length < l.length + r.length := by
  rw [List.length_take, List.length_take, List.length_drop, List.length_drop]
  exact ⟨Nat.add_lt_add_of_lt_of_le
      (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hl) (Nat.min_le_right _ _),
    Nat.add_lt_add_of_lt_of_le
      (Nat.sub_lt (Nat.lt_trans hi hl) hi) (Nat.sub_le _ _)⟩

theorem two_le_of_not_one {n : Nat} (h : 0 < n) (h1 : ¬n = 1) : 2 ≤ n :=
  Nat.lt_of_le_of_ne h fun e => h1 e.symm

/-- The longer block has at least two items unless both have one. -/
theorem right_two {l r : Nat} (hl : 0 < l) (hr : 0 < r)
    (h1 : ¬(l = 1 ∧ r = 1)) (h : ¬r < l) : 2 ≤ r := by
  refine two_le_of_not_one hr fun e => h1 ⟨?_, e⟩
  exact Nat.le_antisymm (e ▸ Nat.le_of_not_lt h) hl

/-- Merges two neighbouring runs in place: cuts the longer run in the middle,
finds the place of the cut in the shorter one and merges both halves. -/
def merge {α : Type} (before : α → α → Bool) (l r : List α) : List α :=
  if _h : asks before (item r 0) (item l (l.length - 1)) = true then
    if _h1 : l.length = 1 ∧ r.length = 1 then r ++ l
    else if _h2 : r.length < l.length then
      let i := l.length / 2
      let j := search (fun k => asks before (item r k) (item l i)) 0 r.length
      merge before (l.take i) (r.take j) ++ merge before (l.drop i) (r.drop j)
    else
      let j := r.length / 2
      let i := search (fun k => !asks before (item r j) (item l k)) 0 l.length
      merge before (l.take i) (r.take j) ++ merge before (l.drop i) (r.drop j)
  else l ++ r
termination_by l.length + r.length
decreasing_by
  · have h2 : 2 ≤ l.length := Nat.lt_of_le_of_lt (asks_true _h).1 _h2
    exact (halves_lt (half_pos h2) (half_lt (Nat.lt_of_lt_of_le (by decide) h2))).1
  · have h2 : 2 ≤ l.length := Nat.lt_of_le_of_lt (asks_true _h).1 _h2
    exact (halves_lt (half_pos h2) (half_lt (Nat.lt_of_lt_of_le (by decide) h2))).2
  · have h2 := right_two (Nat.zero_lt_of_lt (asks_true _h).2) (asks_true _h).1 _h1 _h2
    have := (halves_lt (l := r) (r := l)
      (j := search (fun k => !asks before (item r (r.length / 2)) (item l k)) 0 l.length)
      (half_pos h2) (half_lt (asks_true _h).1)).1
    rwa [Nat.add_comm, Nat.add_comm l.length]
  · have h2 := right_two (Nat.zero_lt_of_lt (asks_true _h).2) (asks_true _h).1 _h1 _h2
    have := (halves_lt (l := r) (r := l)
      (j := search (fun k => !asks before (item r (r.length / 2)) (item l k)) 0 l.length)
      (half_pos h2) (half_lt (asks_true _h).1)).2
    rwa [Nat.add_comm, Nat.add_comm l.length]

/-- Merges neighbouring runs of `width` items over the whole list. -/
def mergePass {α : Type} (before : α → α → Bool) (width : Nat) (xs : List α) :
    List α :=
  if _h : xs.length ≤ width ∨ width = 0 then xs
  else
    merge before (xs.take width) ((xs.drop width).take width) ++
      mergePass before width (xs.drop (width + width))
termination_by xs.length
decreasing_by
  rw [List.length_drop]
  have hw : 0 < width := Nat.pos_of_ne_zero fun e => _h (.inr e)
  have hx := Nat.lt_of_not_le fun e => _h (.inl e)
  exact Nat.sub_lt (Nat.zero_lt_of_lt hx) (Nat.add_pos_left hw _)

def mergeFrom {α : Type} (before : α → α → Bool) (len width : Nat)
    (xs : List α) : List α :=
  if _h : len ≤ width ∨ width = 0 then xs
  else mergeFrom before len (width + width) (mergePass before width xs)
termination_by len - width
decreasing_by
  have hw : 0 < width := Nat.pos_of_ne_zero fun e => _h (.inr e)
  exact Nat.sub_lt_sub_left (Nat.lt_of_not_le fun e => _h (.inl e))
    (Nat.lt_add_of_pos_left hw)

def sort {α : Type} (before : α → α → Bool) (xs : List α) : List α :=
  mergeFrom before xs.length 1 xs

/-- Order of `sort[x](key)`. -/
def ascending {α : Type} (key : α → Int) (x y : α) : Bool :=
  decide (key x < key y)

/-- Order of `sort_descending[x](key)`. -/
def descending {α : Type} (key : α → Int) (x y : α) : Bool :=
  decide (key y < key x)

end Formal.Sort
