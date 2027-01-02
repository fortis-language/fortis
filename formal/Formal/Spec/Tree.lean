import Formal.Spec.Layout

/-!
Model of `fortis-runtime/src/tree.rs`, the B-tree behind `TreeMap`.

`Node α h` is a node with `h` levels below it, so all leaves are equally deep
by construction; `tree.rs` keeps that by never making a node of another level.
Memory (allocation, `memcpy`, freeing) is not modelled: a node is its lists.
-/

namespace Formal.Tree

open Formal.Layout (listAt?)

/-- `T` and `MAX`. -/
def least : Nat := 8
def most : Nat := 15

structure Leaf (α : Type) where
  total : Nat
  entries : List α

structure Inner (α κ : Type) where
  total : Nat
  entries : List α
  kids : List κ

def Node (α : Type) : Nat → Type
  | 0 => Leaf α
  | h + 1 => Inner α (Node α h)

def total {α : Type} : (h : Nat) → Node α h → Nat
  | 0, n => Leaf.total n
  | _ + 1, n => Inner.total n

def entries {α : Type} : (h : Nat) → Node α h → List α
  | 0, n => Leaf.entries n
  | _ + 1, n => Inner.entries n

def count {α : Type} (h : Nat) (n : Node α h) : Nat := (entries h n).length

/-- Children and entries in key order. -/
def weave {α : Type} : List (List α) → List α → List α
  | [], _ => []
  | kid :: _, [] => kid
  | kid :: kids, e :: es => kid ++ e :: weave kids es

def toList {α : Type} : (h : Nat) → Node α h → List α
  | 0, n => Leaf.entries n
  | h + 1, n => weave ((Inner.kids n).map (toList h)) (Inner.entries n)

/-- What holds for every node below the root, and for the root with `low = 1`. -/
def Good {α : Type} : (h : Nat) → (low : Nat) → Node α h → Prop
  | 0, low, n =>
    low ≤ (Leaf.entries n).length ∧ (Leaf.entries n).length ≤ most ∧
      Leaf.total n = (Leaf.entries n).length
  | h + 1, low, n =>
    low ≤ (Inner.entries n).length ∧ (Inner.entries n).length ≤ most ∧
      (Inner.kids n).length = (Inner.entries n).length + 1 ∧
      Inner.total n = (toList (h + 1) n).length ∧
      ∀ kid ∈ Inner.kids n, Good h (least - 1) kid

/-- `child_at`: the child that holds `rank`, and the rank inside it. -/
def childAt : List Nat → Nat → Nat × Nat
  | [], rank => (0, rank)
  | t :: ts, rank =>
    if rank > t then
      let (i, inside) := childAt ts (rank - (t + 1))
      (i + 1, inside)
    else (0, rank)

/-! ## Moves between neighbours -/

/-- A full node becomes two and the entry between them. -/
def halve {α : Type} : (h : Nat) → Node α h → Option (Node α h × α × Node α h)
  | 0, n =>
    match (Leaf.entries n).drop (least - 1) with
    | [] => none
    | middle :: after =>
      some (Leaf.mk (Leaf.total n - least) ((Leaf.entries n).take (least - 1)), middle,
        Leaf.mk (least - 1) after)
  | h + 1, n =>
    match (Inner.entries n).drop (least - 1) with
    | [] => none
    | middle :: after =>
      let kids := (Inner.kids n).drop least
      let right := least - 1 + (kids.map (total h)).sum
      some (Inner.mk (Inner.total n - (right + 1)) ((Inner.entries n).take (least - 1))
        ((Inner.kids n).take least), middle, Inner.mk right after kids)

/-- Two nodes and the entry between them become one. -/
def joinNodes {α : Type} : (h : Nat) → Node α h → α → Node α h → Node α h
  | 0, a, e, b =>
    Leaf.mk (Leaf.total a + (Leaf.total b + 1)) (Leaf.entries a ++ e :: Leaf.entries b)
  | _ + 1, a, e, b =>
    Inner.mk (Inner.total a + (Inner.total b + 1)) (Inner.entries a ++ e :: Inner.entries b)
      (Inner.kids a ++ Inner.kids b)

set_option backward.match.sparseCases false in
/-- `from_left`: the last entry of `a` goes up, `e` goes down to the front of
    `b`. The number counts what `b` gained. -/
def fromLeft {α : Type} : (h : Nat) → Node α h → α → Node α h →
    Option (Node α h × α × Node α h × Nat)
  | 0, a, e, b =>
    (Leaf.entries a).getLast?.map fun up =>
      (Leaf.mk (Leaf.total a - 1) (Leaf.entries a).dropLast, up,
        Leaf.mk (Leaf.total b + 1) (e :: Leaf.entries b), 1)
  | h + 1, a, e, b =>
    match (Inner.entries a).getLast?, (Inner.kids a).getLast? with
    | some up, some kid =>
      let moved := 1 + total h kid
      some (Inner.mk (Inner.total a - moved) (Inner.entries a).dropLast (Inner.kids a).dropLast, up,
        Inner.mk (Inner.total b + moved) (e :: Inner.entries b) (kid :: Inner.kids b), moved)
    | _, _ => none

set_option backward.match.sparseCases false in
/-- `from_right`: the first entry of `b` goes up, `e` goes down to the end of `a`. -/
def fromRight {α : Type} : (h : Nat) → Node α h → α → Node α h →
    Option (Node α h × α × Node α h)
  | 0, a, e, b =>
    match Leaf.entries b with
    | up :: rest =>
      some (Leaf.mk (Leaf.total a + 1) (Leaf.entries a ++ [e]), up, Leaf.mk (Leaf.total b - 1) rest)
    | [] => none
  | h + 1, a, e, b =>
    match Inner.entries b, Inner.kids b with
    | up :: rest, kid :: kids =>
      let moved := 1 + total h kid
      some (Inner.mk (Inner.total a + moved) (Inner.entries a ++ [e]) (Inner.kids a ++ [kid]), up,
        Inner.mk (Inner.total b - moved) rest kids)
    | _, _ => none

/-- `split`: child `i` is full; its middle entry moves up. -/
def splitKid {α : Type} (h : Nat) (n : Node α (h + 1)) (i : Nat) : Option (Node α (h + 1)) := do
  let (left, middle, right) ← halve h (← listAt? (Inner.kids n) i)
  some (Inner.mk (Inner.total n)
    ((Inner.entries n).take i ++ middle :: (Inner.entries n).drop i)
    ((Inner.kids n).take i ++ left :: right :: (Inner.kids n).drop (i + 1)))

/-- `merge`: child `i`, entry `i` and child `i + 1` become child `i`. -/
def mergeKids {α : Type} (h : Nat) (n : Node α (h + 1)) (i : Nat) : Option (Node α (h + 1)) := do
  let joined := joinNodes h (← listAt? (Inner.kids n) i) (← listAt? (Inner.entries n) i) (← listAt? (Inner.kids n) (i + 1))
  some (Inner.mk (Inner.total n)
    ((Inner.entries n).take i ++ (Inner.entries n).drop (i + 1))
    ((Inner.kids n).take i ++ joined :: (Inner.kids n).drop (i + 2)))

/-- Puts back children `i` and `i + 1` and the entry between them. -/
def setPair {α : Type} (h : Nat) (n : Node α (h + 1)) (i : Nat)
    (a : Node α h) (e : α) (b : Node α h) : Node α (h + 1) :=
  Inner.mk (Inner.total n) ((Inner.entries n).set i e) (((Inner.kids n).set i a).set (i + 1) b)

/-! ## Reading -/

def atRank {α : Type} : (h : Nat) → Node α h → Nat → Option α
  | 0, n, rank => listAt? (Leaf.entries n) rank
  | h + 1, n, rank => do
    let (i, inside) := childAt ((Inner.kids n).map (total h)) rank
    let kid ← listAt? (Inner.kids n) i
    if inside = total h kid then listAt? (Inner.entries n) i else atRank h kid inside

/-- Binary search in one node: the place and whether the key is there.
    `probe` compares the key with an entry. -/
def search {α : Type} (probe : α → Ordering) (es : List α) : Nat → Nat → Nat → Nat × Bool
  | 0, low, _ => (low, false)
  | fuel + 1, low, high =>
    if low < high then
      let middle := (low + high) / 2
      match listAt? es middle with
      | none => (low, false)
      | some e =>
        match probe e with
        | .eq => (middle, true)
        | .lt => search probe es fuel low middle
        | .gt => search probe es fuel (middle + 1) high
    else (low, false)

/-- `fortis_tree_find`: the rank, and whether the key is there. -/
def find {α : Type} (probe : α → Ordering) : (h : Nat) → Node α h → Nat × Bool
  | 0, n => search probe (Leaf.entries n) (Leaf.entries n).length 0 (Leaf.entries n).length
  | h + 1, n =>
    let es := Inner.entries n
    let (low, found) := search probe es es.length 0 es.length
    let before := low + (((Inner.kids n).take low).map (total h)).sum
    match listAt? (Inner.kids n) low with
    | none => (before, found)
    | some kid =>
      if found then (before + total h kid, true)
      else
        let (rank, inside) := find probe h kid
        (before + rank, inside)

/-! ## Insertion and removal -/

/-- The loop of `fortis_tree_insert` below a node that is not full. -/
def insertInto {α : Type} : (h : Nat) → Node α h → Nat → α → Option (Node α h)
  | 0, n, rank, x =>
    some (Leaf.mk (Leaf.total n + 1) ((Leaf.entries n).take rank ++ x :: (Leaf.entries n).drop rank))
  | h + 1, n, rank, x => do
    let (i, inside) := childAt ((Inner.kids n).map (total h)) rank
    let (n, i, inside) ←
      if count h (← listAt? (Inner.kids n) i) = most then do
        let n ← splitKid h n i
        let left := total h (← listAt? (Inner.kids n) i)
        some (if inside > left then (n, i + 1, inside - (left + 1)) else (n, i, inside))
      else some (n, i, inside)
    let kid ← insertInto h (← listAt? (Inner.kids n) i) inside x
    some (Inner.mk (Inner.total n + 1) (Inner.entries n) ((Inner.kids n).set i kid))

def lastEntry {α : Type} : (h : Nat) → Node α h → Option α
  | 0, n => (Leaf.entries n).getLast?
  | h + 1, n => (Inner.kids n).getLast?.bind (lastEntry h)

def firstEntry {α : Type} : (h : Nat) → Node α h → Option α
  | 0, n => (Leaf.entries n).head?
  | h + 1, n => (Inner.kids n).head?.bind (firstEntry h)

/-- What `fortis_tree_remove` does in an inner node before it goes down: the
    node, the child to enter, and the rank inside it. -/
def prepare {α : Type} (h : Nat) (n : Node α (h + 1)) (rank : Nat) :
    Option (Node α (h + 1) × Nat × Nat) := do
  let (i, inside) := childAt ((Inner.kids n).map (total h)) rank
  let kid ← listAt? (Inner.kids n) i
  let rich := fun i => (listAt? (Inner.kids n) i).any fun kid => least ≤ count h kid
  if inside = total h kid then
    if rich i then
      let e ← lastEntry h kid
      some (Inner.mk (Inner.total n) ((Inner.entries n).set i e) (Inner.kids n), i, inside - 1)
    else if rich (i + 1) then
      let e ← firstEntry h (← listAt? (Inner.kids n) (i + 1))
      some (Inner.mk (Inner.total n) ((Inner.entries n).set i e) (Inner.kids n), i + 1, 0)
    else
      some (← mergeKids h n i, i, inside)
  else if rich i then some (n, i, inside)
  else if 0 < i ∧ rich (i - 1) then
    let (a, e, b, moved) ←
      fromLeft h (← listAt? (Inner.kids n) (i - 1)) (← listAt? (Inner.entries n) (i - 1)) kid
    some (setPair h n (i - 1) a e b, i, inside + moved)
  else if i < (Inner.entries n).length ∧ rich (i + 1) then
    let (a, e, b) ← fromRight h kid (← listAt? (Inner.entries n) i) (← listAt? (Inner.kids n) (i + 1))
    some (setPair h n i a e b, i, inside)
  else if i < (Inner.entries n).length then
    some (← mergeKids h n i, i, inside)
  else
    let before := total h (← listAt? (Inner.kids n) (i - 1))
    some (← mergeKids h n (i - 1), i - 1, inside + before + 1)

def removeFrom {α : Type} : (h : Nat) → Node α h → Nat → Option (Node α h)
  | 0, n, rank =>
    some (Leaf.mk (Leaf.total n - 1) ((Leaf.entries n).take rank ++ (Leaf.entries n).drop (rank + 1)))
  | h + 1, n, rank => do
    let (n, i, inside) ← prepare h n rank
    let kid ← removeFrom h (← listAt? (Inner.kids n) i) inside
    some (Inner.mk (Inner.total n - 1) (Inner.entries n) ((Inner.kids n).set i kid))

/-! ## The whole tree -/

inductive Tree (α : Type) where
  | empty
  | root (h : Nat) (n : Node α h)

def Tree.list {α : Type} : Tree α → List α
  | .empty => []
  | .root h n => toList h n

def Tree.Good {α : Type} : Tree α → Prop
  | .empty => True
  | .root h n => Formal.Tree.Good h 1 n

def Tree.at {α : Type} : Tree α → Nat → Option α
  | .empty, _ => none
  | .root h n, rank => if rank < total h n then atRank h n rank else none

def Tree.find {α : Type} (probe : α → Ordering) : Tree α → Nat × Bool
  | .empty => (0, false)
  | .root h n => Formal.Tree.find probe h n

def Tree.insert {α : Type} (tree : Tree α) (rank : Nat) (x : α) : Option (Tree α) :=
  match tree with
  | .empty => (insertInto 0 (Leaf.mk 0 []) rank x).map (.root 0)
  | .root h n =>
    if count h n = most then do
      let top : Node α (h + 1) := Inner.mk (total h n) [] [n]
      (insertInto (h + 1) (← splitKid h top 0) rank x).map (.root (h + 1))
    else (insertInto h n rank x).map (.root h)

/-- An emptied root gives its place to its only child. -/
def Tree.lower {α : Type} : (h : Nat) → Node α h → Option (Tree α)
  | 0, n => some (if (Leaf.entries n).isEmpty then .empty else .root 0 n)
  | h + 1, n =>
    if (Inner.entries n).isEmpty then (Inner.kids n).head?.map (.root h) else some (.root (h + 1) n)

def Tree.remove {α : Type} (tree : Tree α) (rank : Nat) : Option (Tree α) :=
  match tree with
  | .empty => none
  | .root h n => (removeFrom h n rank).bind (Tree.lower h)

/-- The entries are in the order that `probe` sees: first those before the
    key, then at most one equal to it, then those after it. -/
def Ordered {α : Type} (probe : α → Ordering) (es : List α) : Prop :=
  es.Pairwise fun a b =>
    (probe a = .eq → probe b = .lt) ∧ (probe a = .lt → probe b = .lt)

end Formal.Tree
