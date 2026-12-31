/-!
Specification of ownership move algebra, field paths, and loan overlap, mirroring:
- `crates/fortis-check/src/moves.rs` (`assign`, `still_here`,
  `field_paths_overlap`, `record_moved`, `record_whole`, `merge_given`,
  `paths_overlap`, `lent_path`)

No `import Lean`. Total, pure definitions only.
-/

namespace Formal.Moves

/-- Path of record fields from a place root; `[]` is the whole name. -/
abbrev FieldPath := List Nat

/-- Set of paths already given away. -/
abbrev MovedSet := List FieldPath

/-- `p` is a prefix of `q` (`q.starts_with(p)` in Rust). -/
def isPrefix (p q : FieldPath) : Bool :=
  match p with
  | [] => true
  | x :: xs =>
    match q with
    | [] => false
    | y :: ys => decide (x = y) && isPrefix xs ys

/-- Two field paths overlap when one is a prefix of the other
(`field_paths_overlap`, `moves.rs:1592-1594`). -/
def fieldPathsOverlap (a b : FieldPath) : Bool :=
  match a with
  | [] => true
  | x :: xs =>
    match b with
    | [] => true
    | y :: ys => decide (x = y) && fieldPathsOverlap xs ys

/-- No duplicates and no strict-prefix pairs in the moved set. -/
def Antichain (s : MovedSet) : Prop :=
  s.Pairwise (fun a b => (!isPrefix a b && !isPrefix b a) = true)

/-- Record a given-away path (`record_moved`, `moves.rs:1598-1608`). -/
def recordMoved (s : MovedSet) (p : FieldPath) : MovedSet :=
  if s.any (fun old => decide (old = p)) then
    s
  else
    let kept := s.filter (fun old => !isPrefix p old)
    if kept.any (fun old => isPrefix old p) then
      kept
    else
      kept ++ [p]

/-- Give away a whole name (`record_whole`, `moves.rs:1611-1621`). -/
def recordWhole (s : MovedSet) : MovedSet :=
  recordMoved s []

/-- Merge moved paths of two branches (`merge_given`, `moves.rs:1624-1630`). -/
def mergeMoved (dst src : MovedSet) : MovedSet :=
  List.foldl (fun acc m => recordMoved acc m) dst src

/-- Is the place at path `p` blocked by the moved set (`still_here`,
`moves.rs:1159-1161`)? -/
def isBlocked (s : MovedSet) (p : FieldPath) : Bool :=
  s.any (fun m => fieldPathsOverlap m p)

/-- Effect of assigning to a field path (`moves.rs:283-312`).
Whole assignment clears all moved paths; an indexed write errors iff
`p` is currently blocked and otherwise leaves the moved set unchanged;
a non-indexed field write errors when an ancestor is moved, otherwise
clears moved paths at or under `p`. -/
def assignField (s : MovedSet) (p : FieldPath) (indexed : Bool) :
    Option MovedSet :=
  if decide (p = []) && !indexed then
    some []
  else if indexed then
    if isBlocked s p then none else some s
  else if s.any (fun m => m.length < p.length && isPrefix m p) then
    none
  else
    some (s.filter (fun m => !isPrefix p m))

/-- One path step for a loan or walk (`PathStep`, `moves.rs:1818-1823`). -/
inductive PathStep where
  | field (f : Nat)
  | number (n : Nat)
  | computed
  deriving DecidableEq, Repr, Inhabited

instance : BEq PathStep where
  beq a b := decide (a = b)

/-- Path overlap for loans and walks (`paths_overlap`, `moves.rs:1696-1710`).
Different static field names do not overlap; equal fields, prefix paths,
and any two indices of one container overlap conservatively. -/
def pathsOverlap (a b : List PathStep) : Bool :=
  match a with
  | [] => true
  | x :: xs =>
    match b with
    | [] => true
    | y :: ys =>
      match x with
      | .field fa =>
        match y with
        | .field fb => decide (fa = fb) && pathsOverlap xs ys
        | .number _ => false
        | .computed => false
      | .number _ =>
        match y with
        | .field _ => false
        | .number _ => true
        | .computed => true
      | .computed =>
        match y with
        | .field _ => false
        | .number _ => true
        | .computed => true

/-- How a place is touched (`Touch`, `moves.rs:1786-1796`). -/
inductive Touch where
  | read
  | write
  | replace
  deriving DecidableEq, Repr, Inhabited

/-- Conflict between a live loan and a touch (`lent_path`,
`moves.rs:2800-2803`): a mutable loan conflicts with every touch; a shared
loan conflicts with any non-read touch. -/
def loanConflicts (change : Bool) (loanPath touchPath : List PathStep)
    (touch : Touch) : Bool :=
  pathsOverlap loanPath touchPath &&
    (change ||
      match touch with
      | .read => false
      | .write => true
      | .replace => true)

/-- Reading a field of a fault that carries views keeps the loan as it is
(`moves.rs`, `Value::project`). -/
def projectLoan (carrier : Bool) (loan : List PathStep) (step : PathStep) :
    List PathStep :=
  if carrier then loan else loan ++ [step]

/-- What a loan is rooted at. -/
inductive Root where
  | reference | owner
  deriving DecidableEq, Repr

instance : BEq Root where
  beq a b := decide (a = b)

/-- A fault may leave when every root is a reference (`moves.rs`, return check). -/
def mayLeave (roots : List Root) : Bool := roots.all (· == .reference)

end Formal.Moves
