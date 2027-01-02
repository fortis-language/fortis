import Formal.Spec.Layout

/-!
Model of `refuse_value_rings` (`E4036`) and `refuse_growing_types` (`E4043`)
of `fortis-check/src/data.rs`.

For `E4036` a node is a type and an edge goes to a part held by value. For
`E4043` a node is a parameter of a type and an edge goes to the parameter it
flows into; `grows` marks a parameter that is wrapped on the way.
-/

namespace Formal.TypeRings

structure Edge where
  source : Nat
  target : Nat
  grows : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Nodes that `now` leads to and that are not known yet. -/
def fresh (edges : List Edge) (known : List Nat) (now : Nat) : List Nat :=
  edges.foldl (fun out e =>
    if e.source = now ∧ (known ++ out).contains e.target = false then
      out ++ [e.target]
    else out) []

/-- The loop over `reached`; `next` counts the nodes already looked at. -/
def reachFrom (edges : List Edge) : Nat → Nat → List Nat → List Nat
  | 0, _, reached => reached
  | fuel + 1, next, reached =>
    match Formal.Layout.listAt? reached next with
    | none => reached
    | some now => reachFrom edges fuel (next + 1) (reached ++ fresh edges reached now)

def reach (edges : List Edge) (start : Nat) : List Nat :=
  reachFrom edges (edges.length + 2) 0 [start]

/-- `E4036` for one type. -/
def ring (edges : List Edge) (type : Nat) : Bool :=
  edges.any fun e => e.source == type && (reach edges e.target).contains type

/-- `E4043` for a program. -/
def endless (edges : List Edge) : Bool :=
  edges.any fun e => e.grows && (reach edges e.target).contains e.source

inductive Path (edges : List Edge) : Nat → List Edge → Nat → Prop where
  | here (a : Nat) : Path edges a [] a
  | step (e : Edge) (path : List Edge) (b : Nat) (known : e ∈ edges)
      (rest : Path edges e.target path b) : Path edges e.source (e :: path) b

end Formal.TypeRings
