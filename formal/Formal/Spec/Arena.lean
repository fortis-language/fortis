/-!
Specification of the static arena capacity lower bound, mirroring:
- `crates/fortis-check/src/static_arena.rs` (`block`, `exits`)

No `import Lean`. Total, pure definitions only.
-/

namespace Formal.Arena

inductive AStmt where
  | alloc (bytes : Nat)
  | exit (bytes : Nat)
  | ifKnown (condVal : Bool) (condBytes : Nat) (th el : List AStmt)
  | ifDyn (condBytes : Nat) (th el : List AStmt)
  | whileStmt (condBytes : Nat) (body : List AStmt)
  | undoStmt (body : List AStmt)
  deriving Repr, BEq, Inhabited

-- `AStmt` is nested through `List AStmt`, so the stock `deriving DecidableEq`
-- handler of this toolchain does not apply. The explicit instance below provides
-- the same `DecidableEq AStmt` interface constructively.

mutual
def AStmt.decEq (a b : AStmt) : Decidable (a = b) :=
  match a with
  | .alloc x =>
    match b with
    | .alloc y =>
      if h : x = y then isTrue (by subst h; rfl)
      else isFalse (by intro e; cases e; exact h rfl)
    | .exit _ => isFalse (by intro e; cases e)
    | .ifKnown _ _ _ _ => isFalse (by intro e; cases e)
    | .ifDyn _ _ _ => isFalse (by intro e; cases e)
    | .whileStmt _ _ => isFalse (by intro e; cases e)
    | .undoStmt _ => isFalse (by intro e; cases e)
  | .exit x =>
    match b with
    | .alloc _ => isFalse (by intro e; cases e)
    | .exit y =>
      if h : x = y then isTrue (by subst h; rfl)
      else isFalse (by intro e; cases e; exact h rfl)
    | .ifKnown _ _ _ _ => isFalse (by intro e; cases e)
    | .ifDyn _ _ _ => isFalse (by intro e; cases e)
    | .whileStmt _ _ => isFalse (by intro e; cases e)
    | .undoStmt _ => isFalse (by intro e; cases e)
  | .ifKnown b1 c1 t1 e1 =>
    match b with
    | .alloc _ => isFalse (by intro e; cases e)
    | .exit _ => isFalse (by intro e; cases e)
    | .ifKnown b2 c2 t2 e2 =>
      if hb : b1 = b2 then
        if hc : c1 = c2 then
          match AStmt.decEqList t1 t2 with
          | isFalse ht => isFalse (by intro e; cases e; exact ht rfl)
          | isTrue ht =>
            match AStmt.decEqList e1 e2 with
            | isFalse he => isFalse (by intro e; cases e; exact he rfl)
            | isTrue he => isTrue (by subst hb; subst hc; rw [ht, he])
        else isFalse (by intro e; cases e; exact hc rfl)
      else isFalse (by intro e; cases e; exact hb rfl)
    | .ifDyn _ _ _ => isFalse (by intro e; cases e)
    | .whileStmt _ _ => isFalse (by intro e; cases e)
    | .undoStmt _ => isFalse (by intro e; cases e)
  | .ifDyn c1 t1 e1 =>
    match b with
    | .alloc _ => isFalse (by intro e; cases e)
    | .exit _ => isFalse (by intro e; cases e)
    | .ifKnown _ _ _ _ => isFalse (by intro e; cases e)
    | .ifDyn c2 t2 e2 =>
      if hc : c1 = c2 then
        match AStmt.decEqList t1 t2 with
        | isFalse ht => isFalse (by intro e; cases e; exact ht rfl)
        | isTrue ht =>
          match AStmt.decEqList e1 e2 with
          | isFalse he => isFalse (by intro e; cases e; exact he rfl)
          | isTrue he => isTrue (by subst hc; rw [ht, he])
      else isFalse (by intro e; cases e; exact hc rfl)
    | .whileStmt _ _ => isFalse (by intro e; cases e)
    | .undoStmt _ => isFalse (by intro e; cases e)
  | .whileStmt c1 b1 =>
    match b with
    | .alloc _ => isFalse (by intro e; cases e)
    | .exit _ => isFalse (by intro e; cases e)
    | .ifKnown _ _ _ _ => isFalse (by intro e; cases e)
    | .ifDyn _ _ _ => isFalse (by intro e; cases e)
    | .whileStmt c2 b2 =>
      if hc : c1 = c2 then
        match AStmt.decEqList b1 b2 with
        | isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
        | isTrue hb => isTrue (by subst hc; rw [hb])
      else isFalse (by intro e; cases e; exact hc rfl)
    | .undoStmt _ => isFalse (by intro e; cases e)
  | .undoStmt b1 =>
    match b with
    | .alloc _ => isFalse (by intro e; cases e)
    | .exit _ => isFalse (by intro e; cases e)
    | .ifKnown _ _ _ _ => isFalse (by intro e; cases e)
    | .ifDyn _ _ _ => isFalse (by intro e; cases e)
    | .whileStmt _ _ => isFalse (by intro e; cases e)
    | .undoStmt b2 =>
      match AStmt.decEqList b1 b2 with
      | isFalse hb => isFalse (by intro e; cases e; exact hb rfl)
      | isTrue hb => isTrue (by rw [hb])

def AStmt.decEqList (xs ys : List AStmt) : Decidable (xs = ys) :=
  match xs with
  | [] =>
    match ys with
    | [] => isTrue rfl
    | _ :: _ => isFalse (by intro h; cases h)
  | x :: xs' =>
    match ys with
    | [] => isFalse (by intro h; cases h)
    | y :: ys' =>
      match AStmt.decEq x y with
      | isFalse h => isFalse (by intro he; cases he; exact h rfl)
      | isTrue hx =>
        match AStmt.decEqList xs' ys' with
        | isFalse h => isFalse (by intro he; cases he; exact h rfl)
        | isTrue hxs => isTrue (by rw [hx, hxs])
end

instance : DecidableEq AStmt := AStmt.decEq

-- `exits` from `static_arena.rs:358-420`: an `if` exits if either branch
-- contains an exit; a `while` exits if its body contains an early return.
mutual
def stmtExits (s : AStmt) : Bool :=
  match s with
  | .alloc _ => false
  | .exit _ => true
  | .ifKnown _ _ th el => blockExits th || blockExits el
  | .ifDyn _ th el => blockExits th || blockExits el
  | .whileStmt _ body => blockExits body
  | .undoStmt _ => false

def blockExits (ss : List AStmt) : Bool :=
  match ss with
  | [] => false
  | s :: rest => stmtExits s || blockExits rest
end

-- Per-instruction lower bound matching `static_arena.rs:128-196`.
mutual
def lowerStmt (s : AStmt) : Nat :=
  match s with
  | .alloc n => n
  | .exit n => n
  | .ifKnown b c th el =>
    match b with
    | true => c + lowerBlock th
    | false => c + lowerBlock el
  | .ifDyn c th el => c + Nat.min (lowerBlock th) (lowerBlock el)
  | .whileStmt c _ => c
  | .undoStmt _ => 0

-- Lower bound for a statement block: sum until and including the first
-- syntactically exiting statement.
def lowerBlock (ss : List AStmt) : Nat :=
  match ss with
  | [] => 0
  | s :: rest =>
    match stmtExits s with
    | true => lowerStmt s
    | false => lowerStmt s + lowerBlock rest
end

/-- Operational semantics of one concrete execution path of a block.
`ExecBlock ss bytes exited` means that a path through `ss` consumes `bytes`
bytes in the arena and finishes with early-exit flag `exited`.
`extra` parameters model unknown or dynamic placements.
Loop iterations either finish normally (`whileStep`) or exit early (`whileExit`). -/
inductive ExecBlock : List AStmt → Nat → Bool → Prop where
  | nil : ExecBlock [] 0 false
  | alloc (n extra : Nat) (rest : List AStmt) (bytes : Nat) (exited : Bool)
      (h : ExecBlock rest bytes exited) :
      ExecBlock (.alloc n :: rest) (n + extra + bytes) exited
  | exit (n extra : Nat) (rest : List AStmt) :
      ExecBlock (.exit n :: rest) (n + extra) true
  | ifKnownTrue (c : Nat) (th el rest : List AStmt) (bytes : Nat) (exited : Bool)
      (h : ExecBlock (th ++ rest) bytes exited) :
      ExecBlock (.ifKnown true c th el :: rest) (c + bytes) exited
  | ifKnownFalse (c : Nat) (th el rest : List AStmt) (bytes : Nat) (exited : Bool)
      (h : ExecBlock (el ++ rest) bytes exited) :
      ExecBlock (.ifKnown false c th el :: rest) (c + bytes) exited
  | ifDynLeft (c : Nat) (th el rest : List AStmt) (bytes : Nat) (exited : Bool)
      (h : ExecBlock (th ++ rest) bytes exited) :
      ExecBlock (.ifDyn c th el :: rest) (c + bytes) exited
  | ifDynRight (c : Nat) (th el rest : List AStmt) (bytes : Nat) (exited : Bool)
      (h : ExecBlock (el ++ rest) bytes exited) :
      ExecBlock (.ifDyn c th el :: rest) (c + bytes) exited
  | whileStop (c : Nat) (body rest : List AStmt) (bytes : Nat) (exited : Bool)
      (h : ExecBlock rest bytes exited) :
      ExecBlock (.whileStmt c body :: rest) (c + bytes) exited
  | whileStep (c : Nat) (body rest : List AStmt) (b b2 : Nat) (exited : Bool)
      (hbody : ExecBlock body b false)
      (hloop : ExecBlock (.whileStmt c body :: rest) b2 exited) :
      ExecBlock (.whileStmt c body :: rest) (c + b + b2) exited
  | whileExit (c : Nat) (body rest : List AStmt) (b : Nat)
      (hbody : ExecBlock body b true) :
      ExecBlock (.whileStmt c body :: rest) (c + b) true
  | undo (body : List AStmt) (extra : Nat) (rest : List AStmt) (bytes : Nat)
      (exited : Bool) (h : ExecBlock rest bytes exited) :
      ExecBlock (.undoStmt body :: rest) (extra + bytes) exited

end Formal.Arena
