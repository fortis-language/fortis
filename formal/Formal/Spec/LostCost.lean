namespace Formal.LostCost

/-!
Formal model of:
1. Lost absence rules (`crates/fortis-check/src/lost.rs`, Law #4).
2. Semantic cost classification (`crates/fortis-check/src/cost.rs`, Law #2).
-/

-- Part 1: Lost absence (`lost.rs`)

/-- Type projection relevant to `lost.rs:21-23`. -/
inductive LostTy where
  | unit
  | nonUnit
  | optional (inner : LostTy)
  deriving DecidableEq, Repr, Inhabited

instance : BEq LostTy where
  beq a b := decide (a = b)

/-- 1-to-1 with `lost.rs:21-23`: `matches!(ty, Ty::Optional(inner) if **inner != Ty::Unit)`. -/
def carries : LostTy → Bool
  | .unit => false
  | .nonUnit => false
  | .optional inner =>
    match inner with
    | .unit => false
    | .nonUnit => true
    | .optional _ => true

/-- Statement projection relevant to `lost.rs`.
    `isLeaving` models `leaves(e)` (`OrReturn` or `opt.or_stop()`).
    `reads` / `rhsReads` record variables read in each statement's expressions
    (mirroring `walk::statements_with` in `lost.rs:145-156`).
    `isSubplace` models `deref.is_some() || !path.is_empty()` (`lost.rs:119,134`).
    `isCompound` models `op.is_some()` (`lost.rs:121`). -/
inductive LStmt where
  | exprStmt (ty : LostTy) (isTailAnswer : Bool) (isLeaving : Bool) (reads : List Nat)
  | letStmt (var : Nat) (ty : LostTy) (reads : List Nat)
  | assignStmt (var : Nat) (ty : LostTy) (isSubplace : Bool) (isCompound : Bool)
      (rhsReads : List Nat)
  | otherStmt (reads : List Nat)
  deriving DecidableEq, Repr, Inhabited

instance : BEq LStmt where
  beq a b := decide (a = b)

/-- 1-to-1 with `lost.rs:48-77`: expression statement carrying `~T` (`T ≠ ()`)
    that is neither a tail answer nor a leaving form. -/
def thrownAway : LStmt → Bool
  | .exprStmt ty isTailAnswer isLeaving _ =>
    !isTailAnswer && !isLeaving && carries ty
  | .letStmt _ _ _ => false
  | .assignStmt _ _ _ _ _ => false
  | .otherStmt _ => false

/-- Walk statements preceding the current assignment (in reverse program order,
    most recent first) to find the nearest earlier `letStmt target` or
    whole-name `assignStmt target _ false _ _` (`a.deref.is_none() && a.path.is_empty()`),
    1-to-1 with `lost.rs:125-145`. Accumulates intervening statements in forward order. -/
def findLastWriteGo (target : Nat) (between : List LStmt) :
    List LStmt → Option (LStmt × List LStmt)
  | [] => none
  | prev :: rest =>
    match prev with
    | .letStmt v _ _ =>
      if v == target then some (prev, between)
      else findLastWriteGo target (prev :: between) rest
    | .assignStmt v _ isSubplace _ _ =>
      match isSubplace with
      | false =>
        if v == target then some (prev, between)
        else findLastWriteGo target (prev :: between) rest
      | true => findLastWriteGo target (prev :: between) rest
    | .exprStmt _ _ _ _ => findLastWriteGo target (prev :: between) rest
    | .otherStmt _ => findLastWriteGo target (prev :: between) rest

/-- 1-to-1 with `lost.rs:125-145`. -/
def findLastWrite (prefixRev : List LStmt) (target : Nat) :
    Option (LStmt × List LStmt) :=
  findLastWriteGo target [] prefixRev

/-- Checks whether a statement mentions `target` as a read
    (models `walk::statements_with` + `mark` in `lost.rs:146-156`). -/
def stmtReadsVar (s : LStmt) (target : Nat) : Bool :=
  match s with
  | .exprStmt _ _ _ reads => reads.contains target
  | .letStmt _ _ reads => reads.contains target
  | .assignStmt _ _ _ _ rhsReads => rhsReads.contains target
  | .otherStmt reads => reads.contains target

/-- 1-to-1 with `lost.rs:186-199` for typed statements:
    returns `some ty` when the prior write carries `~T` with `T ≠ ()`. -/
def writtenTy : LStmt → Option LostTy
  | .letStmt _ ty _ => if carries ty then some ty else none
  | .assignStmt _ ty _ _ _ => if carries ty then some ty else none
  | .exprStmt _ _ _ _ => none
  | .otherStmt _ => none

/-- 1-to-1 with `lost.rs:108-199`: reports `E7010` ("the absence is overwritten unread")
    when a simple assignment (`!isSubplace && !isCompound`) overwrites an unread prior
    write carrying `~T` (`T ≠ ()`). -/
def overwrittenUnreadAt (prefixRev : List LStmt) (s : LStmt) : Bool :=
  match s with
  | .assignStmt target _ isSubplace isCompound rhsReads =>
    match isSubplace with
    | true => false
    | false =>
      match isCompound with
      | true => false
      | false =>
        match findLastWrite prefixRev target with
        | none => false
        | some (prev, between) =>
          let readBetween := between.any (fun st => stmtReadsVar st target)
          let readInRhs := rhsReads.contains target
          if readBetween || readInRhs then false
          else (writtenTy prev).isSome
  | .exprStmt _ _ _ _ => false
  | .letStmt _ _ _ => false
  | .otherStmt _ => false

/-- Tail-recursive counter for `E7010` errors (`thrownAway` + `overwrittenUnreadAt`)
    across a block. -/
def countLostErrorsGo (prefixRev : List LStmt) : List LStmt → Nat
  | [] => 0
  | s :: rest =>
    let here :=
      (if thrownAway s then 1 else 0) +
      (if overwrittenUnreadAt prefixRev s then 1 else 0)
    here + countLostErrorsGo (s :: prefixRev) rest

/-- Total number of `E7010` diagnostics emitted for `block`. -/
def countLostErrors (block : List LStmt) : Nat :=
  countLostErrorsGo [] block

-- Part 2: Semantic cost (`cost.rs`)

/-- 1-to-1 with `cost.rs:56-60`. -/
inductive SpendKind where
  | allocation
  | copy
  | indirection
  deriving DecidableEq, Repr, Inhabited

instance : BEq SpendKind where
  beq a b := decide (a = b)

/-- 1-to-1 with `cost.rs:64-66`. -/
def SpendKind.requestsMemory : SpendKind → Bool
  | .allocation => true
  | .copy => true
  | .indirection => false

/-- Type projection relevant to `cost.rs:240-250`. -/
inductive CostTy where
  | scalar
  | str
  | list
  | map
  | cell
  | structTy
  | dataHandle
  | optional (inner : CostTy)
  deriving DecidableEq, Repr, Inhabited

instance : BEq CostTy where
  beq a b := decide (a = b)

/-- 1-to-1 with `cost.rs:240-250`. -/
def CostTy.shared : CostTy → Bool
  | .str => true
  | .list => true
  | .map => true
  | .cell => true
  | .dataHandle => true
  | .optional inner => inner.shared
  | .scalar => false
  | .structTy => false

/-- 1-to-1 with `cost.rs:302-322`. -/
def placeReadSpend (t : CostTy) : Option SpendKind :=
  if t.shared then some .indirection else none

/-- A list of spends satisfies `(no_alloc)` iff none requests memory. -/
def noAllocOk (spends : List SpendKind) : Bool :=
  spends.all (fun k => !k.requestsMemory)

end Formal.LostCost
