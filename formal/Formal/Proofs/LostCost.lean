import Formal.Spec.LostCost

namespace Formal.Proofs.LostCost

open Formal.LostCost

-- Part 1: Lost absence proofs (`lost.rs`)

theorem carries_optional_unit_false :
    carries (.optional .unit) = false := rfl

theorem carries_optional_nonUnit_true :
    carries (.optional .nonUnit) = true := rfl

theorem carries_non_optional_false :
    carries .unit = false ∧ carries .nonUnit = false :=
  ⟨rfl, rfl⟩

theorem tail_answer_never_thrownAway (ty : LostTy) (isLeaving : Bool) (reads : List Nat) :
    thrownAway (.exprStmt ty true isLeaving reads) = false := rfl

theorem leaving_never_thrownAway (ty : LostTy) (isTailAnswer : Bool) (reads : List Nat) :
    thrownAway (.exprStmt ty isTailAnswer true reads) = false := by
  cases isTailAnswer <;> rfl

theorem thrownAway_iff (s : LStmt) :
    thrownAway s = true ↔
      ∃ ty reads, s = .exprStmt ty false false reads ∧ carries ty = true := by
  cases s with
  | exprStmt ty isTailAnswer isLeaving reads =>
    cases isTailAnswer with
    | true =>
      exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, heq, _⟩ => by cases heq⟩
    | false =>
      cases isLeaving with
      | true =>
        exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, heq, _⟩ => by cases heq⟩
      | false =>
        exact ⟨fun h => ⟨ty, reads, rfl, h⟩, fun ⟨_, _, heq, hc⟩ => by cases heq; exact hc⟩
  | letStmt var ty reads =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, heq, _⟩ => by cases heq⟩
  | assignStmt var ty isSubplace isCompound rhsReads =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, heq, _⟩ => by cases heq⟩
  | otherStmt reads =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_, _, heq, _⟩ => by cases heq⟩

theorem compound_assign_never_overwrittenUnread
    (prefixRev : List LStmt) (target : Nat) (ty : LostTy)
    (isSubplace : Bool) (isCompound : Bool) (rhsReads : List Nat)
    (h : isSubplace = true ∨ isCompound = true) :
    overwrittenUnreadAt prefixRev
      (.assignStmt target ty isSubplace isCompound rhsReads) = false := by
  rcases h with rfl | rfl
  · rfl
  · cases isSubplace <;> rfl

theorem read_between_prevents_overwrittenUnread
    (prefixRev : List LStmt) (target : Nat) (ty : LostTy) (rhsReads : List Nat)
    (prev : LStmt) (between : List LStmt)
    (hfind : findLastWrite prefixRev target = some (prev, between))
    (hread : between.any (fun st => stmtReadsVar st target) = true) :
    overwrittenUnreadAt prefixRev (.assignStmt target ty false false rhsReads) = false := by
  simp only [overwrittenUnreadAt]
  rw [hfind]
  change (if (between.any (fun st => stmtReadsVar st target) || rhsReads.contains target) = true
          then false else (writtenTy prev).isSome) = false
  rw [hread, Bool.true_or]
  rfl

theorem rhs_self_read_prevents_overwrittenUnread
    (prefixRev : List LStmt) (target : Nat) (ty : LostTy) (rhsReads : List Nat)
    (hself : rhsReads.contains target = true) :
    overwrittenUnreadAt prefixRev (.assignStmt target ty false false rhsReads) = false := by
  simp only [overwrittenUnreadAt]
  cases findLastWrite prefixRev target with
  | none => rfl
  | some pair =>
    cases pair with
    | mk prev between =>
      change (if (between.any (fun st => stmtReadsVar st target) || rhsReads.contains target) = true
              then false else (writtenTy prev).isSome) = false
      rw [hself, Bool.or_true]
      rfl

theorem overwritten_unread_witness :
    countLostErrors
      [.letStmt 0 (.optional .nonUnit) [],
       .assignStmt 0 (.optional .nonUnit) false false []] = 1 := rfl

theorem discard_between_prevents_overwrittenUnread_witness :
    countLostErrors
      [.letStmt 0 (.optional .nonUnit) [],
       .otherStmt [0],
       .assignStmt 0 (.optional .nonUnit) false false []] = 0 := rfl

theorem let_between_reading_prevents_overwrittenUnread_witness :
    countLostErrors
      [.letStmt 0 (.optional .nonUnit) [],
       .letStmt 1 .nonUnit [0],
       .assignStmt 0 (.optional .nonUnit) false false []] = 0 := rfl

-- Part 2: Semantic cost proofs (`cost.rs`)

theorem requestsMemory_iff (k : SpendKind) :
    k.requestsMemory = true ↔ k = .allocation ∨ k = .copy := by
  cases k <;> simp [SpendKind.requestsMemory]

theorem indirection_allowed_under_noAlloc (t : CostTy) :
    noAllocOk (placeReadSpend t).toList = true := by
  unfold placeReadSpend
  cases t.shared <;> rfl

theorem allocation_and_copy_rejected_under_noAlloc :
    noAllocOk [.allocation] = false ∧ noAllocOk [.copy] = false :=
  ⟨rfl, rfl⟩

theorem shared_optional_transparent (t : CostTy) :
    CostTy.shared (.optional t) = CostTy.shared t := rfl

theorem shared_classification_witness :
    CostTy.shared .scalar = false ∧
    CostTy.shared .structTy = false ∧
    CostTy.shared .str = true ∧
    CostTy.shared .list = true ∧
    CostTy.shared .map = true ∧
    CostTy.shared .cell = true ∧
    CostTy.shared .dataHandle = true ∧
    CostTy.shared (.optional .list) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Formal.Proofs.LostCost
