import Formal.Spec.Arena

namespace Formal.Proofs.Arena

open Formal.Arena

set_option maxRecDepth 4096

theorem lowerBlock_nil : lowerBlock [] = 0 := by
  simp [lowerBlock]

theorem blockExits_eq_false_iff (xs : List AStmt) :
    blockExits xs = false ↔ ∀ s ∈ xs, stmtExits s = false := by
  induction xs with
  | nil =>
    simp [blockExits]
  | cons s rest ih =>
    have hb : blockExits (s :: rest) = (stmtExits s || blockExits rest) := by
      simp [blockExits]
    have hor : (stmtExits s || blockExits rest) = false ↔
        stmtExits s = false ∧ blockExits rest = false := by
      cases stmtExits s <;> cases blockExits rest <;> simp
    rw [hb, hor, ih]
    constructor
    · intro ⟨hs, hrest⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hs
      · exact hrest x hx'
    · intro h
      constructor
      · exact h s (List.mem_cons_self ..)
      · intro x hx
        exact h x (List.mem_cons_of_mem s hx)

theorem lowerBlock_append_ge (xs ys : List AStmt) :
    lowerBlock xs ≤ lowerBlock (xs ++ ys) := by
  induction xs with
  | nil => simp [lowerBlock]
  | cons s rest ih =>
    cases hs : stmtExits s with
    | true =>
      have h1 : lowerBlock (s :: rest) = lowerStmt s := by
        simp [lowerBlock, hs]
      have h2 : lowerBlock (s :: (rest ++ ys)) = lowerStmt s := by
        simp [lowerBlock, hs]
      rw [List.cons_append, h1, h2]
      exact Nat.le_refl (lowerStmt s)
    | false =>
      have h1 : lowerBlock (s :: rest) = lowerStmt s + lowerBlock rest := by
        simp [lowerBlock, hs]
      have h2 : lowerBlock (s :: (rest ++ ys)) =
          lowerStmt s + lowerBlock (rest ++ ys) := by
        simp [lowerBlock, hs]
      rw [List.cons_append, h1, h2]
      exact Nat.add_le_add_left ih (lowerStmt s)

theorem lowerBlock_append_eq_of_blockExits_false (xs ys : List AStmt)
    (h : blockExits xs = false) :
    lowerBlock (xs ++ ys) = lowerBlock xs + lowerBlock ys := by
  induction xs with
  | nil => simp [lowerBlock]
  | cons s rest ih =>
    have hs : stmtExits s = false :=
      (blockExits_eq_false_iff (s :: rest)).1 h s
        (List.mem_cons_self ..)
    have hrest : blockExits rest = false := by
      apply (blockExits_eq_false_iff rest).2
      intro x hx
      exact (blockExits_eq_false_iff (s :: rest)).1 h x
        (List.mem_cons_of_mem s hx)
    have h1 : lowerBlock (s :: rest) = lowerStmt s + lowerBlock rest := by
      simp [lowerBlock, hs]
    have h2 : lowerBlock (s :: (rest ++ ys)) =
        lowerStmt s + lowerBlock (rest ++ ys) := by
      simp [lowerBlock, hs]
    have hih := ih hrest
    rw [List.cons_append, h1, h2, hih]
    exact (Nat.add_assoc (lowerStmt s) (lowerBlock rest) (lowerBlock ys)).symm

theorem lowerBlock_app_le (xs ys : List AStmt)
    (h : ∀ s ∈ xs, stmtExits s = false) :
    lowerBlock (xs ++ ys) = lowerBlock xs + lowerBlock ys :=
  lowerBlock_append_eq_of_blockExits_false xs ys
    ((blockExits_eq_false_iff xs).2 h)

theorem lowerBlock_ifKnown_true_le_append
    (c : Nat) (th el rest : List AStmt) :
    lowerBlock (.ifKnown true c th el :: rest) ≤ c + lowerBlock (th ++ rest) := by
  have hstmt : stmtExits (.ifKnown true c th el) =
      (blockExits th || blockExits el) := by
    simp [stmtExits]
  cases hx : (blockExits th || blockExits el) with
  | false =>
    have hbt : blockExits th = false := by
      cases h1 : blockExits th <;> cases h2 : blockExits el <;> simp_all
    have hlow : lowerBlock (.ifKnown true c th el :: rest) =
        (c + lowerBlock th) + lowerBlock rest := by
      simp [lowerBlock, lowerStmt, stmtExits, hx]
    have happ := lowerBlock_append_eq_of_blockExits_false th rest hbt
    rw [hlow, happ, Nat.add_assoc]
    exact Nat.le_refl _
  | true =>
    have hlow : lowerBlock (.ifKnown true c th el :: rest) =
        c + lowerBlock th := by
      simp [lowerBlock, lowerStmt, stmtExits, hx]
    rw [hlow]
    exact Nat.add_le_add_left (lowerBlock_append_ge th rest) c

theorem lowerBlock_ifKnown_false_le_append
    (c : Nat) (th el rest : List AStmt) :
    lowerBlock (.ifKnown false c th el :: rest) ≤ c + lowerBlock (el ++ rest) := by
  have hstmt : stmtExits (.ifKnown false c th el) =
      (blockExits th || blockExits el) := by
    simp [stmtExits]
  cases hx : (blockExits th || blockExits el) with
  | false =>
    have hbe : blockExits el = false := by
      cases h1 : blockExits th <;> cases h2 : blockExits el <;> simp_all
    have hlow : lowerBlock (.ifKnown false c th el :: rest) =
        (c + lowerBlock el) + lowerBlock rest := by
      simp [lowerBlock, lowerStmt, stmtExits, hx]
    have happ := lowerBlock_append_eq_of_blockExits_false el rest hbe
    rw [hlow, happ, Nat.add_assoc]
    exact Nat.le_refl _
  | true =>
    have hlow : lowerBlock (.ifKnown false c th el :: rest) =
        c + lowerBlock el := by
      simp [lowerBlock, lowerStmt, stmtExits, hx]
    rw [hlow]
    exact Nat.add_le_add_left (lowerBlock_append_ge el rest) c

theorem lowerBlock_ifDyn_le_append_left
    (c : Nat) (th el rest : List AStmt) :
    lowerBlock (.ifDyn c th el :: rest) ≤ c + lowerBlock (th ++ rest) := by
  have hstmt : stmtExits (.ifDyn c th el) =
      (blockExits th || blockExits el) := by
    simp [stmtExits]
  cases hx : (blockExits th || blockExits el) with
  | false =>
    have hbt : blockExits th = false := by
      cases h1 : blockExits th <;> cases h2 : blockExits el <;> simp_all
    have hlow : lowerBlock (.ifDyn c th el :: rest) =
        (c + Nat.min (lowerBlock th) (lowerBlock el)) + lowerBlock rest := by
      simp [lowerBlock, lowerStmt, stmtExits, hx]
    have happ := lowerBlock_append_eq_of_blockExits_false th rest hbt
    rw [hlow, happ]
    have hmin : Nat.min (lowerBlock th) (lowerBlock el) ≤ lowerBlock th :=
      Nat.min_le_left _ _
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left
      (Nat.add_le_add_right hmin (lowerBlock rest)) c
  | true =>
    have hlow : lowerBlock (.ifDyn c th el :: rest) =
        c + Nat.min (lowerBlock th) (lowerBlock el) := by
      simp [lowerBlock, lowerStmt, stmtExits, hx]
    rw [hlow]
    exact Nat.le_trans
      (Nat.add_le_add_left (Nat.min_le_left _ _) c)
      (Nat.add_le_add_left (lowerBlock_append_ge th rest) c)

theorem lowerBlock_ifDyn_le_append_right
    (c : Nat) (th el rest : List AStmt) :
    lowerBlock (.ifDyn c th el :: rest) ≤ c + lowerBlock (el ++ rest) := by
  have hstmt : stmtExits (.ifDyn c th el) =
      (blockExits th || blockExits el) := by
    simp [stmtExits]
  cases hx : (blockExits th || blockExits el) with
  | false =>
    have hbe : blockExits el = false := by
      cases h1 : blockExits th <;> cases h2 : blockExits el <;> simp_all
    have hlow : lowerBlock (.ifDyn c th el :: rest) =
        (c + Nat.min (lowerBlock th) (lowerBlock el)) + lowerBlock rest := by
      simp [lowerBlock, lowerStmt, stmtExits, hx]
    have happ := lowerBlock_append_eq_of_blockExits_false el rest hbe
    rw [hlow, happ]
    have hmin : Nat.min (lowerBlock th) (lowerBlock el) ≤ lowerBlock el :=
      Nat.min_le_right _ _
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left
      (Nat.add_le_add_right hmin (lowerBlock rest)) c
  | true =>
    have hlow : lowerBlock (.ifDyn c th el :: rest) =
        c + Nat.min (lowerBlock th) (lowerBlock el) := by
      simp [lowerBlock, lowerStmt, stmtExits, hx]
    rw [hlow]
    exact Nat.le_trans
      (Nat.add_le_add_left (Nat.min_le_right _ _) c)
      (Nat.add_le_add_left (lowerBlock_append_ge el rest) c)

theorem blockExits_append (xs ys : List AStmt) :
    blockExits (xs ++ ys) = (blockExits xs || blockExits ys) := by
  induction xs with
  | nil => simp [blockExits]
  | cons s rest ih =>
    simp [blockExits, ih, Bool.or_assoc]

theorem execBlock_exited_implies_blockExits :
    ∀ (ss : List AStmt) (bytes : Nat) (exited : Bool),
      ExecBlock ss bytes exited → exited = true → blockExits ss = true := by
  intro ss bytes exited h hex
  induction h with
  | nil => cases hex
  | alloc _ _ _ _ _ _ ih =>
    simp [blockExits, stmtExits, ih hex]
  | exit _ _ _ =>
    simp [blockExits, stmtExits]
  | ifKnownTrue _ th el rest _ _ _ ih =>
    have h1 := ih hex
    rw [blockExits_append] at h1
    cases ht : blockExits th <;> cases hr : blockExits rest <;>
      simp_all [blockExits, stmtExits]
  | ifKnownFalse _ th el rest _ _ _ ih =>
    have h1 := ih hex
    rw [blockExits_append] at h1
    cases he : blockExits el <;> cases hr : blockExits rest <;>
      simp_all [blockExits, stmtExits]
  | ifDynLeft _ th el rest _ _ _ ih =>
    have h1 := ih hex
    rw [blockExits_append] at h1
    cases ht : blockExits th <;> cases hr : blockExits rest <;>
      simp_all [blockExits, stmtExits]
  | ifDynRight _ th el rest _ _ _ ih =>
    have h1 := ih hex
    rw [blockExits_append] at h1
    cases he : blockExits el <;> cases hr : blockExits rest <;>
      simp_all [blockExits, stmtExits]
  | whileStop _ _ _ _ _ _ ih =>
    simp [blockExits, ih hex]
  | whileStep _ _ _ _ _ _ _ _ _ ihloop =>
    exact ihloop hex
  | whileExit _ _ _ _ _ ihbody =>
    simp [blockExits, stmtExits, ihbody rfl]
  | undo _ _ _ _ _ _ ih =>
    simp [blockExits, stmtExits, ih hex]

theorem lowerBlock_le_exec :
    ∀ (ss : List AStmt) (bytes : Nat) (exited : Bool),
      ExecBlock ss bytes exited → lowerBlock ss ≤ bytes := by
  intro ss bytes exited h
  induction h with
  | nil =>
    have h : lowerBlock [] = 0 := by simp [lowerBlock]
    rw [h]
    exact Nat.le_refl 0
  | alloc n extra rest bytes exited hrest ih =>
    have hlow : lowerBlock (.alloc n :: rest) = n + lowerBlock rest := by
      simp [lowerBlock, lowerStmt, stmtExits]
    rw [hlow]
    have h1 : n + lowerBlock rest ≤ n + bytes := Nat.add_le_add_left ih n
    have h2 : n + bytes ≤ n + extra + bytes := by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.le_add_left bytes extra) n
    exact Nat.le_trans h1 h2
  | exit n extra rest =>
    have hlow : lowerBlock (.exit n :: rest) = n := by
      simp [lowerBlock, lowerStmt, stmtExits]
    rw [hlow]
    exact Nat.le_add_right n extra
  | ifKnownTrue c th el rest bytes exited h ih =>
    exact Nat.le_trans (lowerBlock_ifKnown_true_le_append c th el rest)
      (Nat.add_le_add_left ih c)
  | ifKnownFalse c th el rest bytes exited h ih =>
    exact Nat.le_trans (lowerBlock_ifKnown_false_le_append c th el rest)
      (Nat.add_le_add_left ih c)
  | ifDynLeft c th el rest bytes exited h ih =>
    exact Nat.le_trans (lowerBlock_ifDyn_le_append_left c th el rest)
      (Nat.add_le_add_left ih c)
  | ifDynRight c th el rest bytes exited h ih =>
    exact Nat.le_trans (lowerBlock_ifDyn_le_append_right c th el rest)
      (Nat.add_le_add_left ih c)
  | whileStop c body rest bytes exited h ih =>
    cases hb : blockExits body with
    | true =>
      have hlow : lowerBlock (.whileStmt c body :: rest) = c := by
        simp [lowerBlock, lowerStmt, stmtExits, hb]
      rw [hlow]
      exact Nat.le_add_right c bytes
    | false =>
      have hlow : lowerBlock (.whileStmt c body :: rest) =
          c + lowerBlock rest := by
        simp [lowerBlock, lowerStmt, stmtExits, hb]
      rw [hlow]
      exact Nat.add_le_add_left ih c
  | whileStep c body rest b b2 exited hbody hloop ihbody ihloop =>
    exact Nat.le_trans ihloop (Nat.le_add_left b2 (c + b))
  | whileExit c body rest b hbody ihbody =>
    have hb : blockExits body = true :=
      execBlock_exited_implies_blockExits body b true hbody rfl
    have hlow : lowerBlock (.whileStmt c body :: rest) = c := by
      simp [lowerBlock, lowerStmt, stmtExits, hb]
    rw [hlow]
    exact Nat.le_add_right c b
  | undo body extra rest bytes exited h ih =>
    have hlow : lowerBlock (.undoStmt body :: rest) = lowerBlock rest := by
      simp [lowerBlock, lowerStmt, stmtExits]
    rw [hlow]
    exact Nat.le_trans ih (Nat.le_add_left bytes extra)

theorem e5009_sound (ss : List AStmt) (cap bytes : Nat) (exited : Bool)
    (hcheck : lowerBlock ss > cap) (hpath : ExecBlock ss bytes exited) :
    bytes > cap :=
  Nat.lt_of_lt_of_le hcheck (lowerBlock_le_exec ss bytes exited hpath)

theorem lowerBlock_stops_at_exit (n : Nat) (rest : List AStmt) :
    lowerBlock (.exit n :: rest) = n := by
  simp [lowerBlock, lowerStmt, stmtExits]

theorem lowerStmt_ifDyn_le_left (c : Nat) (th el : List AStmt) :
    lowerStmt (.ifDyn c th el) ≤ c + lowerBlock th := by
  simp only [lowerStmt]
  exact Nat.add_le_add_left (Nat.min_le_left _ _) c

theorem lowerStmt_ifDyn_le_right (c : Nat) (th el : List AStmt) :
    lowerStmt (.ifDyn c th el) ≤ c + lowerBlock el := by
  simp only [lowerStmt]
  exact Nat.add_le_add_left (Nat.min_le_right _ _) c

theorem lowerStmt_ifKnown_true (c : Nat) (th el : List AStmt) :
    lowerStmt (.ifKnown true c th el) = c + lowerBlock th := by
  simp [lowerStmt]

theorem lowerStmt_ifKnown_false (c : Nat) (th el : List AStmt) :
    lowerStmt (.ifKnown false c th el) = c + lowerBlock el := by
  simp [lowerStmt]

theorem lowerStmt_while_ignores_body (c : Nat) (body : List AStmt) :
    lowerStmt (.whileStmt c body) = c := by
  simp [lowerStmt]

theorem lowerStmt_undo_zero (body : List AStmt) :
    lowerStmt (.undoStmt body) = 0 := by
  simp [lowerStmt]

theorem if_or_exit_still_sound :
    lowerBlock [.ifDyn 0 [.exit 8] [.alloc 16], .alloc 100] = 8 ∧
    ExecBlock [.ifDyn 0 [.exit 8] [.alloc 16], .alloc 100] 8 true ∧
    ExecBlock [.ifDyn 0 [.exit 8] [.alloc 16], .alloc 100] 116 false ∧
    8 ≤ 8 ∧ 8 ≤ 116 := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · simp [lowerBlock, lowerStmt, stmtExits, blockExits]
  · exact ExecBlock.ifDynLeft 0 [.exit 8] [.alloc 16] [.alloc 100] 8 true
      (ExecBlock.exit 8 0 [.alloc 100])
  · exact ExecBlock.ifDynRight 0 [.exit 8] [.alloc 16] [.alloc 100] 116 false
      (ExecBlock.alloc 16 0 [.alloc 100] 100 false
        (ExecBlock.alloc 100 0 [] 0 false ExecBlock.nil))

theorem e5009_rejects_witness :
    lowerBlock [.alloc 8, .exit 16] = 24 ∧
    lowerBlock [.alloc 8, .exit 16] > 16 ∧
    ExecBlock [.alloc 8, .exit 16] 24 true := by
  refine ⟨?_, ?_, ?_⟩
  · simp [lowerBlock, lowerStmt, stmtExits]
  · simp [lowerBlock, lowerStmt, stmtExits]
  · exact ExecBlock.alloc 8 0 [.exit 16] 16 true
      (ExecBlock.exit 16 0 [])

theorem e5009_accepts_under_cap_witness :
    lowerBlock [.alloc 8, .exit 16] = 24 ∧
    lowerBlock [.alloc 8, .exit 16] ≤ 32 ∧
    ¬ (32 < lowerBlock [.alloc 8, .exit 16]) ∧
    ExecBlock [.alloc 8, .exit 16] 24 true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lowerBlock, lowerStmt, stmtExits]
  · simp [lowerBlock, lowerStmt, stmtExits]
  · simp [lowerBlock, lowerStmt, stmtExits]
  · exact ExecBlock.alloc 8 0 [.exit 16] 16 true
      (ExecBlock.exit 16 0 [])

theorem while_exit_sound_witness :
    lowerBlock [.whileStmt 0 [.exit 0], .alloc 5000] = 0 ∧
    ExecBlock [.whileStmt 0 [.exit 0], .alloc 5000] 0 true := by
  constructor
  · simp [lowerBlock, lowerStmt, stmtExits, blockExits]
  · exact ExecBlock.whileExit 0 [.exit 0] [.alloc 5000] 0
      (ExecBlock.exit 0 0 [])

end Formal.Proofs.Arena
