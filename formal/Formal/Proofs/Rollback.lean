import Formal.Spec.Rollback

/-!
Constructive proofs for `Formal.Rollback`.

Verified compiler semantics (see `crates/fortis-interp/src/lib.rs`):
- One undo frame is owned by each function call (`call_body` pushes a fresh
  `Vec<Armed>` onto `ARMED`);
- `push~`/`put~` prepend inverses to the current frame (`remember_undo`);
- absence exit runs the frame head-first (`roll_back`);
- value return drops the frame without splicing it into the caller;
- `~{ ... }` arms a handler in the same frame and runs it on absence in the
  same reverse arming order.
-/

namespace Formal.Proofs.Rollback

open Formal.Rollback

/-! ## Algebraic inverses for one reversible mutation -/

theorem dropLast_append_one {α : Type} : ∀ (xs : List α) (v : α),
    dropLast (xs ++ [v]) = xs
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: ys, v => by
      have h : dropLast ((x :: y :: ys) ++ [v]) =
          x :: dropLast ((y :: ys) ++ [v]) := rfl
      rw [h, dropLast_append_one (y :: ys) v]

theorem applyUndoEntry_push_inverse (s : Store) (id : ObjId) (v : Val) :
    applyUndoEntry (pushList s id v) (.popList id) = s := by
  cases s with
  | mk lists maps =>
    simp only [applyUndoEntry, popList, pushList, listSet, listGet]
    congr 1
    funext j
    by_cases h : j = id
    · subst h
      simp [dropLast_append_one]
    · simp [h]

theorem applyUndoEntry_put_inverse (s : Store) (id : ObjId) (k : Key) (v : Val) :
    applyUndoEntry (putMap s id k v) (.restoreMap id k (mapGet s id k)) = s := by
  cases s with
  | mk lists maps =>
    simp only [applyUndoEntry, putMap, mapSet, mapRemove, mapGet, mapLookup]
    cases h : maps id k with
    | some w =>
      dsimp only
      congr 1
      funext j k'
      by_cases hid : j = id
      · rw [hid]
        by_cases hk : k' = k
        · rw [hk]; simp [h]
        · simp [hk]
      · simp [hid]
    | none =>
      dsimp only
      congr 1
      funext j k'
      by_cases hid : j = id
      · rw [hid]
        by_cases hk : k' = k
        · rw [hk]; simp [h]
        · simp [hk]
      · simp [hid]

theorem applyUndoLog_append (s : Store) (l1 l2 : UndoFrame) :
    applyUndoLog s (l1 ++ l2) = applyUndoLog (applyUndoLog s l1) l2 := by
  induction l1 generalizing s with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.cons_append, applyUndoLog]
    exact ih (applyUndoEntry s e)

/-! ## Frame decomposition of `execOps` -/

mutual
  theorem execOp_decompose :
      ∀ (op : RbOp) (s : Store) (top : UndoFrame) (rest : UndoStack),
        execOp s (top :: rest) op =
          ((localStep s op).1, ((localStep s op).2 ++ top) :: rest)
    | .push id v, s, top, rest => by simp [execOp, localStep, recordEntry]
    | .put id k v, s, top, rest => by simp [execOp, localStep, recordEntry]
    | .scope body aborted, s, top, rest => by
        simp [execOp, localStep]
        rw [execOps_cons_stack body s [] (top :: rest)]
        rcases h : execLocal s body with ⟨sBody, frameBody⟩
        cases aborted <;> simp

  theorem execOps_cons_stack :
      ∀ (ops : List RbOp) (s : Store) (top : UndoFrame) (rest : UndoStack),
        execOps s (top :: rest) ops =
          ((execLocal s ops).1, ((execLocal s ops).2 ++ top) :: rest)
    | [], s, top, rest => by simp [execOps, execLocal]
    | op :: ops, s, top, rest => by
        simp [execOps]
        rw [execOp_decompose op s top rest]
        rcases h : localStep s op with ⟨s1, d1⟩
        rw [execOps_cons_stack ops s1 (d1 ++ top) rest]
        simp [execLocal, h]

  theorem execOp_nil_stack :
      ∀ (op : RbOp) (s : Store),
        execOp s [] op = ((localStep s op).1, [])
    | .push id v, s => by simp [execOp, localStep, recordEntry]
    | .put id k v, s => by simp [execOp, localStep, recordEntry]
    | .scope body aborted, s => by
        simp [execOp, localStep]
        rw [execOps_cons_stack body s [] []]
        rcases h : execLocal s body with ⟨sBody, frameBody⟩
        cases aborted <;> simp

  theorem execOps_nil_stack :
      ∀ (ops : List RbOp) (s : Store),
        execOps s [] ops = ((execLocal s ops).1, [])
    | [], s => by simp [execOps, execLocal]
    | op :: ops, s => by
        simp [execOps]
        rw [execOp_nil_stack op s]
        rcases h : localStep s op with ⟨s1, d1⟩
        rw [execOps_nil_stack ops s1]
        simp [execLocal, h]
end

/-! ## Frame-level semantics of `runRollback` -/

theorem runRollback_commit (s : Store) (body : List RbOp) :
    runRollback s body false = (execLocal s body).1 := by
  unfold runRollback
  simp only [execOps, execOp]
  rw [execOps_cons_stack body s [] []]
  simp

theorem runRollback_abort (s : Store) (body : List RbOp) :
    runRollback s body true =
      applyUndoLog (execLocal s body).1 (execLocal s body).2 := by
  unfold runRollback
  simp only [execOps, execOp]
  rw [execOps_cons_stack body s [] []]
  simp

theorem scope_commit_outer (s : Store) (top : UndoFrame) (rest : UndoStack)
    (body : List RbOp) :
    execOps s (top :: rest) [RbOp.scope body false] =
      ((execLocal s body).1, top :: rest) := by
  simp only [execOps, execOp]
  rw [execOps_cons_stack body s [] (top :: rest)]
  rcases h : execLocal s body with ⟨sBody, frameBody⟩
  simp

theorem scope_abort_outer (s : Store) (top : UndoFrame) (rest : UndoStack)
    (body : List RbOp) :
    execOps s (top :: rest) [RbOp.scope body true] =
      (applyUndoLog (execLocal s body).1 (execLocal s body).2, top :: rest) := by
  simp only [execOps, execOp]
  rw [execOps_cons_stack body s [] (top :: rest)]
  rcases h : execLocal s body with ⟨sBody, frameBody⟩
  simp

theorem stack_depth_balanced (s : Store) (stack : UndoStack) (ops : List RbOp) :
    (execOps s stack ops).2.length = stack.length := by
  cases stack with
  | nil =>
      rw [execOps_nil_stack]
  | cons top rest =>
      rw [execOps_cons_stack]
      simp

theorem runRollback_stack_balanced (s : Store) (body : List RbOp) (aborted : Bool) :
    (execOps s [] [RbOp.scope body aborted]).2 = [] := by
  rw [execOps_nil_stack]

theorem commit_preserves_mutations (s : Store) (body : List RbOp) :
    runRollback s body false = (execLocal s body).1 :=
  runRollback_commit s body

/-! ## Aborting a frame with direct reversible operations -/

theorem execLocal_undo_direct (s : Store) (ops : List RbOp)
    (h : direct ops = true) :
    applyUndoLog (execLocal s ops).1 (execLocal s ops).2 = s := by
  induction ops generalizing s with
  | nil => simp [execLocal, applyUndoLog]
  | cons op ops ih =>
    cases op with
    | push id v =>
        simp only [direct] at h
        simp only [execLocal, localStep, applyUndoLog_append]
        rw [show applyUndoLog (execLocal (pushList s id v) ops).1
              (execLocal (pushList s id v) ops).2 = pushList s id v from ih _ h]
        exact applyUndoEntry_push_inverse s id v
    | put id k v =>
        simp only [direct] at h
        simp only [execLocal, localStep, applyUndoLog_append]
        rw [show applyUndoLog (execLocal (putMap s id k v) ops).1
              (execLocal (putMap s id k v) ops).2 = putMap s id k v from ih _ h]
        exact applyUndoEntry_put_inverse s id k v
    | scope body aborted =>
        simp [direct] at h

theorem abort_restores_store (s : Store) (body : List RbOp)
    (h : direct body = true) :
    runRollback s body true = s := by
  rw [runRollback_abort]
  exact execLocal_undo_direct s body h

theorem direct_append (a b : List RbOp) :
    direct (a ++ b) = (direct a && direct b) := by
  induction a with
  | nil => simp [direct]
  | cons op a ih =>
    cases op with
    | push id v => simp [direct, ih]
    | put id k v => simp [direct, ih]
    | scope body aborted => simp [direct]

/-! ## Nested scopes -/

theorem localStep_scope_abort_direct (s : Store) (inner : List RbOp)
    (h : direct inner = true) :
    localStep s (.scope inner true) = (s, []) := by
  simp only [localStep]
  rcases hInner : execLocal s inner with ⟨sBody, frameBody⟩
  have hu : applyUndoLog sBody frameBody = s := by
    have h' := execLocal_undo_direct s inner h
    simpa [hInner] using h'
  simp [hu]

theorem execLocal_scope_abort_direct (s : Store) (inner rest : List RbOp)
    (h : direct inner = true) :
    execLocal s (.scope inner true :: rest) = execLocal s rest := by
  simp [execLocal, localStep_scope_abort_direct s inner h]

theorem execLocal_append (s : Store) (ops1 ops2 : List RbOp) :
    execLocal s (ops1 ++ ops2) =
      ((execLocal (execLocal s ops1).1 ops2).1,
       (execLocal (execLocal s ops1).1 ops2).2 ++ (execLocal s ops1).2) := by
  induction ops1 generalizing s with
  | nil => simp [execLocal]
  | cons op ops ih =>
    simp only [List.cons_append, execLocal]
    rcases h : localStep s op with ⟨s1, d1⟩
    rw [ih s1]
    rw [List.append_assoc]

theorem abort_restores_with_aborted_nested
    (s : Store) (before after inner : List RbOp)
    (hBefore : direct before = true) (hAfter : direct after = true)
    (hInner : direct inner = true) :
    runRollback s (before ++ [RbOp.scope inner true] ++ after) true = s := by
  rw [runRollback_abort]
  have hDirect : direct (before ++ after) = true := by
    rw [direct_append]
    simp [hBefore, hAfter]
  have hSame : execLocal s (before ++ [RbOp.scope inner true] ++ after) =
      execLocal s (before ++ after) := by
    rw [List.append_assoc, execLocal_append s before ([RbOp.scope inner true] ++ after)]
    rw [execLocal_append s before after]
    simp only [List.cons_append, List.nil_append]
    rw [execLocal_scope_abort_direct _ inner after hInner]
  rw [hSame]
  exact execLocal_undo_direct s (before ++ after) hDirect

theorem nested_abort_preserves_outer
    (s : Store) (before after inner : List RbOp)
    (hInner : direct inner = true) :
    runRollback s (before ++ [RbOp.scope inner true] ++ after) false =
      (execLocal (execLocal s before).1 after).1 := by
  rw [runRollback_commit]
  rw [List.append_assoc]
  rw [execLocal_append s before ([RbOp.scope inner true] ++ after)]
  simp only [List.cons_append, List.nil_append]
  rw [execLocal_scope_abort_direct _ inner after hInner]

theorem localStep_scope_commit (s : Store) (inner : List RbOp) :
    localStep s (.scope inner false) = ((execLocal s inner).1, []) := by
  simp [localStep]

theorem nested_commit_not_spliced (s : Store) (inner : List RbOp) :
    runRollback s [RbOp.scope inner false] true = (execLocal s inner).1 := by
  rw [runRollback_abort]
  simp [execLocal, localStep, applyUndoLog]

theorem putMap_putMap (s : Store) (id : ObjId) (k : Key) (v1 v2 : Val) :
    putMap (putMap s id k v1) id k v2 = putMap s id k v2 := by
  cases s with
  | mk lists maps =>
    simp only [putMap, mapSet]
    congr 1
    funext j k'
    by_cases hid : j = id
    · rw [hid]
      by_cases hk : k' = k <;> simp [hk]
    · simp [hid]

/-- An inner committed overwrite of the same map key is rolled back when
the outer scope recorded that key before the inner call; the inner frame is
not spliced, its mutation is simply covered by the outer inverse. -/
theorem nested_commit_then_outer_abort_restores
    (s : Store) (id : ObjId) (k : Key) (v1 v2 : Val) :
    runRollback s
      [RbOp.put id k v1, RbOp.scope [RbOp.put id k v2] false] true = s := by
  rw [runRollback_abort]
  simp only [execLocal, localStep, List.append_nil]
  rw [putMap_putMap]
  exact applyUndoEntry_put_inverse s id k v2

/-! ## Concrete witnesses -/

def witnessStore : Store :=
  listSet (putMap emptyStore 0 1 100) 0 [10]

theorem witness_push_put_abort :
    runRollback witnessStore
      [RbOp.push 0 20, RbOp.put 0 1 200, RbOp.put 0 2 300] true =
        witnessStore :=
  abort_restores_store witnessStore _ rfl

theorem witness_push_put_commit :
    listGet (runRollback witnessStore
      [RbOp.push 0 20, RbOp.put 0 1 200, RbOp.put 0 2 300] false) 0 =
        [10, 20] ∧
    mapLookup (runRollback witnessStore
      [RbOp.push 0 20, RbOp.put 0 1 200, RbOp.put 0 2 300] false) 0 1 =
        some 200 ∧
    mapLookup (runRollback witnessStore
      [RbOp.push 0 20, RbOp.put 0 1 200, RbOp.put 0 2 300] false) 0 2 =
        some 300 := by
  simp [runRollback, execOps, execOp, recordEntry, pushList, putMap,
    listSet, listGet, mapSet, mapLookup, witnessStore, emptyStore]

theorem witness_nested_abort_preserves_outer :
    listGet (runRollback emptyStore
      [RbOp.push 0 1, RbOp.scope [RbOp.push 1 2, RbOp.put 0 9 9] true,
       RbOp.put 0 5 55] false) 0 = [1] ∧
    listGet (runRollback emptyStore
      [RbOp.push 0 1, RbOp.scope [RbOp.push 1 2, RbOp.put 0 9 9] true,
       RbOp.put 0 5 55] false) 1 = [] ∧
    mapLookup (runRollback emptyStore
      [RbOp.push 0 1, RbOp.scope [RbOp.push 1 2, RbOp.put 0 9 9] true,
       RbOp.put 0 5 55] false) 0 5 = some 55 ∧
    mapLookup (runRollback emptyStore
      [RbOp.push 0 1, RbOp.scope [RbOp.push 1 2, RbOp.put 0 9 9] true,
       RbOp.put 0 5 55] false) 0 9 = none := by
  simp [runRollback, execOps, execOp, recordEntry, pushList, popList, dropLast,
    putMap, listSet, listGet, mapSet, mapRemove, mapLookup, applyUndoLog,
    applyUndoEntry, emptyStore]

/-- Inner commit does not splice into the parent frame: the outer push rolls
back while the inner committed push survives. Matches `fortis-interp`. -/
theorem witness_nested_commit_outer_abort :
    listGet (runRollback emptyStore
      [RbOp.scope [RbOp.push 1 7] false, RbOp.push 0 3] true) 0 = [] ∧
    listGet (runRollback emptyStore
      [RbOp.scope [RbOp.push 1 7] false, RbOp.push 0 3] true) 1 = [7] := by
  simp [runRollback, execOps, execOp, recordEntry, pushList, popList, dropLast,
    listSet, listGet, applyUndoLog, applyUndoEntry, emptyStore]

/-! ## Epoch rollback around `~{ ... }` blocks -/

theorem rollbackEpochs_restores (s : Store) (epochs : Epochs)
    (h : ∀ e ∈ epochs, direct e = true) :
    (rollbackEpochs s epochs).1 = s := by
  induction epochs generalizing s with
  | nil => rfl
  | cons e rest ih =>
    have he : direct e = true := h e (by simp)
    have hr : ∀ x ∈ rest, direct x = true := by
      intro x hx
      exact h x (by simp [hx])
    rcases hstep : execLocal s e with ⟨s1, frame⟩
    have hun : applyUndoLog s1 frame = s := by
      have h := execLocal_undo_direct s e he
      simpa only [hstep] using h
    cases rest with
    | nil =>
      rw [show rollbackEpochs s [e] =
          (applyUndoLog (execLocal s e).1 (execLocal s e).2, []) from rfl,
        hstep]
      simp [hun]
    | cons e2 rest2 =>
      have hrest : (rollbackEpochs s1 (e2 :: rest2)).1 = s1 :=
        ih s1 hr
      rw [show rollbackEpochs s (e :: e2 :: rest2) =
          let (s1, frame) := execLocal s e
          let (sBack, seen) := rollbackEpochs s1 (e2 :: rest2)
          (applyUndoLog sBack frame, seen ++ [sBack]) from rfl, hstep]
      simp only [hrest, hun]

/-- With two epochs separated by one `~{ ... }` block, aborting restores the
store before epoch 0 and the handler observes the store after epoch 0. -/
theorem rollbackEpochs_pair (s : Store) (e0 e1 : List RbOp)
    (h0 : direct e0 = true) (h1 : direct e1 = true) :
    rollbackEpochs s [e0, e1] = (s, [(execLocal s e0).1]) := by
  rcases hstep0 : execLocal s e0 with ⟨s1, frame0⟩
  rcases hstep1 : execLocal s1 e1 with ⟨s2, frame1⟩
  have hun0 : applyUndoLog s1 frame0 = s := by
    have h := execLocal_undo_direct s e0 h0
    simpa only [hstep0] using h
  have hun1 : applyUndoLog s2 frame1 = s1 := by
    have h := execLocal_undo_direct s1 e1 h1
    simpa only [hstep1] using h
  have hsingle : rollbackEpochs s1 [e1] = (s1, []) := by
    rw [show rollbackEpochs s1 [e1] =
        (applyUndoLog (execLocal s1 e1).1 (execLocal s1 e1).2, []) from rfl,
      hstep1]
    simp [hun1]
  rw [show rollbackEpochs s [e0, e1] =
      let (s1, frame0) := execLocal s e0
      let (sBack, seen) := rollbackEpochs s1 [e1]
      (applyUndoLog sBack frame0, seen ++ [sBack]) from rfl,
    hstep0]
  simp only [hsingle, hun0]
  simp

/-- For any number of epochs with reversible operations at the frame level,
aborting restores the store before epoch 0. Each handler observes the store
after the epoch that follows it, in strict LIFO order: the observed sequence is
`epochStates` without the initial and final boundaries, reversed. -/
theorem rollbackEpochs_observes (s : Store) (epochs : Epochs)
    (h : ∀ e ∈ epochs, direct e = true) :
    (rollbackEpochs s epochs).1 = s ∧
    (rollbackEpochs s epochs).2 =
      (((epochStates s epochs).drop 1).dropLast).reverse := by
  induction epochs generalizing s with
  | nil =>
      simp [rollbackEpochs, epochStates]
  | cons e rest ih =>
    have he : direct e = true := h e (by simp)
    have hr : ∀ x ∈ rest, direct x = true := by
      intro x hx
      exact h x (by simp [hx])
    rcases hstep : execLocal s e with ⟨s1, frame⟩
    have hun : applyUndoLog s1 frame = s := by
      have h := execLocal_undo_direct s e he
      simpa only [hstep] using h
    have hrec := ih s1 hr
    cases rest with
    | nil =>
        have hout : rollbackEpochs s [e] = (s, []) := by
          rw [show rollbackEpochs s [e] =
              (applyUndoLog (execLocal s e).1 (execLocal s e).2, []) from rfl,
            hstep]
          simp only [hun]
        constructor
        · rw [hout]
        · rw [hout]
          simp [epochStates, hstep]
    | cons e2 rest2 =>
        have hout : rollbackEpochs s (e :: e2 :: rest2) =
            (applyUndoLog s1 frame, (rollbackEpochs s1 (e2 :: rest2)).2 ++ [s1]) := by
          rw [show rollbackEpochs s (e :: e2 :: rest2) =
              let (sBack, seen) := rollbackEpochs s1 (e2 :: rest2)
              (applyUndoLog sBack frame, seen ++ [sBack]) from by
                rw [show rollbackEpochs s (e :: e2 :: rest2) =
                    let (s0, frame0) := execLocal s e
                    let (sBack, seen) := rollbackEpochs s0 (e2 :: rest2)
                    (applyUndoLog sBack frame0, seen ++ [sBack]) from rfl,
                  hstep]]
          simp only [hrec.1]
        constructor
        · rw [hout]
          exact hun
        · rw [hout, hrec.2]
          simp only [epochStates, hstep, List.drop_succ_cons, List.drop_zero]
          have hX : epochStates (execLocal s1 e2).fst rest2 ≠ [] := by
            cases rest2 <;> simp [epochStates]
          rw [List.dropLast_cons_of_ne_nil hX, List.reverse_cons]

/-- Concrete witness: a push before the block, a push after it; the handler
sees length 1 and the final list is empty. -/
def epochDemo : Epochs :=
  [[RbOp.push 0 1], [RbOp.push 0 2]]

theorem epoch_lifo_witness :
    let out := rollbackEpochs emptyStore epochDemo
    listGet out.1 0 = [] ∧
    out.2.map (fun s => (listGet s 0).length) = [1] := by
  simp [epochDemo, rollbackEpochs, emptyStore, execLocal, localStep,
    applyUndoLog, applyUndoEntry, pushList, popList, dropLast, listSet,
    listGet, List.map]

/-- Concrete witness for `put~` epochs: the old value returns and the handler
sees the value written before the block. -/
def epochPutDemo : Epochs :=
  [[RbOp.put 0 1 10], [RbOp.put 0 1 20]]

theorem epoch_put_lifo_witness :
    let out := rollbackEpochs (mapSet emptyStore 0 1 5) epochPutDemo
    mapLookup out.1 0 1 = some 5 ∧
    out.2.map (fun s => mapLookup s 0 1) = [some 10] := by
  simp [epochPutDemo, rollbackEpochs, emptyStore, execLocal, localStep,
    applyUndoLog, applyUndoEntry, putMap, mapSet, mapLookup, List.map]

end Formal.Proofs.Rollback
