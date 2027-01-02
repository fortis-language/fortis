import Formal.Spec.Rollback

/-!
Constructive proofs for `Formal.Rollback`.

The model follows graph lowering in `crates/fortis-graph/src/lower/undo.rs`:
- Each function call owns an undo frame;
- `push~`/`put~` record inverses in the frame;
- a failure exit runs the frame newest-first;
- value return drops the frame without splicing it into the caller;
- `~{ ... }` arms a handler in the same frame and runs it on absence in the
  same reverse arming order.
-/

namespace Formal.Proofs.Rollback

open Formal.Rollback

set_option backward.match.sparseCases false

/-! ## Algebraic inverses for one reversible mutation -/

/-- A write has no result only when it may not insert and the key is absent. -/
theorem mapWrite_none_iff (s : Store) (id : ObjId) (k : Key) (v : Val) (inserts : Bool) :
    mapWrite s id k v inserts = none ↔ inserts = false ∧ mapLookup s id k = none := by
  unfold mapWrite
  cases inserts with
  | true => simp
  | false => cases mapLookup s id k <;> simp

theorem mapWrite_insert (s : Store) (id : ObjId) (k : Key) (v : Val) :
    mapWrite s id k v true = some (mapSet s id k v) := rfl

/-- If the right side removed the key, the write does not bring it back. -/
theorem mapWrite_after_remove (s : Store) (id : ObjId) (k : Key) (v : Val) :
    mapWrite (mapRemove s id k) id k v false = none := by
  simp [mapWrite, mapLookup, mapRemove]

/-- A write that may not insert leaves the set of keys as it was. -/
theorem mapWrite_keeps_keys (s out : Store) (id : ObjId) (k : Key) (v : Val)
    (h : mapWrite s id k v false = some out) (j : ObjId) (key : Key) :
    (mapLookup out j key).isSome = (mapLookup s j key).isSome := by
  cases hk : mapLookup s id k with
  | none => simp [mapWrite, hk] at h
  | some old =>
    simp only [mapWrite, hk, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    unfold mapLookup mapSet at *
    by_cases hj : j = id ∧ key = k
    · rw [hj.1, hj.2, hk]
      simp
    · simp [hj]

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

/-! ## Local frames with shared slots -/

theorem take_take_min {α : Type} (a b : Nat) (xs : List α) :
    (xs.take b).take a = xs.take (min a b) := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih =>
      cases a with
      | zero => simp
      | succ a =>
          cases b with
          | zero => simp
          | succ b =>
              simp [List.take, ih, Nat.succ_min_succ]

theorem newFrame_empty (p : ObjId) (e : Nat) (own : List ObjId) :
    (newFrame own).slots = [] ∧
    (frameSlot (newFrame own) p e).armed = false := by
  simp [newFrame, frameSlot, emptySlot]

theorem abort_keeps_outer_frames (s : Store) (f : Frame)
    (outer : List Frame) :
    (frameAbort s (f :: outer)).2.1 = outer := by
  simp [frameAbort]

def trackedFrame (p : ObjId) : Frame := newFrame [p]

theorem take_length_self {α : Type} (xs : List α) :
    xs.take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem peer_beq_self (p : ObjId) : (p == p) = true := by
  induction p with
  | zero => rfl
  | succ n ih => exact ih

theorem take_append_of_length {A : Type} (xs ys : List A) :
    (xs ++ ys).take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.cons_append, List.length_cons,
        List.take_succ_cons]
      rw [ih]

theorem append_take_length {A : Type} (xs : List A) (v : A) :
    (xs ++ [v]).take xs.length = xs :=
  take_append_of_length xs [v]

theorem simple_armed_abort (s : Store) (p : ObjId) (L : Nat) :
    listGet (frameAbort s
      [{ trackedFrame p with
          epoch := 0,
          slots := [(p, 0, { armed := true, len := L })] }]).1 p =
      (listGet s p).take L := by
  have hr : List.range (0 + 1) = [0] := List.range_one
  unfold frameAbort rollbackFrame rollbackStep applyBacksEpoch
    applyCutsEpoch
  simp only [hr, List.reverse_singleton, List.foldl_cons, List.foldl_nil]
  simp only [trackedFrame, newFrame, List.filter_nil, List.filter_cons,
    List.isEmpty_nil, List.foldl_nil, List.foldl_cons, applyCutEntry,
    applyCut, listSet, listGet, peer_beq_self, ite_true, ite_false,
    Bool.false_eq_true, take_append_of_length, List.nil_append]

theorem listGet_set_self (s : Store) (p : ObjId) (xs : List Val) :
    listGet (listSet s p xs) p = xs := by
  unfold listGet listSet
  change (if p = p then xs else s.lists p) = xs
  rw [if_pos rfl]

theorem applyBacksEpoch_empty (s : Store) (f : Frame) (e : Nat)
    (h : f.backs = []) :
    applyBacksEpoch s f e = s := by
  unfold applyBacksEpoch
  rw [h]
  simp only [List.filter_nil, List.foldl_nil]

theorem applyCutsEpoch_empty (s : Store) (f : Frame) (e : Nat)
    (h : f.slots.filter (fun t => t.2.1 == e) = []) :
    applyCutsEpoch s f e = s := by
  unfold applyCutsEpoch
  rw [h]
  rfl

theorem frameObserver_empty (f : Frame) (e : Nat)
    (h : f.observers = []) : frameObserver f e = none := by
  unfold frameObserver
  rw [h]
  rfl

theorem armSlot_unarmed (f : Frame) (p : ObjId) (n : Nat)
    (h : hasArmedSlot f p = false) : armSlot f p n = f := by
  unfold armSlot
  cases (frameSlot f p f.epoch).armed <;> simp_all

theorem rollbackFrame_newFrame (s : Store) (own : List ObjId) :
    rollbackFrame s (newFrame own) = (s, []) := by
  simp [rollbackFrame, rollbackStep, newFrame, applyBacksEpoch,
    applyCutsEpoch, List.isEmpty_nil]

theorem unwindFrames_newFrames (s : Store) (own : List ObjId)
    (depth : Nat) :
    unwindFrames s (List.replicate depth (newFrame own)) = (s, []) := by
  induction depth generalizing s with
  | zero => simp [unwindFrames]
  | succ d ih =>
      rw [List.replicate_succ]
      simp [unwindFrames, rollbackFrame_newFrame, ih]

theorem unwindFrames_tracked (s : Store) (p : ObjId) (depth : Nat) :
    unwindFrames s (List.replicate depth (trackedFrame p)) = (s, []) := by
  have h : List.replicate depth (trackedFrame p) =
      List.replicate depth (newFrame [p]) := rfl
  rw [h]
  exact unwindFrames_newFrames s [p] depth

theorem map_armSlot_of_unarmed (s : Store) (frames : List Frame)
    (p : ObjId) (n : Nat)
    (h : ∀ f ∈ frames, hasArmedSlot f p = false) :
    frames.map (fun g => armSlot g p n) = frames := by
  induction frames with
  | nil => rfl
  | cons f rest ih =>
      have hf : hasArmedSlot f p = false := h f (by simp)
      have hr : ∀ x ∈ rest, hasArmedSlot x p = false := by
        intro x hx
        exact h x (by simp [hx])
      simp only [List.map_cons, armSlot_unarmed f p n hf]
      rw [ih hr]

theorem pushArmed_tail_unarmed (s : Store) (inner : Frame)
    (outer : List Frame) (p : ObjId) (v : Val)
    (h : ∀ f ∈ outer, hasArmedSlot f p = false) :
    (pushArmed s (inner :: outer) p v).2.drop 1 = outer := by
  simp only [pushArmed, armAllFrames, List.drop_succ_cons,
    List.drop_zero]
  exact map_armSlot_of_unarmed s outer p (listGet s p).length h

theorem nested_commit_unarmed_outer_final (s : Store)
    (p : ObjId) (v : Val) (depth : Nat) :
    let (s1, fs1) := pushArmed s
      (trackedFrame p :: List.replicate depth (trackedFrame p)) p v
    let (s2, _) := unwindFrames s1 (frameCommit fs1)
    listGet s2 p = listGet (pushList s p v) p := by
  have hunarmed : ∀ f ∈ List.replicate depth (trackedFrame p),
      hasArmedSlot f p = false := by
    intro f hf
    induction depth with
    | zero => simp at hf
    | succ d ih =>
        rw [List.replicate_succ] at hf
        rcases List.mem_cons.mp hf with rfl | hmem
        · simp [trackedFrame, newFrame, hasArmedSlot]
        · exact ih hmem
  have htail := pushArmed_tail_unarmed s (trackedFrame p)
    (List.replicate depth (trackedFrame p)) p v hunarmed
  have hfirst : (pushArmed s
      (trackedFrame p :: List.replicate depth (trackedFrame p)) p v).1 =
      pushList s p v := by
    simp [pushArmed]
  have hcommit : frameCommit
      (pushArmed s
        (trackedFrame p :: List.replicate depth (trackedFrame p)) p v).2 =
      List.replicate depth (trackedFrame p) := by
    have hfc : ∀ l : List Frame, frameCommit l = l.drop 1 := by
      intro l
      cases l <;> rfl
    rw [hfc, htail]
  dsimp only
  rw [hcommit, unwindFrames_tracked, hfirst]

theorem unwindFrames_append (s : Store) (a b : List Frame) :
    unwindFrames s (a ++ b) =
      let (s1, o1) := unwindFrames s a
      let (s2, o2) := unwindFrames s1 b
      (s2, o1 ++ o2) := by
  induction a generalizing s with
  | nil => simp [unwindFrames]
  | cons f rest ih =>
      simp only [List.cons_append, unwindFrames]
      rcases rollbackFrame s f with ⟨s1, o1⟩
      rw [ih s1]
      rcases unwindFrames s1 rest with ⟨s2, o2⟩
      simp [List.append_assoc]

theorem rollbackFrame_eq_fold (s : Store) (f : Frame) :
    rollbackFrame s f =
      (List.range (f.epoch + 1)).reverse.foldl (rollbackStep f) (s, []) :=
  rfl

theorem rollbackFrame_epoch_succ (s : Store) (f : Frame) (k : Nat)
    (h : f.epoch = k + 1) :
    rollbackFrame s f =
      (List.range (k + 1)).reverse.foldl (rollbackStep f)
        (rollbackStep f (s, []) (k + 1)) := by
  rw [rollbackFrame_eq_fold, h]
  have hr : List.range (k + 1 + 1) =
      List.range (k + 1) ++ [k + 1] :=
    List.range_succ (n := k + 1)
  rw [hr, List.reverse_append, List.reverse_singleton]
  simp only [List.singleton_append, List.foldl_cons]

def sameEpochFrame (p : ObjId) (L : Nat) : Nat → Frame
  | 0 => { (newFrame [p]) with
            epoch := 0,
            slots := [(p, 0, { armed := true, len := L })] }
  | k + 1 =>
      let f := sameEpochFrame p L k
      { f with
        epoch := k + 1,
        slots := (p, k + 1, { armed := true, len := L }) :: f.slots }

theorem sameEpochFrame_epoch (p : ObjId) (L : Nat) (k : Nat) :
    (sameEpochFrame p L k).epoch = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [sameEpochFrame, ih]

theorem sameEpochFrame_observers (p : ObjId) (L : Nat) (k : Nat) :
    (sameEpochFrame p L k).observers = [] := by
  induction k with
  | zero => simp [sameEpochFrame, newFrame]
  | succ k ih => simp [sameEpochFrame, ih]

theorem sameEpochFrame_backs (p : ObjId) (L : Nat) (k : Nat) :
    (sameEpochFrame p L k).backs = [] := by
  induction k with
  | zero => simp [sameEpochFrame, newFrame]
  | succ k ih => simp [sameEpochFrame, ih]

theorem sameEpochFrame_actions (p : ObjId) (L : Nat) (k : Nat) :
    (sameEpochFrame p L k).actions = [] := by
  induction k with
  | zero => simp [sameEpochFrame, newFrame]
  | succ k ih => simp [sameEpochFrame, ih]

theorem sameEpochFrame_slots_le (p : ObjId) (L : Nat) (k : Nat)
    (t : ObjId × Nat × Slot) (ht : t ∈ (sameEpochFrame p L k).slots) :
    t.2.1 ≤ k := by
  induction k with
  | zero =>
      change t ∈ ([(p, 0, { armed := true, len := L })] :
        List (ObjId × Nat × Slot)) at ht
      rcases List.mem_cons.mp ht with rfl | hnil
      · exact Nat.le_refl 0
      · exact absurd hnil (List.not_mem_nil)
  | succ k ih =>
      change t ∈ ((p, k + 1, { armed := true, len := L }) ::
        (sameEpochFrame p L k).slots) at ht
      rcases List.mem_cons.mp ht with rfl | hmem
      · exact Nat.le_refl (k + 1)
      · exact Nat.le_succ_of_le (ih hmem)

theorem sameEpochFrame_no_higher (p : ObjId) (L : Nat) (k : Nat) :
    (sameEpochFrame p L k).slots.filter
      (fun t => t.2.1 == k + 1) = [] := by
  have hfilter : ∀ (l : List (ObjId × Nat × Slot)),
      (∀ t ∈ l, t.2.1 ≤ k) →
      l.filter (fun t => t.2.1 == k + 1) = [] := by
    intro l hl
    induction l with
    | nil => rfl
    | cons t rest ih =>
        have hle := hl t (List.mem_cons.mpr (Or.inl rfl))
        have hne : (t.2.1 == k + 1) = false := by
          have hlt : t.2.1 < k + 1 := Nat.lt_succ_of_le hle
          cases hb : (t.2.1 == k + 1) with
          | false => rfl
          | true =>
              have heq : t.2.1 = k + 1 := Nat.beq_eq.mp hb
              exact absurd heq (Nat.ne_of_lt hlt)
        have hnot : ¬ (t.2.1 == k + 1) = true := by
          rw [hne]
          intro h
          cases h
        rw [List.filter_cons, if_neg hnot]
        exact ih (fun x hx =>
          hl x (List.mem_cons.mpr (Or.inr hx)))
  exact hfilter _ (fun t ht => sameEpochFrame_slots_le p L k t ht)

theorem rollbackStep_obs_empty (f : Frame) (e : Nat) (s : Store)
    (hobs : f.observers = []) :
    (if e < f.epoch then
      match frameObserver f e with
      | some p => [(listGet s p).length]
      | none => []
      else []) = [] := by
  by_cases h : e < f.epoch
  · rw [if_pos h, frameObserver_empty f e hobs]
  · rw [if_neg h]

theorem rollbackStep_sameEpoch_eq (p : ObjId) (L : Nat) (k : Nat)
    (e : Nat) (acc : Store × List Nat) (he : e ≤ k) :
    rollbackStep (sameEpochFrame p L (k + 1)) acc e =
      rollbackStep (sameEpochFrame p L k) acc e := by
  have hne : (k + 1 == e) = false := by
    have hlt : e < k + 1 := Nat.lt_succ_of_le he
    cases hb : (k + 1 == e) with
    | false => rfl
    | true =>
        have heq : k + 1 = e := Nat.beq_eq.mp hb
        exact absurd heq (Nat.ne_of_gt hlt)
  have hobs1 : (sameEpochFrame p L (k + 1)).observers = [] :=
    sameEpochFrame_observers p L (k + 1)
  have hobs2 : (sameEpochFrame p L k).observers = [] :=
    sameEpochFrame_observers p L k
  have hbak1 : (sameEpochFrame p L (k + 1)).backs = [] :=
    sameEpochFrame_backs p L (k + 1)
  have hbak2 : (sameEpochFrame p L k).backs = [] :=
    sameEpochFrame_backs p L k
  have hfilter : (sameEpochFrame p L (k + 1)).slots.filter
      (fun t => t.2.1 == e) =
      (sameEpochFrame p L k).slots.filter
        (fun t => t.2.1 == e) := by
    change List.filter (fun t => t.2.1 == e)
      ((p, k + 1, { armed := true, len := L }) ::
        (sameEpochFrame p L k).slots) =
      List.filter (fun t => t.2.1 == e)
        (sameEpochFrame p L k).slots
    rw [List.filter_cons]
    have hnot : ¬ ((k + 1 == e) = true) := by
      rw [hne]
      intro h
      cases h
    rw [if_neg hnot]
  have hstep1 : rollbackStep (sameEpochFrame p L (k + 1)) acc e =
      (applyCutsEpoch (applyBacksEpoch acc.1
          (sameEpochFrame p L (k + 1)) e)
          (sameEpochFrame p L (k + 1)) e, acc.2) := by
    unfold rollbackStep
    rw [sameEpochFrame_actions p L (k + 1)]
    simp [List.filter_nil, List.isEmpty_nil, hobs1,
      frameObserver_empty]
  have hstep2 : rollbackStep (sameEpochFrame p L k) acc e =
      (applyCutsEpoch (applyBacksEpoch acc.1
          (sameEpochFrame p L k) e)
          (sameEpochFrame p L k) e, acc.2) := by
    unfold rollbackStep
    rw [sameEpochFrame_actions p L k]
    simp [List.filter_nil, List.isEmpty_nil, hobs2,
      frameObserver_empty]
  rw [hstep1, hstep2]
  rw [applyBacksEpoch_empty acc.1 _ e hbak1,
    applyBacksEpoch_empty acc.1 _ e hbak2]
  unfold applyCutsEpoch
  rw [hfilter]

theorem foldl_rollbackStep_same (p : ObjId) (L : Nat) (k : Nat)
    (es : List Nat) (acc : Store × List Nat)
    (h : ∀ e ∈ es, e ≤ k) :
    es.foldl (rollbackStep (sameEpochFrame p L (k + 1))) acc =
      es.foldl (rollbackStep (sameEpochFrame p L k)) acc := by
  induction es generalizing acc with
  | nil => rfl
  | cons e rest ih =>
      have he : e ≤ k := h e (List.mem_cons.mpr (Or.inl rfl))
      simp only [List.foldl_cons]
      rw [rollbackStep_sameEpoch_eq p L k e acc he]
      apply ih
      intro x hx
      exact h x (List.mem_cons.mpr (Or.inr hx))

/-- Aborting a frame with any number of armed epochs restores the list to
the saved boundary length. -/
theorem sameEpochFrame_rollback (s : Store) (p : ObjId) (L : Nat)
    (k : Nat) :
    listGet (rollbackFrame s (sameEpochFrame p L k)).1 p =
      (listGet s p).take L := by
  induction k generalizing s with
  | zero =>
      have hf : (rollbackFrame s (sameEpochFrame p L 0)).1 =
          (frameAbort s
            [{ trackedFrame p with
                epoch := 0,
                slots := [(p, 0, { armed := true, len := L })] }]).1 :=
        rfl
      rw [hf]
      exact simple_armed_abort s p L
  | succ k ih =>
      rw [rollbackFrame_epoch_succ s (sameEpochFrame p L (k + 1)) k
        (sameEpochFrame_epoch p L (k + 1))]
      let fbig := sameEpochFrame p L (k + 1)
      let s1 := (rollbackStep fbig (s, []) (k + 1)).1
      have hobs : fbig.observers = [] :=
        sameEpochFrame_observers p L (k + 1)
      have hfirst : rollbackStep fbig (s, []) (k + 1) = (s1, []) := by
        have hlt : ¬ (k + 1 < fbig.epoch) := by
          rw [show fbig.epoch = k + 1 from
            sameEpochFrame_epoch p L (k + 1)]
          exact Nat.lt_irrefl (k + 1)
        have hobsstep : (if k + 1 < fbig.epoch then
            match frameObserver fbig (k + 1) with
            | some p => [(listGet s p).length]
            | none => []
            else []) = [] := by
          rw [if_neg hlt]
        change rollbackStep fbig (s, []) (k + 1) = (s1, [])
        unfold s1
        unfold rollbackStep
        rw [sameEpochFrame_actions p L (k + 1)]
        simp only [List.filter_nil, List.isEmpty_nil, ↓reduceIte]
        rw [if_neg hlt]
        simp
      have hfilt : fbig.slots.filter (fun t => t.2.1 == k + 1) =
          [(p, k + 1, { armed := true, len := L })] := by
        have hrest := sameEpochFrame_no_higher p L k
        change List.filter (fun t => t.2.1 == k + 1)
          ((p, k + 1, { armed := true, len := L }) ::
            (sameEpochFrame p L k).slots) = _
        rw [List.filter_cons]
        have htrue :
            ((p, k + 1, ({ armed := true, len := L } : Slot)).2.1
                == k + 1) = true := by
          change (k + 1 == k + 1) = true
          exact peer_beq_self (k + 1)
        rw [if_pos htrue, hrest]
      have hs1 : listGet s1 p = (listGet s p).take L := by
        have hbak : fbig.backs = [] :=
          sameEpochFrame_backs p L (k + 1)
        have hacc : s1 = applyCut s p L := by
          change (rollbackStep fbig (s, []) (k + 1)).1 =
            applyCut s p L
          unfold rollbackStep
          rw [sameEpochFrame_actions p L (k + 1)]
          simp only [List.filter_nil, List.isEmpty_nil, ↓reduceIte]
          rw [applyBacksEpoch_empty s fbig (k + 1) hbak]
          unfold applyCutsEpoch
          rw [hfilt]
          simp only [List.foldl_cons, List.foldl_nil]
          simp only [applyCutEntry, applyCut, ite_true]
        rw [hacc]
        exact listGet_set_self s p ((listGet s p).take L)
      rw [show rollbackStep fbig (s, []) (k + 1) = (s1, [])
        from hfirst]
      have hfold := foldl_rollbackStep_same p L k
        (List.range (k + 1)).reverse (s1, []) (by
          intro e he
          rw [List.mem_reverse] at he
          have hlt := List.mem_range.mp he
          exact Nat.le_of_lt_succ hlt)
      rw [hfold]
      have hfold_range : (List.range (k + 1)).reverse =
          (List.range ((sameEpochFrame p L k).epoch + 1)).reverse := by
        rw [sameEpochFrame_epoch]
      rw [hfold_range, ← rollbackFrame_eq_fold]
      rw [ih s1, hs1, take_take_min, Nat.min_self]

def nestedPushStore (p : ObjId) (outer : Frame) : Store → List Val → Store
  | s, [] => s
  | s, v :: rest =>
      let out := pushArmed s [trackedFrame p, outer] p v
      let next := (frameCommit out.2).headD outer
      nestedPushStore p next out.1 rest

theorem armSlot_of_current_armed (f : Frame) (p : ObjId) (n : Nat)
    (h : (frameSlot f p f.epoch).armed = true) : armSlot f p n = f := by
  unfold armSlot
  simp [h]

theorem nestedPushStore_eq (p : ObjId) (outer : Frame) (s : Store)
    (vals : List Val) (h : (frameSlot outer p outer.epoch).armed = true) :
    nestedPushStore p outer s vals =
      vals.foldl (fun st v => pushList st p v) s := by
  induction vals generalizing s outer with
  | nil => rfl
  | cons v rest ih =>
      simp only [nestedPushStore, pushArmed, armAllFrames,
        frameCommit]
      have houter : armSlot outer p (listGet s p).length = outer :=
        armSlot_of_current_armed outer p _ h
      have hhead : (List.map (fun g => armSlot g p (listGet s p).length)
          [outer]).headD outer = outer := by
        simp only [List.map_cons, List.map_nil, houter, List.headD_cons]
      rw [hhead]
      exact ih outer (pushList s p v) h

theorem foldl_pushList_listGet (s : Store) (p : ObjId) (vals : List Val) :
    listGet (vals.foldl (fun st v => pushList st p v) s) p =
      listGet s p ++ vals := by
  induction vals generalizing s with
  | nil => rw [List.foldl_nil, List.append_nil]
  | cons v rest ih =>
      simp only [List.foldl_cons]
      rw [ih (pushList s p v)]
      rw [show pushList s p v = listSet s p ((listGet s p) ++ [v])
        from rfl]
      rw [listGet_set_self, List.append_assoc]
      rfl

/-- Arbitrary-depth nested commits then aborting an armed outer frame
restores the list to its state before the outer push. -/
theorem nested_commits_armed_outer_restores (s : Store) (p : ObjId)
    (v0 : Val) (vals : List Val) :
    let outer : Frame :=
      { trackedFrame p with
          epoch := 0,
          slots := [(p, 0, { armed := true,
                             len := (listGet s p).length })] }
    listGet (frameAbort (nestedPushStore p outer (pushList s p v0) vals)
      [outer]).1 p = listGet s p := by
  intro outer
  have hcur : (frameSlot outer p outer.epoch).armed = true := by
    simp only [outer, frameSlot, trackedFrame, newFrame, emptySlot,
      List.find?_cons, List.find?_nil, peer_beq_self, Bool.true_and,
      ite_true]
  have hstore := nestedPushStore_eq p outer (pushList s p v0) vals hcur
  have hlf : listGet (vals.foldl (fun st v => pushList st p v)
      (pushList s p v0)) p = listGet s p ++ (v0 :: vals) := by
    rw [foldl_pushList_listGet]
    rw [show pushList s p v0 = listSet s p ((listGet s p) ++ [v0])
      from rfl]
    rw [listGet_set_self, List.append_assoc]
    rfl
  rw [hstore]
  have habort : listGet (frameAbort
      (vals.foldl (fun st v => pushList st p v) (pushList s p v0))
      [outer]).1 p =
      (listGet (vals.foldl (fun st v => pushList st p v)
        (pushList s p v0)) p).take (listGet s p).length := by
    rw [show outer = ({ trackedFrame p with
        epoch := 0,
        slots := [(p, 0, { armed := true,
                           len := (listGet s p).length })] } : Frame)
        from rfl]
    exact simple_armed_abort
      (vals.foldl (fun st v => pushList st p v) (pushList s p v0))
      p (listGet s p).length
  rw [habort, hlf]
  exact take_append_of_length (listGet s p) (v0 :: vals)

def witnessCmds : List RbCmd :=
  [.enter [0], .push 0 10, .observe 0,
   .enter [], .push 0 20, .observe 0,
   .enter [], .push 0 30, .observe 0, .fail]

theorem witness_three_frames_observes :
    let out := runRbCmds
      { store := emptyStore, frames := [], seen := [], mark := none }
      witnessCmds
    out.seen = [3, 2, 1] ∧
    (listGet out.store 0).length = 0 := by
  decide

/-! ## Arbitrary nesting depth of committed frames -/

def depthValues : Nat → List Val
  | 0 => []
  | d + 1 => Int.ofNat d :: depthValues d

def nestedDepthRun (p : ObjId) (frames : List Frame) (s : Store) :
    Nat → Store × List Frame
  | 0 => (s, frames)
  | d + 1 =>
      let entered := frameEnter frames [p]
      let (s1, fs1) := pushArmed s entered p (Int.ofNat d)
      let (s2, fs2) := nestedDepthRun p fs1 s1 d
      (s2, frameCommit fs2)

theorem armCurrent_armed (f : Frame) (p : ObjId) (n : Nat)
    (h : (frameSlot f p f.epoch).armed = true) :
    armCurrent f p n = f := by
  unfold armCurrent
  dsimp only
  rw [h]
  simp

theorem armSlot_armed (f : Frame) (p : ObjId) (n : Nat)
    (h : (frameSlot f p f.epoch).armed = true) :
    armSlot f p n = f := by
  unfold armSlot
  simp only [h, ↓reduceIte]

theorem armCurrent_slot_armed (f : Frame) (p : ObjId) (n : Nat) :
    (frameSlot (armCurrent f p n) p (armCurrent f p n).epoch).armed = true := by
  unfold armCurrent
  by_cases h : (frameSlot f p f.epoch).armed = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    unfold setFrameSlot frameSlot
    simp only [List.find?_cons]
    rw [peer_beq_self p, peer_beq_self f.epoch]
    simp

theorem map_armSlot_armed (p : ObjId) (n : Nat) :
    ∀ (frames : List Frame),
      (∀ f ∈ frames, (frameSlot f p f.epoch).armed = true) →
      frames.map (fun g => armSlot g p n) = frames
  | [], _ => rfl
  | f :: rest, h => by
      simp only [List.map_cons]
      have hf : (frameSlot f p f.epoch).armed = true :=
        h f (by simp)
      have hr : ∀ x ∈ rest,
          (frameSlot x p x.epoch).armed = true := by
        intro x hx
        exact h x (by simp [hx])
      rw [armSlot_armed f p n hf, map_armSlot_armed p n rest hr]

theorem armAllFrames_armed (p : ObjId) (n : Nat) (frames : List Frame)
    (h : ∀ f ∈ frames, (frameSlot f p f.epoch).armed = true) :
    armAllFrames p n frames = frames := by
  cases frames with
  | nil => rfl
  | cons f rest =>
      have hf : (frameSlot f p f.epoch).armed = true :=
        h f (by simp)
      have hr : ∀ x ∈ rest,
          (frameSlot x p x.epoch).armed = true := by
        intro x hx
        exact h x (by simp [hx])
      change (if f.tracked.contains p then
          armCurrent f p n else f) ::
          rest.map (fun g => armSlot g p n) = f :: rest
      cases hc : f.tracked.contains p with
      | true =>
          simp only [↓reduceIte, armCurrent_armed f p n hf,
            map_armSlot_armed p n rest hr]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            map_armSlot_armed p n rest hr]

theorem fold_push_contains (acc : List ObjId) (p : ObjId) :
    (([p] : List ObjId).foldl
      (fun acc q => if acc.contains q then acc else acc ++ [q])
      acc).contains p = true := by
  simp only [List.foldl_cons, List.foldl_nil]
  cases h : acc.contains p with
  | true => exact h
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.contains_append, h, List.contains_cons,
        peer_beq_self p]
      rfl

theorem frameEnter_head_contains (frames : List Frame) (p : ObjId) :
    ((frameEnter frames [p]).headD (newFrame [])).tracked.contains p = true := by
  unfold frameEnter
  simp only [List.headD_cons]
  exact fold_push_contains _ p

theorem nestedDepthRun_frames (p : ObjId) (frames : List Frame)
    (s : Store) (d : Nat)
    (h : ∀ f ∈ frames, (frameSlot f p f.epoch).armed = true) :
    (nestedDepthRun p frames s d).2 = frames := by
  induction d generalizing s frames with
  | zero => rfl
  | succ d ih =>
      let inherited := match frames with
        | [] => ([] : List ObjId)
        | f :: _ => f.tracked
      let tracked := ([p] : List ObjId).foldl
        (fun acc q => if acc.contains q then acc else acc ++ [q])
        inherited
      have htr : tracked.contains p = true :=
        fold_push_contains inherited p
      let nf : Frame := newFrame tracked
      have hent : frameEnter frames [p] = nf :: frames := rfl
      have hnft : nf.tracked.contains p = true := htr
      have hfs1 : (pushArmed s (frameEnter frames [p]) p (Int.ofNat d)).2 =
          armCurrent nf p (listGet s p).length :: frames := by
        rw [hent]
        simp only [pushArmed, armAllFrames]
        simp only [hnft, ↓reduceIte]
        rw [map_armSlot_armed p (listGet s p).length frames h]
      have hstate : (pushArmed s (frameEnter frames [p]) p (Int.ofNat d)).1 =
          pushList s p (Int.ofNat d) := rfl
      have hall : ∀ f ∈ armCurrent nf p (listGet s p).length :: frames,
          (frameSlot f p f.epoch).armed = true := by
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hmem
        · exact armCurrent_slot_armed nf p (listGet s p).length
        · exact h f hmem
      have hrec := ih (s := pushList s p (Int.ofNat d))
        (frames := armCurrent nf p (listGet s p).length :: frames)
        hall
      change frameCommit
        (nestedDepthRun p
          (pushArmed s (frameEnter frames [p]) p
            (Int.ofNat d)).2
          (pushArmed s (frameEnter frames [p]) p
            (Int.ofNat d)).1
          d).2 = frames
      rw [hfs1, hstate, hrec]
      rfl

theorem nestedDepthRun_store (p : ObjId) (frames : List Frame)
    (s : Store) (d : Nat) :
    listGet (nestedDepthRun p frames s d).1 p =
      listGet s p ++ depthValues d := by
  induction d generalizing s frames with
  | zero => simp [nestedDepthRun, depthValues]
  | succ d ih =>
      simp only [nestedDepthRun, pushArmed]
      rw [ih]
      simp only [pushList, listGet_set_self, List.append_assoc,
        List.singleton_append, depthValues]

theorem nested_depth_restores (s : Store) (p : ObjId)
    (v0 : Val) (d : Nat) :
    let outer : Frame :=
      { trackedFrame p with
          epoch := 0,
          slots := [(p, 0, { armed := true,
                             len := (listGet s p).length })] }
    let s1 := pushList s p v0
    listGet (frameAbort
      (nestedDepthRun p [outer] s1 d).1
      (nestedDepthRun p [outer] s1 d).2).1 p =
      listGet s p := by
  intro outer s1
  have houter : ∀ f ∈ ([outer] : List Frame),
      (frameSlot f p f.epoch).armed = true := by
    intro f hf
    rw [List.mem_singleton] at hf
    subst f
    simp only [outer, trackedFrame, newFrame, frameSlot,
      List.find?_cons, List.find?_nil, peer_beq_self,
      Bool.true_and, ↓reduceIte]
  have hfs := nestedDepthRun_frames p [outer] s1 d houter
  have hst := nestedDepthRun_store p [outer] s1 d
  rcases hrun : nestedDepthRun p [outer] s1 d with ⟨s2, fs2⟩
  rw [hrun] at hfs hst
  have hfs' : fs2 = [outer] := hfs
  have hst' : listGet s2 p = listGet s1 p ++ depthValues d := hst
  have habort : listGet (frameAbort s2 fs2).1 p =
      (listGet s2 p).take (listGet s p).length := by
    rw [hfs']
    exact simple_armed_abort s2 p (listGet s p).length
  rw [habort, hst']
  have hs1 : listGet s1 p = listGet s p ++ [v0] := by
    simp only [s1, pushList, listGet_set_self]
  rw [hs1, List.append_assoc]
  exact take_append_of_length (listGet s p) ([v0] ++ depthValues d)

/-! ## Multi-epoch rollback with distinct saved lengths and observers -/

/-- A frame with epochs `0 .. n`, each saving its own list length `lenAt i`,
and a boundary observer at every `e < n`. -/
def multiEpochFrameOf (p : ObjId) (n : Nat) (lenAt : Nat → Nat) : Frame :=
  { (newFrame [p]) with
      epoch := n,
      slots := (List.range (n + 1)).map
        (fun i => (p, i, ({ armed := true, len := lenAt i } : Slot))),
      observers := (List.range n).map (fun i => (i, p)) }

theorem multiEpochFrameOf_actions (p : ObjId) (n : Nat)
    (lenAt : Nat → Nat) :
    (multiEpochFrameOf p n lenAt).actions = [] := rfl

theorem multiEpochFrameOf_backs (p : ObjId) (n : Nat)
    (lenAt : Nat → Nat) :
    (multiEpochFrameOf p n lenAt).backs = [] := rfl

theorem filter_map_range_slot (p : ObjId) (f : Nat → Slot) (m e : Nat) :
    ((List.range m).map (fun i => (p, i, f i))).filter
        (fun t => t.2.1 == e) =
      if e < m then [(p, e, f e)] else [] := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton,
        List.filter_append, ih]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hlt : e < m
      · have hlt' : e < m + 1 := Nat.lt_succ_of_lt hlt
        have hne : (m == e) = false := by
          cases hb : (m == e) with
          | false => rfl
          | true =>
              exact absurd (Nat.beq_eq.mp hb) (Nat.ne_of_gt hlt)
        have hnot : ¬ ((m == e) = true) := by
          rw [hne]
          intro h
          cases h
        rw [if_pos hlt, if_neg hnot, List.append_nil, if_pos hlt']
      · by_cases heq : e = m
        · subst e
          have hnotlt : ¬ m < m := Nat.lt_irrefl m
          have hbeq : (m == m) = true := peer_beq_self m
          have hmlt : m < m + 1 := Nat.lt_succ_self m
          rw [if_neg hnotlt, if_pos hbeq, List.nil_append,
            if_pos hmlt]
        · have hgt : m < e :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
          have hlt' : ¬ e < m + 1 :=
            Nat.not_lt.mpr (Nat.succ_le_of_lt hgt)
          have hne : (m == e) = false := by
            cases hb : (m == e) with
            | false => rfl
            | true =>
                exact absurd (Nat.beq_eq.mp hb) (Ne.symm heq)
          have hnot : ¬ ((m == e) = true) := by
            rw [hne]
            intro h
            cases h
          rw [if_neg hlt, if_neg hnot, List.append_nil,
            if_neg hlt']

theorem find_range_pair (p : ObjId) (m e : Nat) :
    ((List.range m).map (fun i => (i, p))).find?
        (fun t => t.1 == e) =
      if e < m then some (e, p) else none := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton,
        List.find?_append, ih]
      simp only [List.find?_cons, List.find?_nil]
      by_cases hlt : e < m
      · have hlt' : e < m + 1 := Nat.lt_succ_of_lt hlt
        rw [if_pos hlt, Option.some_or, if_pos hlt']
      · by_cases heq : e = m
        · subst e
          have hnotlt : ¬ m < m := Nat.lt_irrefl m
          have hbeq : (m == m) = true := peer_beq_self m
          rw [if_neg hnotlt]
          simp only [hbeq, Option.none_or]
          rw [if_pos (Nat.lt_succ_self m)]
        · have hne : (m == e) = false := by
            cases hb : (m == e) with
            | false => rfl
            | true =>
                exact absurd (Nat.beq_eq.mp hb) (Ne.symm heq)
          have hlt' : ¬ e < m + 1 := by
            have hgt : m < e :=
              Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
            exact Nat.not_lt.mpr (Nat.succ_le_of_lt hgt)
          rw [if_neg hlt]
          simp only [hne]
          rw [Option.none_or, if_neg hlt']

theorem frameObserver_multiEpochFrameOf (p : ObjId) (n e : Nat)
    (lenAt : Nat → Nat) :
    frameObserver (multiEpochFrameOf p n lenAt) e =
      if e < n then some p else none := by
  unfold frameObserver
  rw [show (multiEpochFrameOf p n lenAt).observers =
      (List.range n).map (fun i => (i, p)) from rfl]
  rw [find_range_pair]
  by_cases h : e < n <;> simp [h]

theorem applyBacksEpoch_multiEpoch (s : Store) (p : ObjId) (n e : Nat)
    (lenAt : Nat → Nat) :
    applyBacksEpoch s (multiEpochFrameOf p n lenAt) e = s := by
  unfold applyBacksEpoch
  rw [show (multiEpochFrameOf p n lenAt).backs = [] from rfl]
  simp

theorem applyCutsEpoch_multiEpoch (s : Store) (p : ObjId) (n e : Nat)
    (lenAt : Nat → Nat) (he : e ≤ n) :
    applyCutsEpoch s (multiEpochFrameOf p n lenAt) e =
      applyCut s p (lenAt e) := by
  unfold applyCutsEpoch
  rw [show (multiEpochFrameOf p n lenAt).slots =
      (List.range (n + 1)).map
        (fun i => (p, i, ({ armed := true, len := lenAt i } : Slot)))
      from rfl]
  rw [filter_map_range_slot]
  have h : e < n + 1 := Nat.lt_succ_of_le he
  simp [h, applyCutEntry]

theorem listGet_applyCut (s : Store) (p : ObjId) (n : Nat) :
    listGet (applyCut s p n) p = (listGet s p).take n := by
  unfold applyCut
  exact listGet_set_self s p ((listGet s p).take n)

theorem listSet_set_self (s : Store) (p : ObjId) (xs ys : List Val) :
    listSet (listSet s p xs) p ys = listSet s p ys := by
  cases s with
  | mk lists maps =>
    simp only [listSet]
    congr 1
    funext j
    by_cases hj : j = p <;> simp [hj]

theorem applyCut_applyCut (s : Store) (p : ObjId) (a b : Nat)
    (h : a ≤ b) :
    applyCut (applyCut s p b) p a = applyCut s p a := by
  unfold applyCut
  rw [listGet_set_self, take_take_min, Nat.min_eq_left h,
    listSet_set_self]

theorem length_take_of_le {α : Type} (xs : List α) (n : Nat)
    (h : n ≤ xs.length) : (xs.take n).length = n := by
  rw [List.length_take, Nat.min_eq_left h]

theorem take_of_length_le {α : Type} (xs : List α) (n : Nat)
    (h : xs.length ≤ n) : xs.take n = xs := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
      cases n with
      | zero => simp at h
      | succ n =>
          simp only [List.length_cons] at h
          simp [List.take, ih n (Nat.le_of_succ_le_succ h)]

theorem listSet_listGet (s : Store) (p : ObjId) :
    listSet s p (listGet s p) = s := by
  cases s with
  | mk lists maps =>
      simp only [listSet, listGet]
      congr 1
      funext j
      by_cases hj : j = p <;> simp [hj]

theorem applyCut_idempotent (s : Store) (p : ObjId) (n : Nat)
    (h : (listGet s p).length ≤ n) : applyCut s p n = s := by
  unfold applyCut
  have ht : (listGet s p).take n = listGet s p :=
    take_of_length_le (listGet s p) n h
  rw [ht]
  exact listSet_listGet s p

theorem fold_range_tail (p : ObjId) (lenAt : Nat → Nat) (n : Nat)
    (acc : Store × List Nat)
    (hcut : applyCut acc.1 p (lenAt n) = acc.1) :
    (List.range n).reverse.foldl
      (fun acc e =>
        let obs := if e < n then
          [(listGet acc.1 p).length] else []
        (applyCut acc.1 p (lenAt e), acc.2 ++ obs)) acc =
    (List.range (n + 1)).reverse.foldl
      (fun acc e =>
        let obs := if e < n then
          [(listGet acc.1 p).length] else []
        (applyCut acc.1 p (lenAt e), acc.2 ++ obs)) acc := by
  have hrange : (List.range (n + 1)).reverse =
      n :: (List.range n).reverse := by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton]
    rfl
  rw [hrange, List.foldl_cons]
  have hstep :
      (let obs := if n < n then [(listGet acc.1 p).length] else []
       (applyCut acc.1 p (lenAt n), acc.2 ++ obs)) = acc := by
    simp [hcut]
  rw [hstep]

theorem lenAt_mono (f : Nat → Nat) (n : Nat)
    (h : ∀ i < n, f i ≤ f (i + 1)) :
    ∀ i j, i ≤ j → j ≤ n → f i ≤ f j := by
  intro i j hij hjn
  induction j generalizing i with
  | zero =>
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi0
      exact Nat.le_refl _
  | succ j ih =>
      by_cases heq : i = j + 1
      · subst i
        exact Nat.le_refl _
      · have hlt : i < j + 1 := Nat.lt_of_le_of_ne hij heq
        have hilej : i ≤ j := Nat.lt_succ_iff.mp hlt
        have hjle : j ≤ n := Nat.le_of_succ_le hjn
        exact Nat.le_trans (ih i hilej hjle)
          (h j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hjn))

theorem rollbackStep_multiEpoch (p : ObjId) (n e : Nat)
    (lenAt : Nat → Nat) (he : e ≤ n) (acc : Store × List Nat) :
    rollbackStep (multiEpochFrameOf p n lenAt) acc e =
      let obs := if e < n then [(listGet acc.1 p).length] else []
      (applyCut acc.1 p (lenAt e), acc.2 ++ obs) := by
  unfold rollbackStep
  rw [multiEpochFrameOf_actions]
  simp only [List.filter_nil, List.isEmpty_nil, ↓reduceIte]
  rw [frameObserver_multiEpochFrameOf]
  rw [show (multiEpochFrameOf p n lenAt).epoch = n from rfl]
  rw [applyBacksEpoch_multiEpoch,
    applyCutsEpoch_multiEpoch acc.1 p n e lenAt he]
  by_cases h : e < n <;> simp [h]

theorem fold_multiEpoch_obs (p : ObjId) (lenAt : Nat → Nat) (n : Nat)
    (es : List Nat) (acc : Store × List Nat)
    (h : ∀ e ∈ es, e < n) :
    es.foldl (fun acc e =>
      let obs := if e < n + 1 then
        [(listGet acc.1 p).length] else []
      (applyCut acc.1 p (lenAt e), acc.2 ++ obs)) acc =
    es.foldl (fun acc e =>
      let obs := if e < n then
        [(listGet acc.1 p).length] else []
      (applyCut acc.1 p (lenAt e), acc.2 ++ obs)) acc := by
  induction es generalizing acc with
  | nil => rfl
  | cons e rest ih =>
      have he := h e (by simp)
      rw [List.foldl_cons, List.foldl_cons,
        if_pos (Nat.lt_succ_of_lt he), if_pos he]
      exact ih _ (fun x hx => h x (by simp [hx]))

theorem fold_multiEpoch (s : Store) (pre : List Nat) (p : ObjId)
    (n : Nat) (lenAt : Nat → Nat)
    (hmono : ∀ i < n, lenAt i ≤ lenAt (i + 1))
    (hbound : lenAt n ≤ (listGet s p).length) :
    (List.range (n + 1)).reverse.foldl
      (fun acc e =>
        let obs := if e < n then
          [(listGet acc.1 p).length] else []
        (applyCut acc.1 p (lenAt e), acc.2 ++ obs))
      (s, pre) =
    (applyCut s p (lenAt 0),
      pre ++ (List.range n).reverse.map
        (fun e => lenAt (e + 1))) := by
  induction n generalizing s pre with
  | zero =>
      simp [List.range_one, applyCut]
  | succ n ih =>
      have hrange : (List.range (n + 2)).reverse =
          (n + 1) :: n :: (List.range n).reverse := by
        rw [show n + 2 = (n + 1) + 1 by simp [Nat.add_assoc],
          List.range_succ, List.reverse_append,
          List.reverse_singleton]
        rw [List.range_succ, List.reverse_append, List.reverse_singleton]
        simp [List.append_assoc]
      have hrange1 : (List.range (n + 1)).reverse =
          n :: (List.range n).reverse := by
        rw [List.range_succ, List.reverse_append, List.reverse_singleton]
        rfl
      rw [hrange]
      simp only [List.foldl_cons]
      simp only [Nat.lt_irrefl, if_false, Nat.lt_succ_self, if_true,
        List.append_nil]
      let s1 := applyCut s p (lenAt (n + 1))
      have hlen1 : (listGet s1 p).length = lenAt (n + 1) := by
        unfold s1
        rw [listGet_applyCut]
        exact length_take_of_le (listGet s p) _ hbound
      rw [hlen1]
      let s2 := applyCut s1 p (lenAt n)
      have hmono_n : ∀ i < n, lenAt i ≤ lenAt (i + 1) :=
        fun i hi => hmono i (Nat.lt_succ_of_lt hi)
      have hn_le : lenAt n ≤ (listGet s2 p).length := by
        unfold s2
        rw [listGet_applyCut]
        rw [length_take_of_le (listGet s1 p) (lenAt n)]
        · exact Nat.le_refl _
        · rw [hlen1]
          exact hmono n (Nat.lt_succ_self n)
      have hconv := fold_multiEpoch_obs p lenAt n
        (List.range n).reverse
        (s2, pre ++ [lenAt (n + 1)])
        (by
          intro e he
          rw [List.mem_reverse, List.mem_range] at he
          exact he)
      rw [hconv]
      have hcut : applyCut s2 p (lenAt n) = s2 := by
        apply applyCut_idempotent
        unfold s2
        rw [listGet_applyCut]
        rw [length_take_of_le (listGet s1 p) (lenAt n) (by
          rw [hlen1]
          exact hmono n (Nat.lt_succ_self n))]
        exact Nat.le_refl _
      rw [fold_range_tail p lenAt n (s2, pre ++ [lenAt (n + 1)]) hcut]
      rw [ih s2 (pre ++ [lenAt (n + 1)]) hmono_n hn_le]
      have h0n : lenAt 0 ≤ lenAt n :=
        lenAt_mono lenAt (n + 1) hmono 0 n
          (Nat.zero_le n) (Nat.le_succ n)
      have h0n1 : lenAt 0 ≤ lenAt (n + 1) :=
        lenAt_mono lenAt (n + 1) hmono 0 (n + 1)
          (Nat.zero_le _) (Nat.le_refl _)
      have hstore : applyCut s2 p (lenAt 0) =
          applyCut s p (lenAt 0) := by
        unfold s2
        unfold s1
        rw [applyCut_applyCut _ p (lenAt 0) (lenAt n) h0n]
        exact applyCut_applyCut s p (lenAt 0) (lenAt (n + 1)) h0n1
      rw [hstore]
      congr 1
      rw [hrange1]
      simp [List.append_assoc]

theorem foldl_rollbackStep_multiEpoch (p : ObjId) (lenAt : Nat → Nat)
    (n : Nat) (es : List Nat) (acc : Store × List Nat)
    (h : ∀ e ∈ es, e ≤ n) :
    es.foldl (fun acc e =>
      rollbackStep (multiEpochFrameOf p n lenAt) acc e) acc =
    es.foldl (fun acc e =>
      let obs := if e < n then
        [(listGet acc.1 p).length] else []
      (applyCut acc.1 p (lenAt e), acc.2 ++ obs)) acc := by
  induction es generalizing acc with
  | nil => rfl
  | cons e rest ih =>
      have he := h e (by simp)
      rw [List.foldl_cons, List.foldl_cons,
        rollbackStep_multiEpoch p n e lenAt he acc]
      exact ih _ (fun x hx => h x (by simp [hx]))

/-- For any epoch count `n` and nondecreasing saved lengths `lenAt`, aborting a
frame with an observer at every epoch boundary restores the length saved by
epoch 0, and each boundary observer sees the exact restored boundary length of
the newer epoch in LIFO order. -/
theorem multiEpoch_distinct_observers (s : Store) (p : ObjId) (n : Nat)
    (lenAt : Nat → Nat)
    (hmono : ∀ i < n, lenAt i ≤ lenAt (i + 1))
    (hbound : lenAt n ≤ (listGet s p).length) :
    (listGet (rollbackFrame s (multiEpochFrameOf p n lenAt)).1 p).length =
        lenAt 0 ∧
    (rollbackFrame s (multiEpochFrameOf p n lenAt)).2 =
        (List.range n).reverse.map (fun e => lenAt (e + 1)) := by
  have hfold := foldl_rollbackStep_multiEpoch p lenAt n
    (List.range (n + 1)).reverse (s, [])
    (by
      intro e he
      rw [List.mem_reverse, List.mem_range] at he
      exact Nat.le_of_lt_succ he)
  unfold rollbackFrame
  rw [show (multiEpochFrameOf p n lenAt).epoch = n from rfl]
  rw [hfold]
  rw [fold_multiEpoch s [] p n lenAt hmono hbound]
  constructor
  · rw [listGet_applyCut, length_take_of_le (listGet s p) (lenAt 0)]
    · exact Nat.le_trans
        (lenAt_mono lenAt n hmono 0 n (Nat.zero_le n) (Nat.le_refl n))
        hbound
  · simp

/-- Ordered actions unwind strictly newest-first: a list cut and a map
restore recorded in the same epoch take effect in reverse arming order. -/
theorem ordered_actions_unwind_reverse :
    let out := rollbackFrame
      (mapSet (listSet emptyStore 0 [7, 8, 9]) 1 5 100)
      { (newFrame [0, 1]) with
          epoch := 0,
          actions := [(0, .restore 1 5 (some 9)),
                      (0, .cut 0 2),
                      (0, .restore 1 5 none),
                      (0, .cut 0 1)] }
    listGet out.1 0 = [7] ∧
    mapLookup out.1 1 5 = none := by
  decide

private theorem cut_after_push (s : Store) (p : ObjId) (v : Val) :
    applyCut (pushList s p v) p (listGet s p).length = s := by
  cases s with
  | mk lists maps =>
    simp only [applyCut, pushList, listGet, listSet]
    congr 1
    funext x
    by_cases h : x = p <;> simp_all

private theorem restore_after_put (s : Store) (p : ObjId) (k : Key) (v : Val) :
    applyRollbackAction (mapSet s p k v) (.restore p k (mapLookup s p k)) = s := by
  cases h : mapLookup s p k <;>
    simpa [applyRollbackAction, restoreBack, applyUndoEntry, putMap, h] using
      applyUndoEntry_put_inverse s p k v

/-- A command whose inverse is recorded in the current frame. -/
def LogsIn (tracked : List ObjId) : RbCmd → Prop
  | .push p _ => tracked.contains p = true
  | .put .. => True
  | _ => False

private theorem nat_beq_self (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem filter_epoch_cons_self (e : Nat) (a : RollbackAction)
    (rest : List (Nat × RollbackAction)) :
    List.filter (fun t => t.1 == e) ((e, a) :: rest) =
      (e, a) :: List.filter (fun t => t.1 == e) rest :=
  List.filter_cons_of_pos (nat_beq_self e)

private theorem rbStep_logs_inverse (st : RbState) (f : Frame) (tail : List Frame)
    (c : RbCmd) (hframe : st.frames = f :: tail) (hc : LogsIn f.tracked c) :
    let next := rbStep st c
    ∃ f' tail', next.frames = f' :: tail' ∧ f'.tracked = f.tracked ∧ f'.epoch = f.epoch ∧
      (f'.actions.filter (fun t => t.1 == f.epoch)).isEmpty = false ∧
      applyActionsEpoch next.store f' f.epoch = applyActionsEpoch st.store f f.epoch := by
  cases c with
  | push p v =>
    have hcontains : f.tracked.contains p = true := by
      simpa only [LogsIn] using hc
    let n := (listGet st.store p).length
    let armed := armCurrent f p n
    let tail' := tail.map fun g => if hasArmedSlot g p then logCut (armSlot g p n) p n else g
    have ha : armed.tracked = f.tracked ∧ armed.epoch = f.epoch ∧ armed.actions = f.actions := by
      simp only [armed, armCurrent]
      split <;> simp [setFrameSlot]
    refine ⟨logCut armed p n, tail', ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rbStep, pushArmedLog, hframe, armAllFramesLog, hcontains, armed, n, tail',
        ↓reduceIte]
    · rw [logCut, ha.1]
    · rw [logCut, ha.2.1]
    · rw [logCut, ha.2.1, filter_epoch_cons_self]
      rfl
    · simp only [rbStep, pushArmedLog, applyActionsEpoch, logCut, ha.2.1, ha.2.2,
        filter_epoch_cons_self, List.map_cons, List.foldl_cons, applyRollbackAction, n,
        cut_after_push]
  | put p k v =>
    let old := mapLookup st.store p k
    let f' := { f with
      backs := (f.epoch, p, k, old) :: f.backs
      actions := (f.epoch, .restore p k old) :: f.actions }
    refine ⟨f', tail, ?_, rfl, rfl, ?_, ?_⟩
    · unfold rbStep
      rw [hframe]
    · simp only [f', filter_epoch_cons_self]
      rfl
    · simp only [rbStep, f', applyActionsEpoch, filter_epoch_cons_self, List.map_cons,
        List.foldl_cons, old]
      rw [restore_after_put st.store p k v]
  | enter _ | observe _ | commit | abort | fail | mark _ => exact False.elim hc

/-- Any sequence of reversible writes in one epoch has an inverse in the
ordered log of the actual command interpreter, even with enclosing frames. -/
theorem runRbCmds_epoch_inverse (st : RbState) (f : Frame) (tail : List Frame)
    (hframe : st.frames = f :: tail) (cmds : List RbCmd)
    (hcmds : ∀ c ∈ cmds, LogsIn f.tracked c) :
    let next := runRbCmds st cmds
    ∃ f' tail', next.frames = f' :: tail' ∧ f'.tracked = f.tracked ∧ f'.epoch = f.epoch ∧
      ((f'.actions.filter (fun t => t.1 == f.epoch)).isEmpty = true →
        cmds = [] ∧ (f.actions.filter (fun t => t.1 == f.epoch)).isEmpty = true) ∧
      applyActionsEpoch next.store f' f.epoch = applyActionsEpoch st.store f f.epoch := by
  induction cmds generalizing st f tail with
  | nil => exact ⟨f, tail, hframe, rfl, rfl, fun h => ⟨rfl, h⟩, rfl⟩
  | cons c rest ih =>
    obtain ⟨g, gs, hg, htrack, hepoch, hlog, hinv⟩ :=
      rbStep_logs_inverse st f tail c hframe (hcmds c (by simp))
    obtain ⟨g', gs', hg', htrack', hepoch', hempty, hinv'⟩ :=
      ih (rbStep st c) g gs hg (fun a ha => htrack ▸ hcmds a (List.mem_cons_of_mem _ ha))
    refine ⟨g', gs', hg', htrack'.trans htrack, hepoch'.trans hepoch, ?_, ?_⟩
    · rw [← hepoch]
      rw [← hepoch] at hlog
      intro h
      have h' := (hempty h).2
      rw [hlog] at h'
      cases h'
    · rw [← hepoch]
      simpa only [runRbCmds, hepoch, hinv] using hinv'

/-- An epoch started with no previous writes restores its entry store when
there is at least one logged write. This is the action branch of `rollbackStep`. -/
theorem rollback_logged_epoch_restores (st : RbState) (f : Frame) (tail : List Frame)
    (hframe : st.frames = f :: tail) (cmds : List RbCmd) (hne : cmds ≠ [])
    (hcmds : ∀ c ∈ cmds, LogsIn f.tracked c)
    (hfresh : f.actions.filter (fun t => t.1 == f.epoch) = []) :
    let next := runRbCmds st cmds
    ∃ f' tail', next.frames = f' :: tail' ∧ f'.epoch = f.epoch ∧
      (rollbackStep f' (next.store, []) f.epoch).1 = st.store := by
  obtain ⟨f', tail', hframes, _, hepoch, hempty, hinv⟩ :=
    runRbCmds_epoch_inverse st f tail hframe cmds hcmds
  refine ⟨f', tail', hframes, hepoch, ?_⟩
  have hlog : (f'.actions.filter (fun t => t.1 == f.epoch)).isEmpty = false := by
    cases h : (f'.actions.filter (fun t => t.1 == f.epoch)).isEmpty with
    | false => rfl
    | true => exact False.elim (hne (hempty h).1)
  simpa [rollbackStep, hlog, applyActionsEpoch, hfresh] using hinv

private def epochObservation (f : Frame) (s : Store) (e : Nat) : List Nat :=
  if e < f.epoch then
    match frameObserver f e with
    | some p => [(listGet s p).length]
    | none => []
  else []

/-- Given the checkpoint inverse for every epoch, the frame restores entry
state and its handlers observe the pre-undo store in reverse epoch order.
An epoch with no logged actions has an identity legacy rollback. -/
theorem rollbackFrame_logged_observers (f : Frame) (checkpoint : Nat → Store)
    (hinv : ∀ e ≤ f.epoch, applyActionsEpoch (checkpoint (e + 1)) f e = checkpoint e)
    (hnoLog : ∀ e ≤ f.epoch, (f.actions.filter (fun t => t.1 == e)).isEmpty = true →
      applyCutsEpoch (applyBacksEpoch (checkpoint (e + 1)) f e) f e = checkpoint e) :
    rollbackFrame (checkpoint (f.epoch + 1)) f =
      (checkpoint 0, (List.range (f.epoch + 1)).reverse.flatMap
        (fun e => epochObservation f (checkpoint (e + 1)) e)) := by
  have hstep (e : Nat) (he : e ≤ f.epoch) (seen : List Nat) :
      rollbackStep f (checkpoint (e + 1), seen) e =
        (checkpoint e, seen ++ epochObservation f (checkpoint (e + 1)) e) := by
    unfold rollbackStep epochObservation
    cases hlog : (f.actions.filter (fun t => t.1 == e)).isEmpty <;>
      (simp [hlog, hinv e he, fun h => hnoLog e he h] <;> rfl)
  have hfold (n : Nat) (hn : n ≤ f.epoch + 1) (seen : List Nat) :
      (List.range n).reverse.foldl (rollbackStep f) (checkpoint n, seen) =
        (checkpoint 0, seen ++ (List.range n).reverse.flatMap
          (fun e => epochObservation f (checkpoint (e + 1)) e)) := by
    induction n generalizing seen with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_singleton, List.cons_append, List.nil_append, List.foldl_cons,
        List.flatMap_cons]
      have hn' : n ≤ f.epoch := Nat.le_of_succ_le_succ hn
      rw [hstep n hn', ih (Nat.le_succ_of_le hn'), List.append_assoc]
  exact hfold (f.epoch + 1) (Nat.le_refl _) []

end Formal.Proofs.Rollback
