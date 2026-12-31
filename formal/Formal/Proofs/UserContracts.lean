import Formal.Spec.Rollback
import Formal.Spec.UserContracts

set_option backward.match.sparseCases false

namespace Formal.Proofs.UserContracts

open Formal.UserContracts

theorem envLookup_bind_same (env : Env) (x : VarId) (v : Val) :
    envLookup (envBind env x v) x = some v := by
  simp [envBind, envLookup]

theorem envLookup_bind_ne (env : Env) {x y : VarId} (v : Val) (h : x ≠ y) :
    envLookup (envBind env y v) x = envLookup env x := by
  simp [envBind, envLookup, h]

theorem eval_three_valued_sound (env : Env) (e : PureExpr) :
    (evalResult env e = .ok ↔ holds env e) ∧
    (evalResult env e = .false ↔ eval env e = some (.bool false)) ∧
    (evalResult env e = .fault ↔
      (eval env e = none ∨ ∃ n, eval env e = some (.int n))) := by
  unfold evalResult holds
  cases hv : eval env e with
  | none => simp
  | some v =>
      cases v with
      | int n => simp
      | bool b => cases b <;> simp

theorem eval_intLit (env : Env) (n : Int) : eval env (.intLit n) = some (.int n) := rfl

theorem eval_boolLit (env : Env) (b : Bool) : eval env (.boolLit b) = some (.bool b) := rfl

theorem eval_ite_true {env : Env} {c t e : PureExpr} (h : holds env c) :
    eval env (.ite c t e) = eval env t := by
  unfold holds at h
  simp [eval, asBool, h]

theorem eval_ite_false {env : Env} {c t e : PureExpr} (h : eval env c = some (.bool false)) :
    eval env (.ite c t e) = eval env e := by
  simp [eval, asBool, h]

theorem eval_letIn (env : Env) (x : VarId) (rhs body : PureExpr) :
    eval env (.letIn x rhs body) = (eval env rhs).bind fun v => eval (envBind env x v) body :=
  rfl

theorem eval_and_true_iff (env : Env) (l r : PureExpr) :
    holds env (.binOp .and l r) ↔ holds env l ∧ holds env r := by
  unfold holds
  cases hl : eval env l with
  | none => simp [eval, evalBin, asBool, hl]
  | some v =>
    cases v with
    | int n => simp [eval, evalBin, asBool, hl]
    | bool b =>
      cases b
      · simp [eval, evalBin, asBool, hl]
      · cases hr : eval env r with
        | none => simp [eval, evalBin, asBool, hl, hr]
        | some v => cases v <;> simp [eval, evalBin, asBool, hl, hr]

theorem eval_or_true_iff (env : Env) (l r : PureExpr) :
    holds env (.binOp .or l r) ↔ holds env l ∨ (eval env l = some (.bool false) ∧ holds env r) := by
  unfold holds
  cases hl : eval env l with
  | none => simp [eval, evalBin, asBool, hl]
  | some v =>
    cases v with
    | int n => simp [eval, evalBin, asBool, hl]
    | bool b =>
      cases b
      · cases hr : eval env r with
        | none => simp [eval, evalBin, asBool, hl, hr]
        | some v => cases v <;> simp [eval, evalBin, asBool, hl, hr]
      · simp [eval, evalBin, asBool, hl]

theorem eval_not_true_iff (env : Env) (e : PureExpr) :
    holds env (.not e) ↔ eval env e = some (.bool false) := by
  unfold holds
  cases h : eval env e with
  | none => simp [eval, asBool, h]
  | some v => cases v <;> simp [eval, asBool, h]

theorem allHold_nil (env : Env) : allHold env [] := by
  intro p hp
  cases hp

theorem allHold_cons (env : Env) (p : PureExpr) (ps : List PureExpr) :
    allHold env (p :: ps) ↔ holds env p ∧ allHold env ps := by
  constructor
  · intro h
    exact ⟨h p (List.mem_cons_self ..), fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
  · intro ⟨hp, hs⟩ q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact hs q hq

theorem allHold_append (env : Env) (ps qs : List PureExpr) :
    allHold env (ps ++ qs) ↔ allHold env ps ∧ allHold env qs := by
  constructor
  · intro h
    exact ⟨fun p hp => h p (List.mem_append.mpr (.inl hp)),
      fun q hq => h q (List.mem_append.mpr (.inr hq))⟩
  · intro ⟨hp, hq⟩ p h
    exact (List.mem_append.mp h).elim (hp p) (hq p)

theorem eval_letIn_shadow_sound {env : Env} {x : VarId} {rhs : PureExpr} {v : Val}
    (h : eval env rhs = some v) : eval env (.letIn x rhs (.var x)) = some v := by
  simp [eval, h, envLookup_bind_same]

private theorem eval_congr_below {env other : Env} (e : PureExpr) (limit : Nat)
    (hbound : exprBound e ≤ limit)
    (hlookup : ∀ x, x < limit → envLookup env x = envLookup other x) :
    eval env e = eval other e := by
  induction e generalizing env other with
  | intLit | boolLit => rfl
  | var x => exact hlookup x hbound
  | neg e ih => simp only [eval]; rw [ih hbound hlookup]
  | neg64 e ih => simp only [eval]; rw [ih hbound hlookup]
  | not e ih => simp only [eval]; rw [ih hbound hlookup]
  | binOp op l r ihl ihr =>
    obtain ⟨hl, hr⟩ := Nat.max_le.mp hbound
    simp only [eval, ihl hl hlookup, ihr hr hlookup]
  | ite c t e ihc iht ihe =>
    obtain ⟨hc, hb⟩ := Nat.max_le.mp hbound
    obtain ⟨ht, he⟩ := Nat.max_le.mp hb
    simp only [eval, ihc hc hlookup, iht ht hlookup, ihe he hlookup]
  | letIn y rhs body ihr ihb =>
    have ⟨hr, hb⟩ := Nat.max_le.mp (Nat.max_le.mp hbound).2
    simp only [eval, ihr hr hlookup]
    congr 1
    funext v
    apply ihb hb
    intro x hx
    by_cases h : x = y
    · subst x
      rw [envLookup_bind_same, envLookup_bind_same]
    · rw [envLookup_bind_ne _ _ h, envLookup_bind_ne _ _ h, hlookup x hx]

private theorem eval_closeScope (scope : List VarId) (e : PureExpr) (env callee : Env)
    (hinside : ∀ x, x ∈ scope → envLookup env x = envLookup callee x)
    (houtside : ∀ x, x ∉ scope → envLookup callee x = none) :
    eval env (closeScope scope e) = eval callee e := by
  induction e generalizing scope env callee with
  | intLit | boolLit => rfl
  | var x =>
    have hmem : scope.any (fun y => decide (x = y)) = true ↔ x ∈ scope := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨y, hy, heq⟩
        exact (of_decide_eq_true heq).symm ▸ hy
      · intro hx
        exact ⟨x, hx, decide_eq_true rfl⟩
    cases hx : scope.any (fun y => decide (x = y)) with
    | true =>
      simp only [closeScope, hx]
      exact hinside x (hmem.mp hx)
    | false =>
      have hn : x ∉ scope := fun hm => Bool.noConfusion (hx.symm.trans (hmem.mpr hm))
      simp only [closeScope, hx]
      exact (houtside x hn).symm
  | neg e ih => simp only [closeScope, eval, ih scope env callee hinside houtside]
  | neg64 e ih => simp only [closeScope, eval, ih scope env callee hinside houtside]
  | not e ih => simp only [closeScope, eval, ih scope env callee hinside houtside]
  | binOp op l r ihl ihr =>
    simp only [closeScope, eval, ihl scope env callee hinside houtside,
      ihr scope env callee hinside houtside]
  | ite c t e ihc iht ihe =>
    simp only [closeScope, eval, ihc scope env callee hinside houtside,
      iht scope env callee hinside houtside, ihe scope env callee hinside houtside]
  | letIn y rhs body ihr ihb =>
    simp only [closeScope, eval, ihr scope env callee hinside houtside]
    congr 1
    funext v
    apply ihb
    · intro x hx
      by_cases h : x = y
      · subst x
        rw [envLookup_bind_same, envLookup_bind_same]
      · rw [envLookup_bind_ne _ _ h, envLookup_bind_ne _ _ h]
        exact hinside x ((List.mem_cons.mp hx).resolve_left h)
    · intro x hx
      have hxy : x ≠ y := fun h => hx (List.mem_cons.mpr (.inl h))
      rw [envLookup_bind_ne _ _ hxy]
      exact houtside x (fun h => hx (List.mem_cons_of_mem _ h))

private theorem eval_stageArgs (env : Env) (args : List PureExpr) (body : PureExpr)
    (next : Nat) (hbound : argsBound args ≤ next) :
    eval env (stageArgs next args body) =
      (evalArgs env args).bind fun vs => eval (stageValues next vs env) body := by
  induction args generalizing env next with
  | nil => rfl
  | cons arg args ih =>
    have ⟨_, hb⟩ := Nat.max_le.mp hbound
    cases ha : eval env arg with
    | none => simp only [stageArgs, eval, evalArgs, ha]; rfl
    | some v =>
      simp only [stageArgs, eval_letIn, evalArgs, ha, Option.bind_some, Option.bind_eq_bind]
      rw [ih (envBind env next v) (next + 1) (Nat.le_trans hb (Nat.le_succ _))]
      have hargs : evalArgs (envBind env next v) args = evalArgs env args := by
        clear ih ha hbound
        induction args with
        | nil => rfl
        | cons a rest ihr =>
          have ⟨hhead, htail⟩ := Nat.max_le.mp hb
          have he := eval_congr_below a next hhead (fun x hx =>
            envLookup_bind_ne env v (Nat.ne_of_lt hx))
          simp only [evalArgs, he, ihr htail]
      rw [hargs]
      cases evalArgs env args <;> rfl

private theorem envLookup_stageValues_lt (env : Env) (vs : List Val) {x next : Nat}
    (h : x < next) : envLookup (stageValues next vs env) x = envLookup env x := by
  induction vs generalizing env next with
  | nil => rfl
  | cons v vs ih =>
    rw [stageValues, ih _ (Nat.lt_succ_of_lt h), envLookup_bind_ne _ _ (Nat.ne_of_lt h)]

private theorem bindValues_scope {params : List VarId} {vs : List Val} {callee : Env}
    (hb : bindValues params vs = some callee) (x : VarId) :
    (∀ fallback, x ∈ params → envLookup (callee ++ fallback) x = envLookup callee x) ∧
    (x ∉ params → envLookup callee x = none) := by
  induction params generalizing vs callee with
  | nil =>
    cases vs with
    | nil =>
      cases hb
      exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ => rfl⟩
    | cons => cases hb
  | cons p ps ih =>
    cases vs with
    | nil => cases hb
    | cons v vs =>
      cases hs : bindValues ps vs with
      | none => simp [bindValues, hs] at hb
      | some tail =>
        simp only [bindValues, hs, Option.map_some, Option.some.injEq] at hb
        subst callee
        have ⟨hin, hout⟩ := ih hs
        constructor
        · intro fallback hx
          rcases List.mem_cons.mp hx with h | h
          · subst x
            simp [envBind, envLookup]
          · by_cases hp : x = p
            · simp [envBind, envLookup, hp]
            · simpa [envBind, envLookup, hp] using hin fallback h
        · intro hx
          have hp : x ≠ p := fun h => hx (List.mem_cons.mpr (.inl h))
          rw [envLookup_bind_ne _ _ hp]
          exact hout (fun h => hx (List.mem_cons_of_mem _ h))

private theorem bindValues_length {params : List VarId} {vs : List Val} {callee : Env}
    (h : bindValues params vs = some callee) : params.length = vs.length := by
  induction params generalizing vs callee with
  | nil => cases vs <;> simp_all [bindValues]
  | cons p ps ih =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      cases hs : bindValues ps vs with
      | none => simp [bindValues, hs] at h
      | some tail => simp [ih hs]

private theorem evalArgs_length {env : Env} {args : List PureExpr} {vs : List Val}
    (h : evalArgs env args = some vs) : args.length = vs.length := by
  induction args generalizing vs with
  | nil => cases h; rfl
  | cons a args ih =>
    cases ha : eval env a with
    | none => simp [evalArgs, ha] at h
    | some v =>
      cases hs : evalArgs env args with
      | none => simp [evalArgs, ha, hs] at h
      | some tail =>
        simp [evalArgs, ha, hs] at h
        subst vs
        simp [ih hs]

private theorem mem_lt_paramsBound {x : VarId} {params : List VarId} (h : x ∈ params) :
    x < paramsBound params := by
  induction params with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

private theorem envLookup_append_of_none {env : Env} {x : VarId}
    (h : envLookup env x = none) (rest : Env) : envLookup (env ++ rest) x = envLookup rest x := by
  induction env with
  | nil => rfl
  | cons entry env ih =>
    obtain ⟨y, v⟩ := entry
    by_cases hxy : x = y
    · simp [envLookup, hxy] at h
    · simp only [envLookup, ite_eq_right hxy] at h
      simpa only [List.cons_append, envLookup, ite_eq_right hxy] using ih h

private theorem eval_bindSlots (env : Env) (body : PureExpr) {next : Nat} {params : List VarId}
    {vs : List Val} {callee : Env} (hbound : paramsBound params ≤ next)
    (hb : bindValues params vs = some callee) :
    eval (stageValues next vs env) (bindSlots next params body) =
      eval (callee ++ stageValues next vs env) body := by
  induction params generalizing env body next vs callee with
  | nil => cases vs <;> cases hb <;> rfl
  | cons p ps ih =>
    cases vs with
    | nil => cases hb
    | cons v vs =>
      cases hs : bindValues ps vs with
      | none => simp [bindValues, hs] at hb
      | some tail =>
        simp only [bindValues, hs, Option.map_some, Option.some.injEq] at hb
        subst callee
        have ⟨_, hps⟩ := Nat.max_le.mp hbound
        simp only [stageValues, bindSlots]
        rw [ih _ _ (Nat.le_trans hps (Nat.le_succ _)) hs, eval_letIn]
        have hscope : next ∉ ps := fun h => Nat.not_lt_of_ge hps (mem_lt_paramsBound h)
        simp only [eval, envLookup_append_of_none ((bindValues_scope hs next).2 hscope),
          envLookup_stageValues_lt _ _ (Nat.lt_succ_self _), envLookup_bind_same, Option.bind_some]
        rfl

/-- The syntactic obligation evaluates exactly as the callee expression after
a successful argument evaluation, including ill-scoped or ill-typed bodies. -/
theorem eval_wrapArgs {env callee : Env} {params : List VarId} {args : List PureExpr}
    (body : PureExpr) (hb : bindArgs params args env = some callee) :
    eval env (wrapArgs params args body) = eval callee body := by
  cases hv : evalArgs env args with
  | none => simp [bindArgs, hv] at hb
  | some vs =>
    have hbv : bindValues params vs = some callee := by simpa [bindArgs, hv] using hb
    have harity := (bindValues_length hbv).trans (evalArgs_length hv).symm
    simp only [wrapArgs, ite_eq_left harity]
    rw [eval_stageArgs _ _ _ _ (Nat.le_max_left ..), hv, Option.bind_some,
      eval_bindSlots _ _ (Nat.le_max_right ..) hbv]
    exact eval_closeScope _ _ _ _ (fun x hx => (bindValues_scope hbv x).1 _ hx)
      (fun x hx => (bindValues_scope hbv x).2 hx)

theorem callVC_sound {env : Env} {callerAssumptions : List PureExpr} {callee : ContractFn}
    {args : List PureExpr} (hvc : callVC callerAssumptions callee.params args callee.requires) :
    CallObligation env callerAssumptions callee args := by
  intro hassume calleeEnv hbind req hreq
  have hwrapped := hvc env hassume ⟨calleeEnv, hbind⟩ _ (List.mem_map.mpr ⟨req, hreq, rfl⟩)
  unfold holds at hwrapped ⊢
  rw [eval_wrapArgs req hbind] at hwrapped
  exact hwrapped

theorem vc_sound {assumptions : List PureExpr} {callee : ContractFn} {args : List PureExpr}
    (h : callVC assumptions callee.params args callee.requires) :
    ∀ env, CallObligation env assumptions callee args := fun _ => callVC_sound h

theorem callVC_iff_obligations (assumptions : List PureExpr) (callee : ContractFn)
    (args : List PureExpr) :
    callVC assumptions callee.params args callee.requires ↔
      ∀ env, CallObligation env assumptions callee args := by
  constructor
  · exact vc_sound
  · intro h env hassume ⟨calleeEnv, hb⟩ p hp
    obtain ⟨req, hreq, rfl⟩ := List.mem_map.mp hp
    unfold holds
    rw [eval_wrapArgs req hb]
    exact h env hassume calleeEnv hb req hreq

theorem callVC_monotone_assumptions {assumptions extra : List PureExpr} {params : List VarId}
    {args reqs : List PureExpr} (hvc : callVC assumptions params args reqs) :
    callVC (extra ++ assumptions) params args reqs := by
  intro env h hb
  exact hvc env ((allHold_append env extra assumptions).mp h).2 hb

theorem branch_guard_satisfies_requires (assumptions : List PureExpr) (params : List VarId)
    (args : List PureExpr) (req : PureExpr) :
    callVC (wrapArgs params args req :: assumptions) params args [req] := by
  intro env h _ p hp
  have heq : p = wrapArgs params args req := by simpa using hp
  subst p
  exact ((allHold_cons env _ _).mp h).1

theorem safeDivReq_iff {env : Env} {p : VarId} :
    holds env (safeDivReq p) ↔ ∃ d : Int, envLookup env p = some (.int d) ∧ d ≠ 0 := by
  cases hv : envLookup env p with
  | none => simp [holds, safeDivReq, eval, evalBin, hv]
  | some v =>
    cases v with
    | bool b => simp [holds, safeDivReq, eval, evalBin, valEq, hv]
    | int d => simp [holds, safeDivReq, eval, evalBin, valEq, hv]

theorem safeDiv_nonzero_vc_sound {env calleeEnv : Env} {p : VarId} {arg : PureExpr} {d : Int}
    (he : eval env arg = some (.int d)) (hne : d ≠ 0)
    (hb : bindArgs [p] [arg] env = some calleeEnv) : holds calleeEnv (safeDivReq p) := by
  have heq : [(p, Val.int d)] = calleeEnv := by simpa [bindArgs, evalArgs, bindValues, he, envBind] using hb
  subst calleeEnv
  exact safeDivReq_iff.mpr ⟨d, envLookup_bind_same [] _ _, hne⟩

theorem divide_guarded_call_witness (a b : VarId) :
    callVC [safeDivReq b] [0, 1] [.var a, .var b] [safeDivReq 1] := by
  apply (callVC_iff_obligations _ ⟨[0, 1], [safeDivReq 1]⟩ _).mpr
  intro env hguard calleeEnv hb
  obtain ⟨d, hd, hne⟩ := safeDivReq_iff.mp ((allHold_cons env _ _).mp hguard).1
  apply (allHold_cons calleeEnv _ _).mpr
  refine ⟨?_, allHold_nil _⟩
  cases ha : envLookup env a with
  | none => simp [bindArgs, evalArgs, eval, ha] at hb
  | some v =>
    have hcallee : [(0, v), (1, Val.int d)] = calleeEnv := by
      simpa [bindArgs, evalArgs, bindValues, eval, ha, hd, envBind] using hb
    subst calleeEnv
    exact safeDivReq_iff.mpr ⟨d, rfl, hne⟩

theorem positive_sum_requires_witness (x y : VarId) :
    callVC [.binOp .gt (.var x) (.intLit 0), .binOp .gt (.var y) (.intLit 0)]
      [0, 1] [.var x, .var y] [.binOp .gt (.binOp .add (.var 0) (.var 1)) (.intLit 0)] := by
  let req := PureExpr.binOp .gt (.binOp .add (.var 0) (.var 1)) (.intLit 0)
  change callVC _ _ _ [req]
  apply (callVC_iff_obligations _ ⟨[0, 1], [req]⟩ _).mpr
  intro env hassume calleeEnv hb
  have int_positive (p : VarId) (h : holds env (.binOp .gt (.var p) (.intLit 0))) :
      ∃ n : Int, envLookup env p = some (.int n) ∧ 0 < n := by
    cases hp : envLookup env p with
    | none => simp [holds, eval, evalBin, evalIntBin, asInt, hp] at h
    | some v =>
      cases v with
      | bool b => simp [holds, eval, evalBin, evalIntBin, asInt, hp] at h
      | int n => exact ⟨n, rfl, by simpa [holds, eval, evalBin, evalIntBin, asInt, hp] using h⟩
  have h := (allHold_cons env _ _).mp hassume
  obtain ⟨m, hm, hmPos⟩ := int_positive x h.1
  obtain ⟨n, hn, hnPos⟩ := int_positive y ((allHold_cons env _ _).mp h.2).1
  have hcallee : [(0, Val.int m), (1, Val.int n)] = calleeEnv := by
    simpa [bindArgs, evalArgs, bindValues, eval, hm, hn, envBind] using hb
  subst calleeEnv
  apply (allHold_cons _ _ _).mpr
  refine ⟨?_, allHold_nil _⟩
  change some (Val.bool (decide (0 < m + n))) = some (Val.bool true)
  rw [decide_eq_true (Int.add_pos hmPos hnPos)]

theorem wrapArgs_preserves_caller_reads :
    eval [(0, .int 7)] (wrapArgs [0, 1] [.intLit 2, .var 0] (.var 1)) = some (.int 7) := rfl

theorem wrapArgs_isolates_callee :
    eval [(0, .int 7)] (wrapArgs [1] [.intLit 2] (.var 0)) = none := rfl

theorem substOne_avoids_capture :
    eval [(1, .int 7)] (substOne 0 (.var 1) (.letIn 1 (.intLit 2) (.var 0))) = some (.int 7) := rfl

theorem inI64Bool_iff (n : Int) : inI64Bool n = true ↔ inI64 n := by
  simp [inI64Bool, inI64]

theorem i64CheckedAdd_in_bounds (a b r : Int)
    (h : i64CheckedAdd a b = some r) : inI64 r := by
  simp only [i64CheckedAdd] at h
  split at h
  · rename_i hb
    injection h with hr
    rw [← hr]
    exact (inI64Bool_iff _).mp hb
  · cases h

theorem i64CheckedSub_in_bounds (a b r : Int)
    (h : i64CheckedSub a b = some r) : inI64 r := by
  simp only [i64CheckedSub] at h
  split at h
  · rename_i hb
    injection h with hr
    rw [← hr]
    exact (inI64Bool_iff _).mp hb
  · cases h

theorem i64CheckedMul_in_bounds (a b r : Int)
    (h : i64CheckedMul a b = some r) : inI64 r := by
  simp only [i64CheckedMul] at h
  split at h
  · rename_i hb
    injection h with hr
    rw [← hr]
    exact (inI64Bool_iff _).mp hb
  · cases h

theorem i64CheckedNeg_in_bounds (a r : Int)
    (h : i64CheckedNeg a = some r) : inI64 r := by
  simp only [i64CheckedNeg] at h
  split at h
  · rename_i hb
    injection h with hr
    rw [← hr]
    exact (inI64Bool_iff _).mp hb
  · cases h

theorem i64CheckedDiv_in_bounds (a b r : Int)
    (h : i64CheckedDiv a b = some r) : inI64 r := by
  simp only [i64CheckedDiv] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hb
        injection h with hr
        rw [← hr]
        exact (inI64Bool_iff _).mp hb
      · cases h

theorem i64CheckedMod_in_bounds (a b r : Int)
    (h : i64CheckedMod a b = some r) : inI64 r := by
  simp only [i64CheckedMod] at h
  split at h
  · cases h
  · split at h
    · injection h with hr
      rw [← hr]
      exact ⟨by decide, by decide⟩
    · split at h
      · rename_i hb
        injection h with hr
        rw [← hr]
        exact (inI64Bool_iff _).mp hb
      · cases h

theorem i64CheckedAdd_overflow_none : i64CheckedAdd i64Max 1 = none := by
  decide

theorem i64CheckedNeg_min_none : i64CheckedNeg i64Min = none := by
  decide

theorem i64CheckedDiv_zero_none (a : Int) : i64CheckedDiv a 0 = none := by
  simp [i64CheckedDiv]

theorem i64CheckedMod_zero_none (a : Int) : i64CheckedMod a 0 = none := by
  simp [i64CheckedMod]

theorem i64CheckedDiv_min_neg1_none : i64CheckedDiv i64Min (-1) = none := by
  simp [i64CheckedDiv, i64Min]

theorem i64CheckedMod_min_neg1_zero : i64CheckedMod i64Min (-1) = some 0 := by
  simp [i64CheckedMod, i64Min]

theorem eval_tdiv_neg_witness :
    eval [] (.binOp .tdiv (.intLit (-7)) (.intLit 2)) = some (.int (-3)) := rfl

theorem eval_tmod_neg_witness :
    eval [] (.binOp .tmod (.intLit (-7)) (.intLit 2)) = some (.int (-1)) := rfl

theorem i64CheckedAdd_eq_of_inI64 {a b : Int} (h : inI64 (a + b)) :
    i64CheckedAdd a b = some (a + b) := by
  simp [i64CheckedAdd, inI64Bool_iff, h]

theorem i64CheckedSub_eq_of_inI64 {a b : Int} (h : inI64 (a - b)) :
    i64CheckedSub a b = some (a - b) := by
  simp [i64CheckedSub, inI64Bool_iff, h]

theorem i64CheckedMul_eq_of_inI64 {a b : Int} (h : inI64 (a * b)) :
    i64CheckedMul a b = some (a * b) := by
  simp [i64CheckedMul, inI64Bool_iff, h]

theorem eval_add64_eq_of_inI64 {env : Env} {l r : PureExpr} {a b : Int}
    (hl : eval env l = some (.int a)) (hr : eval env r = some (.int b))
    (h : inI64 (a + b)) :
    eval env (.binOp .add64 l r) = some (.int (a + b)) := by
  simp [eval, evalBin, evalIntBinOpt, asInt, hl, hr, i64CheckedAdd_eq_of_inI64 h]

theorem eval_sub64_eq_of_inI64 {env : Env} {l r : PureExpr} {a b : Int}
    (hl : eval env l = some (.int a)) (hr : eval env r = some (.int b))
    (h : inI64 (a - b)) :
    eval env (.binOp .sub64 l r) = some (.int (a - b)) := by
  simp [eval, evalBin, evalIntBinOpt, asInt, hl, hr, i64CheckedSub_eq_of_inI64 h]

theorem eval_mul64_eq_of_inI64 {env : Env} {l r : PureExpr} {a b : Int}
    (hl : eval env l = some (.int a)) (hr : eval env r = some (.int b))
    (h : inI64 (a * b)) :
    eval env (.binOp .mul64 l r) = some (.int (a * b)) := by
  simp [eval, evalBin, evalIntBinOpt, asInt, hl, hr, i64CheckedMul_eq_of_inI64 h]

theorem eval_add64_overflow_none :
    eval [] (.binOp .add64 (.intLit i64Max) (.intLit 1)) = none := by
  decide

theorem entry_condition_even_witness :
    holds [(0, Val.int 8)] (evenReq 0) ∧
    holds [(0, Val.int 6)] (evenReq 0) ∧
    eval [(0, Val.int 7)] (evenReq 0) = some (.bool false) ∧
    eval [(0, Val.int 3)] (evenReq 0) = some (.bool false) ∧
    callVC [] [0] [.intLit 8] [evenReq 0] := by
  have h8 : eval [(0, Val.int 8)] (evenReq 0) = some (.bool true) := rfl
  have h6 : eval [(0, Val.int 6)] (evenReq 0) = some (.bool true) := rfl
  have h7 : eval [(0, Val.int 7)] (evenReq 0) = some (.bool false) := rfl
  have h3 : eval [(0, Val.int 3)] (evenReq 0) = some (.bool false) := rfl
  refine ⟨?_, ?_, h7, h3, ?_⟩
  · unfold holds
    exact h8
  · unfold holds
    exact h6
  · intro env hassume hb p hp
    have hp' : p = wrapArgs [0] [.intLit 8] (evenReq 0) := by simpa using hp
    subst p
    have hbind : bindArgs [0] [.intLit 8] env = some [(0, Val.int 8)] := by
      simp [bindArgs, evalArgs, bindValues, eval, envBind]
    unfold holds
    rw [eval_wrapArgs (evenReq 0) hbind]
    exact h8

theorem evalResult_ok_iff_holds (env : Env) (e : PureExpr) :
    evalResult env e = .ok ↔ holds env e :=
  (eval_three_valued_sound env e).1

/-- Removing guards whose conditions are proved true and free of faults leaves
the outcome of the call unchanged, whatever the callee does. -/
theorem guard_removal_preserves {α : Type} {env : Env} (callee : GuardOutcome α)
    {guards : List (PureExpr × Bool)} (h : Removable env guards) :
    runGuards env callee guards = runGuards env callee (allChecked guards) := by
  induction guards with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨e, removed⟩ := g
    obtain ⟨hhead, htail⟩ := h
    cases removed with
    | true =>
      have hok := hhead rfl
      have hrest := ih (htail hok)
      simpa only [runGuards, allChecked, List.map_cons, hok] using hrest
    | false =>
      cases he : evalResult env e with
      | ok =>
        have hrest := ih (htail he)
        simpa only [runGuards, allChecked, List.map_cons, he] using hrest
      | false => simp only [runGuards, allChecked, List.map_cons, he]
      | fault => simp only [runGuards, allChecked, List.map_cons, he]

/-- For a callee that returns, the premise is also necessary: a false condition
and a fault are both observable. -/
theorem guard_removal_iff_ok {α : Type} (env : Env) (e : PureExpr) (a : α) :
    runGuards env (.done a) [(e, true)] = runGuards env (.done a) [(e, false)] ↔
      evalResult env e = .ok := by
  cases he : evalResult env e <;> simp [runGuards, he]

/-- Conditions implied by the caller's assumptions can all lose their guards. -/
theorem callVC_guards_removable {env calleeEnv : Env} {assumptions : List PureExpr}
    {callee : ContractFn} {args : List PureExpr}
    (hvc : callVC assumptions callee.params args callee.requires)
    (hassume : allHold env assumptions)
    (hbind : bindArgs callee.params args env = some calleeEnv) :
    Removable calleeEnv (callee.requires.map fun e => (e, true)) := by
  have hall := callVC_sound hvc hassume calleeEnv hbind
  generalize callee.requires = reqs at hall
  induction reqs with
  | nil => trivial
  | cons e rest ih =>
    have ⟨he, hrest⟩ := (allHold_cons calleeEnv e rest).mp hall
    exact ⟨fun _ => (evalResult_ok_iff_holds calleeEnv e).mpr he, fun _ => ih hrest⟩

/-- `requires 3 / d > 0` at `d = 0`: the checked call faults, while the call
without the guard would run the callee. -/
theorem guard_removal_fault_witness {α : Type} (a : α) :
    evalResult [(0, .int 0)] (quotientReq 0) = .fault ∧
    runGuards [(0, .int 0)] (.done a) [(quotientReq 0, false)] = .fault ∧
    runGuards [(0, .int 0)] (.done a) [(quotientReq 0, true)] = .done a :=
  ⟨rfl, rfl, rfl⟩

/-- An earlier condition can justify a later one: `d != 0` before `d != 0`. -/
theorem guard_removal_uses_earlier_guards (env : Env) (p : VarId) :
    Removable env [(safeDivReq p, false), (safeDivReq p, true)] :=
  ⟨nofun, fun h => ⟨fun _ => h, fun _ => trivial⟩⟩

/-! ## Postconditions (R4) -/

theorem runGuards_done_iff (env : Env) (reqs : List PureExpr) :
    runGuards env (.done ()) (reqs.map fun e => (e, false)) = .done () ↔ allHold env reqs := by
  induction reqs with
  | nil => exact ⟨fun _ => allHold_nil env, fun _ => rfl⟩
  | cons e rest ih =>
    rw [allHold_cons, ← evalResult_ok_iff_holds]
    cases he : evalResult env e <;> simp [runGuards, he, ih]

/-- The entry was accepted exactly when the body decided the outcome. -/
theorem call_eq_runBody {env : Env} {f : EnsuredFn} (h : allHold env f.requires) :
    call env f = runBody env f.body := by
  simp [call, (runGuards_done_iff env f.requires).mpr h]

theorem call_returned_entered {env : Env} {f : EnsuredFn} {r : Layered} {post : Env}
    (h : call env f = .returned r post) : allHold env f.requires := by
  unfold call at h
  split at h
  · cases h
  · cases h
  · rename_i hg
    exact (runGuards_done_iff env f.requires).mp hg

theorem call_entered_not_rejected {env : Env} {f : EnsuredFn} (h : allHold env f.requires) :
    call env f ≠ .unmet := by
  rw [call_eq_runBody h]
  generalize f.body = exits
  induction exits with
  | nil => nofun
  | cons x rest ih =>
    unfold runBody
    split
    · unfold leave
      split
      · nofun
      · split
        · nofun
        · split <;> nofun
    · exact ih
    · nofun

private theorem exitVCFrom_sound {reqs : List PureExpr} {posts : List Post} {env : Env}
    (hreq : allHold env reqs) {exits : List Exit} {passed : List PureExpr}
    (hvc : exitVCFrom reqs posts passed exits)
    (hpassed : ∀ g ∈ passed, evalResult env g = .false) {r : Layered} {post : Env}
    (hrun : runBody env exits = .returned r post) : postsHold post r posts := by
  induction exits generalizing passed with
  | nil => cases hrun
  | cons x rest ih =>
    obtain ⟨hx, hrest⟩ := hvc
    unfold runBody at hrun
    split at hrun
    · rename_i hg
      exact hx env hreq hpassed hg r post hrun
    · rename_i hg
      refine ih hrest (fun g hmem => ?_) hrun
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact hg
      · exact hpassed g hmem
    · cases hrun

/-- When the obligations of all reachable exits are proved, every normal return
satisfies `ensures` in the state after rollback. -/
theorem exitVC_sound {f : EnsuredFn} (hvc : exitVC f) {env : Env} {r : Layered} {post : Env}
    (h : call env f = .returned r post) : postsHold post r f.posts := by
  have hreq := call_returned_entered h
  rw [call_eq_runBody hreq] at h
  exact exitVCFrom_sound hreq hvc (fun _ hg => nomatch hg) h

/-- Everything the caller learns after a call is true in the state after it. -/
theorem learned_sound {f : EnsuredFn} (hvc : exitVC f) {env : Env} {r : Layered}
    (hsees : observed (call env f) = some r) :
    postsHold (stateAfter env (call env f)) r f.posts := by
  cases hc : call env f with
  | fault => rw [hc] at hsees; cases hsees
  | unmet => rw [hc] at hsees; cases hsees
  | returned r' post =>
    rw [hc] at hsees
    cases hsees
    exact exitVC_sound hvc hc

/-- Execution does not depend on the clauses at all. -/
theorem erasure_preserves_call (env : Env) (f : EnsuredFn) :
    call env (eraseEnsures f) = call env f := rfl

private theorem postsCheck_of_hold {env : Env} {r : Layered} {posts : List Post}
    (h : postsHold env r posts) : postsCheck env r posts = true := by
  induction posts with
  | nil => rfl
  | cons p rest ih =>
    simp only [postsCheck, h p (List.mem_cons_self ..)]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Erasing proved clauses loses nothing: tests at the return would all pass. -/
theorem erasure_equals_checked {f : EnsuredFn} (hvc : exitVC f) (env : Env) :
    callChecked env f = call env (eraseEnsures f) := by
  rw [erasure_preserves_call]
  unfold callChecked
  cases hc : call env f with
  | unmet => rfl
  | fault => rfl
  | returned r post => simp [postsCheck_of_hold (exitVC_sound hvc hc)]

theorem eval_congr_reads {env env' : Env} {e : PureExpr}
    (h : ∀ x ∈ exprReads e, envLookup env x = envLookup env' x) : eval env e = eval env' e := by
  induction e generalizing env env' with
  | intLit _ => rfl
  | boolLit _ => rfl
  | var x => exact h x (List.mem_cons_self ..)
  | neg e ih => simp only [eval, ih h]
  | neg64 e ih => simp only [eval, ih h]
  | not e ih => simp only [eval, ih h]
  | binOp op l r ihl ihr =>
    simp only [eval, ihl fun x hx => h x (List.mem_append_left _ hx),
      ihr fun x hx => h x (List.mem_append_right _ hx)]
  | ite c t e ihc iht ihe =>
    simp only [eval, ihc fun x hx => h x (List.mem_append_left _ hx),
      iht fun x hx => h x (List.mem_append_right _ (List.mem_append_left _ hx)),
      ihe fun x hx => h x (List.mem_append_right _ (List.mem_append_right _ hx))]
  | letIn y rhs body ihr ihb =>
    simp only [eval, ihr fun x hx => h x (List.mem_append_left _ hx)]
    congr 1
    funext v
    refine ihb fun x hx => ?_
    by_cases hxy : x = y
    · subst hxy
      rw [envLookup_bind_same, envLookup_bind_same]
    · rw [envLookup_bind_ne _ _ hxy, envLookup_bind_ne _ _ hxy]
      exact h x (List.mem_append_right _ hx)

private theorem envBind_congr_at {env env' : Env} {x y : VarId} (v : Val)
    (h : envLookup env y = envLookup env' y) :
    envLookup (envBind env x v) y = envLookup (envBind env' x v) y := by
  by_cases heq : y = x
  · subst y
    rw [envLookup_bind_same, envLookup_bind_same]
  · rw [envLookup_bind_ne _ _ heq, envLookup_bind_ne _ _ heq, h]

private theorem bindFaultFields_congr {env env' : Env} {e : PureExpr} (fields : List Val)
    (bindings : List (Nat × VarId))
    (he : ∀ x ∈ exprReads e, envLookup env x = envLookup env' x) :
    (bindFaultFields fields env bindings).map (evalResult · e) =
      (bindFaultFields fields env' bindings).map (evalResult · e) := by
  induction bindings generalizing env env' with
  | nil => simp [bindFaultFields, evalResult, eval_congr_reads he]
  | cons bind rest ih =>
    obtain ⟨idx, x⟩ := bind
    cases hv : valAt? fields idx with
    | none => simp [bindFaultFields, hv]
    | some v =>
      simpa [bindFaultFields, hv] using
        ih (fun y hy => envBind_congr_at v (he y hy))

theorem postResult_congr_reads {env env' : Env} (r : Layered) {p : Post}
    (h : ∀ x ∈ postReads p, envLookup env x = envLookup env' x) :
    postResult env r p = postResult env' r p := by
  induction p with
  | nil => rfl
  | cons arm rest ih =>
    obtain ⟨pat, e⟩ := arm
    have hrest := ih fun x hx => h x (List.mem_append_right _ hx)
    have he := fun x hx => h x (List.mem_append_left _ hx)
    have hsame : evalResult env e = evalResult env' e := by
      simp only [evalResult, eval_congr_reads he]
    cases pat with
    | any => exact hsame
    | absent => cases r <;> first | exact hsame | exact hrest
    | anyFault => cases r <;> first | exact hsame | exact hrest
    | unit => cases r <;> first | exact hrest | (rename_i inner; cases inner <;> first | exact hsame | exact hrest)
    | fault tag bindings =>
      cases r <;> try exact hrest
      rename_i actual fields
      simp only [postResult, armEnv]
      by_cases ht : actual = tag
      · have hdec : decide (actual = tag) = true := decide_eq_true ht
        have hc := bindFaultFields_congr fields bindings he
        cases h1 : bindFaultFields fields env bindings <;>
          cases h2 : bindFaultFields fields env' bindings <;>
          simp_all only [hdec, ite_true, Option.map_none, Option.map_some,
            Option.some.injEq, reduceCtorEq]
      · have hdec : decide (actual = tag) = false := decide_eq_false ht
        simpa [hdec] using hrest
    | typed n x =>
      cases hp : peel n r with
      | none => simpa only [postResult, armEnv, hp, Option.map_none] using hrest
      | some inner =>
        cases inner with
        | empty | present _ | fault _ _ | unit =>
          simpa only [postResult, armEnv, hp, Option.map_some] using hsame
        | val v =>
          have hbound : eval (envBind env x v) e = eval (envBind env' x v) e :=
            eval_congr_reads fun y hy => by
              by_cases hxy : y = x
              · subst hxy
                rw [envLookup_bind_same, envLookup_bind_same]
              · rw [envLookup_bind_ne _ _ hxy, envLookup_bind_ne _ _ hxy]
                exact he y hy
          simp only [postResult, armEnv, hp, Option.map_some, evalResult, hbound]

private theorem version_le_trace (x : VarId) (writes : List (VarId × Val)) (s : Store) :
    s.version x ≤ (s.trace writes).version x := by
  induction writes generalizing s with
  | nil => exact Nat.le_refl _
  | cons w rest ih =>
    obtain ⟨y, v⟩ := w
    refine Nat.le_trans ?_ (ih (s.write y v))
    change s.version x ≤ if x = y then s.version x + 1 else s.version x
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

private theorem same_version_same_value {x : VarId} {writes : List (VarId × Val)} {s : Store}
    (h : (s.trace writes).version x = s.version x) :
    envLookup s.vals x = envLookup (s.trace writes).vals x := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨y, v⟩ := w
    have hle := version_le_trace x rest (s.write y v)
    by_cases hxy : x = y
    · subst hxy
      have hlt : s.version x + 1 ≤ s.version x := by
        simpa [Store.trace, Store.write, h] using (h ▸ hle : (s.write x v).version x ≤ s.version x)
      exact absurd hlt (Nat.not_succ_le_self _)
    · have hsame : (s.write y v).version x = s.version x := by simp [Store.write, hxy]
      have hlook : envLookup (s.write y v).vals x = envLookup s.vals x :=
        envLookup_bind_ne _ _ hxy
      rw [← hlook]
      exact ih (by rw [hsame]; exact h)

private theorem usable_import_iff {s t : Store} {r : Layered} {p : Post} :
    (importFact s r p).usable t = true ↔ ∀ x ∈ postReads p, t.version x = s.version x := by
  simp [importFact, Fact.usable]

/-- A learned fact stays true for as long as it is used. -/
theorem usable_fact_holds {s : Store} {r : Layered} {p : Post} {writes : List (VarId × Val)}
    (hfact : postResult s.vals r p = .ok)
    (husable : (importFact s r p).usable (s.trace writes) = true) :
    postResult (s.trace writes).vals r p = .ok := by
  rw [← hfact]
  exact (postResult_congr_reads r fun x hx =>
    same_version_same_value (usable_import_iff.mp husable x hx)).symm

/-- A write to a place the clause reads ends the fact, whatever came before it. -/
theorem write_invalidates_fact (s : Store) (r : Layered) {p : Post} {x : VarId} (v : Val)
    (writes : List (VarId × Val)) (hx : x ∈ postReads p) :
    (importFact s r p).usable ((s.trace writes).write x v) = false := by
  cases hu : (importFact s r p).usable ((s.trace writes).write x v) with
  | false => rfl
  | true =>
    have hsame := usable_import_iff.mp hu x hx
    have hle := version_le_trace x writes s
    have hlt : (s.trace writes).version x + 1 ≤ (s.trace writes).version x := by
      have : (s.trace writes).version x + 1 = s.version x := by
        simpa [Store.write] using hsame
      rw [this]
      exact hle
    exact absurd hlt (Nat.not_succ_le_self _)

/-- A write to another place keeps the fact. -/
theorem unrelated_write_keeps_fact {s t : Store} {r : Layered} {p : Post} {x : VarId} (v : Val)
    (hx : x ∉ postReads p) (h : (importFact s r p).usable t = true) :
    (importFact s r p).usable (t.write x v) = true := by
  refine usable_import_iff.mpr fun y hy => ?_
  have hne : y ≠ x := fun heq => hx (heq ▸ hy)
  simpa [Store.write, hne] using usable_import_iff.mp h y hy

/-- The invalidated fact can be false: `n == 7` is learned, then `n` becomes `0`. -/
theorem stale_fact_witness :
    let s : Store := ⟨[(0, .int 7)], fun _ => 0⟩
    let p : Post := [(.any, placeIs 0 7)]
    postResult s.vals .empty p = .ok ∧ (importFact s .empty p).usable s = true ∧
      postResult (s.write 0 (.int 0)).vals .empty p = .false ∧
      (importFact s .empty p).usable (s.write 0 (.int 0)) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem guardedFn_exitVC : exitVC guardedFn := by
  refine ⟨?_, ?_, trivial⟩
  · intro env _ _ hguard r post hleave p hp
    cases List.mem_singleton.mp hp
    cases hd : envLookup env 1 with
    | none => simp [evalResult, eval, evalBin, hd] at hguard
    | some v =>
      simp only [leave, runWrites, evalLayered, eval, hd, Option.map_some, rolledBack,
        CallOutcome.returned.injEq] at hleave
      obtain ⟨rfl, rfl⟩ := hleave
      simpa [postResult, armEnv, peel, evalResult, eval, evalBin, envLookup_bind_same, hd]
        using hguard
  · intro env _ hpassed _ r post hleave p hp
    cases List.mem_singleton.mp hp
    simp only [leave, runWrites, evalLayered, rolledBack, CallOutcome.returned.injEq] at hleave
    obtain ⟨rfl, rfl⟩ := hleave
    have hfalse := hpassed _ (List.mem_singleton.mpr rfl)
    cases hd : envLookup env 1 with
    | none => simp [evalResult, eval, evalBin, hd] at hfalse
    | some v =>
      cases v with
      | bool b => simp [evalResult, eval, evalBin, valEq, hd] at hfalse
      | int d =>
        have hne : d ≠ 0 := fun h => by
          simp [evalResult, eval, evalBin, valEq, hd, h] at hfalse
        simp [postResult, armEnv, peel, evalResult, safeDivReq, eval, evalBin, valEq, hd, hne]

/-- `R1020`: with `k = 0` and `d = 0` the proved clause says `d != 0` about a
body that never runs: the call is `unmet` and the caller sees no result. With
`k = 1` the absence returned by the body is explained by the clause. -/
theorem rejected_entry_witness :
    let bad : Env := [(0, .int 0), (1, .int 0)]
    let good : Env := [(0, .int 1), (1, .int 5)]
    exitVC guardedFn ∧ call bad guardedFn = .unmet ∧
      observed (call bad guardedFn) = none ∧
      stateAfter bad (call bad guardedFn) = bad ∧
      call good guardedFn = .returned .empty good ∧
      postsHold good .empty guardedFn.posts := by
  refine ⟨guardedFn_exitVC, rfl, rfl, rfl, rfl, fun p hp => ?_⟩
  cases List.mem_singleton.mp hp
  rfl

/-- `Present(Empty)` of `~(~T)` belongs to the arm `w as ~T`. A true arm `~` does not
save a false arm `w as ~T`, and a true arm `w as ~T` needs nothing from `~`. -/
theorem present_empty_witness (env : Env) (yes no : PureExpr)
    (hyes : evalResult env yes = .ok) (hno : evalResult env no = .false) :
    postResult env (.present .empty) [(.typed 2 0, yes), (.typed 1 1, no), (.absent, yes)] =
        .false ∧
      postResult env (.present .empty) [(.typed 2 0, no), (.typed 1 1, yes), (.absent, no)] =
        .ok ∧
      postResult env .empty [(.typed 2 0, no), (.typed 1 1, no), (.absent, yes)] = .ok :=
  ⟨hno, hyes, hyes⟩

/-- A clause about the state before `~{ n = 1; }` is refused: `n == 7` holds when the
absence appears, and is false once the rollback has run. -/
theorem rollback_refutes_earlier_fact :
    let env : Env := [(0, .int 0), (1, .bool false), (2, .int 5)]
    runWrites env [(0, .intLit 7)] = some (envBind env 0 (.int 7)) ∧
      evalResult (envBind env 0 (.int 7)) (placeIs 0 7) = .ok ∧
      ¬ exitVC (undoFn [[(.any, placeIs 0 7)]]) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have hall := exitVC_sound h (env := [(0, .int 0), (1, .bool false), (2, .int 5)]) rfl
  exact nomatch hall _ (List.mem_singleton.mpr rfl)

/-- The clause that tells the two exits apart is proved for every entry. -/
theorem rollback_exits_told_apart :
    exitVC (undoFn [[(.typed 1 3, placeIs 0 7), (.absent, placeIs 0 1)]]) := by
  refine ⟨?_, ?_, trivial⟩
  · intro env _ _ _ r post hleave p hp
    cases List.mem_singleton.mp hp
    cases hk : envLookup env 2 with
    | none =>
      simp [leave, runWrites, evalLayered, eval, envBind, envLookup, hk] at hleave
    | some v =>
      simp only [leave, runWrites, evalLayered, eval, envBind, envLookup, hk, Option.bind_some,
        rolledBack] at hleave
      cases hleave
      rfl
  · intro env _ _ _ r post hleave p hp
    cases List.mem_singleton.mp hp
    cases hleave
    rfl

/-- What a clause can read from the operational rollback model: the length of list
`0` and whether key `4` is in map `0`. -/
private def seenIn (s : Formal.Rollback.Store) : Env :=
  [(0, .int (s.lists 0).length), (1, .bool (s.maps 0 4).isSome)]

/-- `push~` and `put~` of the rollback model: `xs.len() > 0` and `4 within m` hold when
the body returns a value, and are false after an absence undoes the change. -/
theorem reversible_change_witness :
    let after := fun aborted => seenIn (Formal.Rollback.runRollback Formal.Rollback.emptyStore
      [.push 0 5, .put 0 4 5] aborted)
    let filled : PureExpr := .binOp .gt (.var 0) (.intLit 0)
    evalResult (after false) filled = .ok ∧ evalResult (after false) (.var 1) = .ok ∧
      evalResult (after true) filled = .false ∧ evalResult (after true) (.var 1) = .false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem post_named_fault_binds_payload (env : Env) (tag : Nat) (v : Int) :
    postResult env (.fault tag [.int v]) [(.fault tag [(0, 9)], placeIs 9 v)] = .ok := by
  simp [postResult, armEnv, bindFaultFields, valAt?, placeIs, evalResult, eval, envBind,
    envLookup, evalBin, valEq]

end Formal.Proofs.UserContracts
