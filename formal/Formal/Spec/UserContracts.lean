/-! A pure contract fragment and the verification condition for a function call. -/

set_option backward.match.sparseCases false

namespace Formal.UserContracts

inductive Val where
  | int (n : Int)
  | bool (b : Bool)

abbrev VarId := Nat
abbrev Env := List (VarId × Val)

def envLookup : Env → VarId → Option Val
  | [], _ => none
  | (y, v) :: rest, x => if x = y then some v else envLookup rest x

def envBind (env : Env) (x : VarId) (v : Val) : Env := (x, v) :: env

inductive BinOp where
  | add | sub | mul | eq | ne | lt | le | gt | ge | and | or
  | tdiv | tmod | add64 | sub64 | mul64 | tdiv64 | tmod64

inductive PureExpr where
  | intLit (n : Int)
  | boolLit (b : Bool)
  | var (x : VarId)
  | neg (e : PureExpr)
  | neg64 (e : PureExpr)
  | not (e : PureExpr)
  | binOp (op : BinOp) (l r : PureExpr)
  | ite (cond thn els : PureExpr)
  | letIn (x : VarId) (rhs body : PureExpr)

def asInt (v : Option Val) : Option Int := v.bind fun
  | .int n => some n
  | .bool _ => none

def asBool (v : Option Val) : Option Bool := v.bind fun
  | .int _ => none
  | .bool b => some b

def evalIntBin (f : Int → Int → Val) (l r : Option Val) : Option Val :=
  (asInt l).bind fun a => (asInt r).map (f a)

def evalIntBinOpt (f : Int → Int → Option Int) (l r : Option Val) : Option Val :=
  (asInt l).bind fun a => (asInt r).bind fun b => (f a b).map Val.int

/-- Signed 64-bit integer bounds used by the language's `int` type. -/
def i64Min : Int := -9223372036854775808
def i64Max : Int := 9223372036854775807

def inI64 (n : Int) : Prop := i64Min ≤ n ∧ n ≤ i64Max

def inI64Bool (n : Int) : Bool := decide (i64Min ≤ n) && decide (n ≤ i64Max)

def intTdivOpt (a b : Int) : Option Int :=
  if b = 0 then none else some (Int.tdiv a b)

def intTmodOpt (a b : Int) : Option Int :=
  if b = 0 then none else some (Int.tmod a b)

def i64CheckedAdd (a b : Int) : Option Int :=
  let r := a + b
  if inI64Bool r then some r else none

def i64CheckedSub (a b : Int) : Option Int :=
  let r := a - b
  if inI64Bool r then some r else none

def i64CheckedMul (a b : Int) : Option Int :=
  let r := a * b
  if inI64Bool r then some r else none

def i64CheckedNeg (a : Int) : Option Int :=
  let r := -a
  if inI64Bool r then some r else none

def i64CheckedDiv (a b : Int) : Option Int :=
  if b = 0 then none
  else if a = i64Min ∧ b = -1 then none
  else
    let r := Int.tdiv a b
    if inI64Bool r then some r else none

def i64CheckedMod (a b : Int) : Option Int :=
  if b = 0 then none
  else if a = i64Min ∧ b = -1 then some 0
  else
    let r := Int.tmod a b
    if inI64Bool r then some r else none

def valEq : Val → Val → Option Bool
  | .int l, .int r => some (decide (l = r))
  | .int _, .bool _ => none
  | .bool _, .int _ => none
  | .bool l, .bool r => some (decide (l = r))

def evalBin (op : BinOp) (l : Option Val) (r : Unit → Option Val) : Option Val :=
  match op with
  | .and => (asBool l).bind fun b => if b then (asBool (r ())).map Val.bool else some (.bool false)
  | .or => (asBool l).bind fun b => if b then some (.bool true) else (asBool (r ())).map Val.bool
  | .add => evalIntBin (fun a b => .int (a + b)) l (r ())
  | .sub => evalIntBin (fun a b => .int (a - b)) l (r ())
  | .mul => evalIntBin (fun a b => .int (a * b)) l (r ())
  | .lt => evalIntBin (fun a b => .bool (decide (a < b))) l (r ())
  | .le => evalIntBin (fun a b => .bool (decide (a ≤ b))) l (r ())
  | .gt => evalIntBin (fun a b => .bool (decide (b < a))) l (r ())
  | .ge => evalIntBin (fun a b => .bool (decide (b ≤ a))) l (r ())
  | .eq => l.bind fun a => (r ()).bind fun b => (valEq a b).map Val.bool
  | .ne => l.bind fun a => (r ()).bind fun b => (valEq a b).map fun same => .bool (!same)
  | .tdiv => evalIntBinOpt intTdivOpt l (r ())
  | .tmod => evalIntBinOpt intTmodOpt l (r ())
  | .add64 => evalIntBinOpt i64CheckedAdd l (r ())
  | .sub64 => evalIntBinOpt i64CheckedSub l (r ())
  | .mul64 => evalIntBinOpt i64CheckedMul l (r ())
  | .tdiv64 => evalIntBinOpt i64CheckedDiv l (r ())
  | .tmod64 => evalIntBinOpt i64CheckedMod l (r ())

/-- Integer arithmetic uses Lean's mathematical integers. Ill-typed or unbound
expressions evaluate to `none`. Boolean connectives and conditionals short-circuit. -/
def eval (env : Env) : PureExpr → Option Val
  | .intLit n => some (.int n)
  | .boolLit b => some (.bool b)
  | .var x => envLookup env x
  | .neg e => (asInt (eval env e)).map fun n => .int (-n)
  | .neg64 e => (asInt (eval env e)).bind fun n => (i64CheckedNeg n).map Val.int
  | .not e => (asBool (eval env e)).map fun b => .bool (!b)
  | .binOp op l r => evalBin op (eval env l) (fun _ => eval env r)
  | .ite cond thn els => (asBool (eval env cond)).bind fun b =>
      if b then eval env thn else eval env els
  | .letIn x rhs body => (eval env rhs).bind fun v => eval (envBind env x v) body
termination_by structural e => e

/-- Three-valued outcome of a boolean contract predicate:
- `ok`: evaluated to `true` (`holds`),
- `false`: evaluated to `false` (`R1020 ContractUnmet`),
- `fault`: evaluation failed (`none`, covering arithmetic traps `R1001`/`R1002`
  as well as ill-typed or unbound terms in the untyped `eval` model) or did not
  produce a boolean. -/
inductive EvalResult where
  | ok
  | false
  | fault

def evalResult (env : Env) (e : PureExpr) : EvalResult :=
  match eval env e with
  | some (.bool true) => .ok
  | some (.bool false) => .false
  | some (.int _) | none => .fault

def holds (env : Env) (e : PureExpr) : Prop := eval env e = some (.bool true)

def allHold (env : Env) (ps : List PureExpr) : Prop := ∀ p ∈ ps, holds env p

/-- What a call with entry conditions gives: the callee's own outcome, a stop of
the program with `R1020 ContractUnmet`, or a fault raised while evaluating a
condition. -/
inductive GuardOutcome (α : Type) where
  | done (a : α)
  | unmet
  | fault

/-- Evaluates conditions in order before the callee. A condition paired with `true`
has its guard removed: it can neither reject the call nor fault. -/
def runGuards {α : Type} (env : Env) (callee : GuardOutcome α) :
    List (PureExpr × Bool) → GuardOutcome α
  | [] => callee
  | (_, true) :: rest => runGuards env callee rest
  | (e, false) :: rest =>
      match evalResult env e with
      | .ok => runGuards env callee rest
      | .false => .unmet
      | .fault => .fault
termination_by structural guards => guards

/-- Removing a guard requires its condition to evaluate to `true` without a fault.
The proof may use the earlier conditions, since a later one runs only after they hold. -/
def Removable (env : Env) : List (PureExpr × Bool) → Prop
  | [] => True
  | (e, removed) :: rest =>
      (removed = true → evalResult env e = .ok) ∧
        (evalResult env e = .ok → Removable env rest)
termination_by structural guards => guards

/-- The same conditions with every guard in place. -/
def allChecked (guards : List (PureExpr × Bool)) : List (PureExpr × Bool) :=
  guards.map fun g => (g.1, false)

/-- `3 / d > 0`, a condition that faults at `d = 0`. -/
def quotientReq (divisorParam : VarId) : PureExpr :=
  .binOp .gt (.binOp .tdiv64 (.intLit 3) (.var divisorParam)) (.intLit 0)

structure ContractFn where
  params : List VarId
  requires : List PureExpr

/-- An exclusive upper bound on variable and binder identifiers in the expression. -/
def exprBound : PureExpr → Nat
  | .intLit _ | .boolLit _ => 0
  | .var x => x + 1
  | .neg e | .not e => exprBound e
  | .neg64 e => exprBound e
  | .binOp _ l r => max (exprBound l) (exprBound r)
  | .ite c t e => max (exprBound c) (max (exprBound t) (exprBound e))
  | .letIn x rhs body => max (x + 1) (max (exprBound rhs) (exprBound body))

def substUnder (x : VarId) (argBound next : Nat) (resolve : VarId → PureExpr) :
    PureExpr → PureExpr
  | .intLit n => .intLit n
  | .boolLit b => .boolLit b
  | .var y => resolve y
  | .neg e => .neg (substUnder x argBound next resolve e)
  | .neg64 e => .neg64 (substUnder x argBound next resolve e)
  | .not e => .not (substUnder x argBound next resolve e)
  | .binOp op l r =>
      .binOp op (substUnder x argBound next resolve l) (substUnder x argBound next resolve r)
  | .ite c t e =>
      .ite (substUnder x argBound next resolve c) (substUnder x argBound next resolve t)
        (substUnder x argBound next resolve e)
  | .letIn y rhs body =>
      let binder := if y ≠ x ∧ y < argBound then next else y
      .letIn binder (substUnder x argBound next resolve rhs)
        (substUnder x argBound (next + 1) (fun z => if z = y then .var binder else resolve z) body)
termination_by structural e => e

/-- Substitute only free occurrences of `x`. A binder that could capture a
name in `arg` is renamed to a fresh identifier. -/
def substOne (x : VarId) (arg e : PureExpr) : PureExpr :=
  substUnder x (exprBound arg) (max (x + 1) (max (exprBound arg) (exprBound e)))
    (fun y => if y = x then arg else .var y) e

def evalArgs (env : Env) : List PureExpr → Option (List Val)
  | [] => some []
  | arg :: args => do
      let v ← eval env arg
      let vs ← evalArgs env args
      pure (v :: vs)

def bindValues : List VarId → List Val → Option Env
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | p :: ps, v :: vs => (bindValues ps vs).map fun env => envBind env p v

/-- All arguments use the caller's unchanged environment. The callee starts
with just its parameters. If an identifier occurs twice, its first entry wins. -/
def bindArgs (params : List VarId) (args : List PureExpr) (env : Env) : Option Env :=
  (evalArgs env args).bind (bindValues params)

def CallObligation (env : Env) (callerAssumptions : List PureExpr)
    (callee : ContractFn) (args : List PureExpr) : Prop :=
  allHold env callerAssumptions →
    ∀ calleeEnv, bindArgs callee.params args env = some calleeEnv → allHold calleeEnv callee.requires

/-- A type mismatch that always evaluates to `none`. -/
def evalFailure : PureExpr := .neg (.boolLit false)

/-- A free reference outside the callee's scope must fail even when the
caller happens to have a binding with that identifier. -/
def closeScope (scope : List VarId) : PureExpr → PureExpr
  | .intLit n => .intLit n
  | .boolLit b => .boolLit b
  | .var x => if scope.any (fun y => decide (x = y)) then .var x else evalFailure
  | .neg e => .neg (closeScope scope e)
  | .neg64 e => .neg64 (closeScope scope e)
  | .not e => .not (closeScope scope e)
  | .binOp op l r => .binOp op (closeScope scope l) (closeScope scope r)
  | .ite c t e => .ite (closeScope scope c) (closeScope scope t) (closeScope scope e)
  | .letIn x rhs body => .letIn x (closeScope scope rhs) (closeScope (x :: scope) body)
termination_by structural e => e

def argsBound : List PureExpr → Nat
  | [] => 0
  | arg :: args => max (exprBound arg) (argsBound args)

def paramsBound : List VarId → Nat
  | [] => 0
  | p :: ps => max (p + 1) (paramsBound ps)

def stageArgs (next : Nat) (args : List PureExpr) (body : PureExpr) : PureExpr :=
  match args with
  | [] => body
  | arg :: rest => .letIn next arg (stageArgs (next + 1) rest body)

def stageValues (next : Nat) (vs : List Val) (env : Env) : Env :=
  match vs with
  | [] => env
  | v :: rest => stageValues (next + 1) rest (envBind env next v)

/-- Read the temporary slots in reverse binding order so the first parameter
entry takes precedence, as in `bindValues`. -/
def bindSlots (next : Nat) (params : List VarId) (body : PureExpr) : PureExpr :=
  match params with
  | [] => body
  | p :: ps => bindSlots (next + 1) ps (.letIn p (.var next) body)

/-- Stage every argument before introducing any parameter name. Temporary
identifiers are above all argument identifiers and all parameter names. -/
def wrapArgs (params : List VarId) (args : List PureExpr) (body : PureExpr) : PureExpr :=
  if params.length = args.length then
    let next := max (argsBound args) (paramsBound params)
    stageArgs next args (bindSlots next params (closeScope params body))
  else evalFailure

def callVC (callerAssumptions : List PureExpr) (params : List VarId)
    (args calleeReqs : List PureExpr) : Prop :=
  ∀ env, allHold env callerAssumptions →
    (∃ calleeEnv, bindArgs params args env = some calleeEnv) →
    allHold env (calleeReqs.map (wrapArgs params args))

def safeDivReq (divisorParam : VarId) : PureExpr := .binOp .ne (.var divisorParam) (.intLit 0)

/-- The precondition `n % 2 == 0` on the checked 64-bit remainder. -/
def evenReq (param : VarId) : PureExpr :=
  .binOp .eq (.binOp .tmod64 (.var param) (.intLit 2)) (.intLit 0)

/-! ## Postconditions (R4)

An environment holds the scalars the clauses read from the places the callee and
the caller share: a field, the length of a list, or whether a key is in a map.
`eval_wrapArgs` relates parameters passed by value to the arguments. -/

/-- A result with its layers of emptiness. A plain `T` is `val`, `~T` is `empty` or
`present (val v)`, and `~(~T)` also has `present empty`. -/
inductive Layered where
  | val (v : Val)
  | unit
  | empty
  | fault (tag : Nat) (fields : List Val)
  | present (inner : Layered)

/-- Patterns of `match out`: `x as T` under `layers` present layers, `~`, and `_`. -/
inductive Pat where
  | typed (layers : Nat) (x : VarId)
  | unit
  | absent
  | fault (tag : Nat) (bindings : List (Nat × VarId))
  | anyFault
  | any

/-- One `ensures` clause: the first arm that takes the result gives the answer.
A clause without `match` is the arm `typed 0 out`. -/
abbrev Post := List (Pat × PureExpr)

def peel : Nat → Layered → Option Layered
  | 0, r => some r
  | n + 1, .present r => peel n r
  | _ + 1, .val _ => none
  | _ + 1, .unit => none
  | _ + 1, .empty => none
  | _ + 1, .fault _ _ => none

def valAt? : List Val → Nat → Option Val
  | [], _ => none
  | v :: _, 0 => some v
  | _ :: vs, n + 1 => valAt? vs n

def bindFaultFields (fields : List Val) (env : Env) : List (Nat × VarId) → Option Env
  | [] => some env
  | (idx, x) :: rest => do
    let v ← valAt? fields idx
    bindFaultFields fields (envBind env x v) rest

/-- The environment of an arm, if the arm takes the result. Only a scalar gives the
name of the arm a value. -/
def armEnv (env : Env) (r : Layered) : Pat → Option Env
  | .any => some env
  | .absent => match r with
      | .empty => some env
      | .val _ | .unit | .fault _ _ | .present _ => none
  | .unit => match r with
      | .present inner => match inner with
          | .unit => some env
          | .val _ | .empty | .fault _ _ | .present _ => none
      | .val _ | .unit | .empty | .fault _ _ => none
  | .anyFault => match r with
      | .empty | .fault _ _ => some env
      | .val _ | .unit | .present _ => none
  | .fault tag binds => match r with
      | .fault actual fields =>
          if decide (actual = tag) then bindFaultFields fields env binds else none
      | .val _ | .unit | .empty | .present _ => none
  | .typed n x => (peel n r).map fun
      | .val v => envBind env x v
      | .unit | .empty | .fault _ _ | .present _ => env

def postResult (env : Env) (r : Layered) : Post → EvalResult
  | [] => .fault
  | (p, e) :: rest => match armEnv env r p with
      | some inner => evalResult inner e
      | none => postResult env r rest
termination_by structural post => post

def postsHold (env : Env) (r : Layered) (posts : List Post) : Prop :=
  ∀ p ∈ posts, postResult env r p = .ok

/-- What a body gives at an exit. -/
inductive ResultExpr where
  | val (e : PureExpr)
  | unit
  | empty
  | fault (tag : Nat) (fields : List PureExpr)
  | present (inner : ResultExpr)

def evalLayered (env : Env) : ResultExpr → Option Layered
  | .val e => (eval env e).map .val
  | .unit => some .unit
  | .empty => some .empty
  | .fault tag fields => (fields.mapM (eval env)).map (.fault tag)
  | .present r => (evalLayered env r).map .present

/-- Writes in order. Each value is read from the state left by the earlier ones. -/
def runWrites (env : Env) : List (VarId × PureExpr) → Option Env
  | [] => some env
  | (x, e) :: rest => (eval env e).bind fun v => runWrites (envBind env x v) rest
termination_by structural writes => writes

/-- One way out of a body: the condition on the path to it, the writes on the way,
the rollbacks armed there with the latest first, and the result. -/
structure Exit where
  guard : PureExpr
  writes : List (VarId × PureExpr)
  undo : List (VarId × PureExpr)
  result : ResultExpr

/-- What a call gives. `unmet` stops the program with `R1020 ContractUnmet`:
the body did not start and the caller observes no result. -/
inductive CallOutcome where
  | unmet
  | fault
  | returned (r : Layered) (post : Env)

/-- The armed rollbacks run when the outer layer returns a failure. -/
def rolledBack (undo : List (VarId × PureExpr)) (r : Layered) (env : Env) : Option Env :=
  match r with
  | .empty | .fault .. => runWrites env undo
  | .val _ | .unit | .present _ => some env

def leave (env : Env) (x : Exit) : CallOutcome :=
  match runWrites env x.writes with
  | none => .fault
  | some env => match evalLayered env x.result with
      | none => .fault
      | some r => match rolledBack x.undo r env with
          | none => .fault
          | some env => .returned r env

/-- A body leaves by the first exit whose condition holds. -/
def runBody (env : Env) : List Exit → CallOutcome
  | [] => .fault
  | x :: rest => match evalResult env x.guard with
      | .ok => leave env x
      | .false => runBody env rest
      | .fault => .fault
termination_by structural exits => exits

structure EnsuredFn where
  requires : List PureExpr
  body : List Exit
  posts : List Post

def call (env : Env) (f : EnsuredFn) : CallOutcome :=
  match runGuards env (.done ()) (f.requires.map fun e => (e, false)) with
  | .unmet => .unmet
  | .fault => .fault
  | .done () => runBody env f.body

/-- What must be proved at one exit: the clauses hold in the state after rollback,
whenever the entry conditions hold and no earlier exit was taken. -/
def ExitObligation (reqs passed : List PureExpr) (posts : List Post) (x : Exit) : Prop :=
  ∀ env, allHold env reqs → (∀ g ∈ passed, evalResult env g = .false) →
    evalResult env x.guard = .ok →
      ∀ r post, leave env x = .returned r post → postsHold post r posts

/-- The obligations of every exit that can be reached. -/
def exitVCFrom (reqs : List PureExpr) (posts : List Post) :
    List PureExpr → List Exit → Prop
  | _, [] => True
  | passed, x :: rest => ExitObligation reqs passed posts x ∧
      exitVCFrom reqs posts (x.guard :: passed) rest
termination_by structural _ exits => exits

def exitVC (f : EnsuredFn) : Prop := exitVCFrom f.requires f.posts [] f.body

/-- The result as the caller sees it: `unmet` and `fault` stop the program. -/
def observed : CallOutcome → Option Layered
  | .unmet => none
  | .fault => none
  | .returned r _ => some r

/-- The state after the call. `unmet` and `fault` change nothing. -/
def stateAfter (env : Env) : CallOutcome → Env
  | .unmet | .fault => env
  | .returned _ post => post

/-- The same function without its clauses. -/
def eraseEnsures (f : EnsuredFn) : EnsuredFn := { f with posts := [] }

def postsCheck (env : Env) (r : Layered) : List Post → Bool
  | [] => true
  | p :: rest => match postResult env r p with
      | .ok => postsCheck env r rest
      | .false | .fault => false
termination_by structural posts => posts

/-- A call that would test every clause when the body returns. -/
def callChecked (env : Env) (f : EnsuredFn) : CallOutcome :=
  match call env f with
  | .returned r post => if postsCheck post r f.posts then .returned r post else .fault
  | .unmet => .unmet
  | .fault => .fault

/-- The state of a caller with a version for every place. -/
structure Store where
  vals : Env
  version : VarId → Nat

def Store.write (s : Store) (x : VarId) (v : Val) : Store :=
  ⟨envBind s.vals x v, fun y => if y = x then s.version y + 1 else s.version y⟩

def Store.trace (s : Store) : List (VarId × Val) → Store
  | [] => s
  | (x, v) :: rest => (s.write x v).trace rest
termination_by structural writes => writes

/-- Every identifier in an expression, binders included. -/
def exprReads : PureExpr → List VarId
  | .intLit _ | .boolLit _ => []
  | .var x => [x]
  | .neg e | .neg64 e | .not e => exprReads e
  | .binOp _ l r => exprReads l ++ exprReads r
  | .ite c t e => exprReads c ++ (exprReads t ++ exprReads e)
  | .letIn _ rhs body => exprReads rhs ++ exprReads body

def postReads : Post → List VarId
  | [] => []
  | (_, e) :: rest => exprReads e ++ postReads rest
termination_by structural post => post

/-- A clause learned after a call, with the versions of the places it reads. -/
structure Fact where
  post : Post
  result : Layered
  versions : List (VarId × Nat)

def importFact (s : Store) (r : Layered) (p : Post) : Fact :=
  ⟨p, r, (postReads p).map fun x => (x, s.version x)⟩

/-- A fact is used only while no place it reads has been written. -/
def Fact.usable (f : Fact) (s : Store) : Bool :=
  f.versions.all fun (x, n) => decide (s.version x = n)

/-- `f(k as int, d as int) out as ~int requires k > 0` with the clause
`ensures match out { v as int => v == 0, ~ => d != 0 }`. -/
def guardedFn : EnsuredFn where
  requires := [.binOp .gt (.var 0) (.intLit 0)]
  body := [⟨.binOp .eq (.var 1) (.intLit 0), [], [], .present (.val (.var 1))⟩,
    ⟨.boolLit true, [], [], .empty⟩]
  posts := [[(.typed 1 2, .binOp .eq (.var 2) (.intLit 0)), (.absent, safeDivReq 1)]]

/-- `~{ n = 1; } n = 7; k.or_return()` with the given clauses. Place `0` is `n`, place
`1` says whether `k` is present, and place `2` is its payload. -/
def undoFn (posts : List Post) : EnsuredFn where
  requires := []
  body := [⟨.var 1, [(0, .intLit 7)], [(0, .intLit 1)], .present (.val (.var 2))⟩,
    ⟨.boolLit true, [(0, .intLit 7)], [(0, .intLit 1)], .empty⟩]
  posts := posts

/-- `x == n` for a place `x`. -/
def placeIs (x : VarId) (n : Int) : PureExpr := .binOp .eq (.var x) (.intLit n)

end Formal.UserContracts
