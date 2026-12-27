/-! A pure contract fragment and the verification condition for a function call. -/

namespace Formal.UserContracts

set_option backward.match.sparseCases false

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

/-- What a call with entry conditions gives: the callee's own outcome, an absence
with reason `R1020 ContractUnmet`, or a fault raised while evaluating a condition. -/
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

end Formal.UserContracts
