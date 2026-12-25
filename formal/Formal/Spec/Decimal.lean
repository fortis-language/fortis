/-!
Specification of fixed-scale decimal arithmetic, mirroring:
- `crates/fortis-check/src/decimal.rs`

No `import Lean`. Total, pure definitions only.
-/

namespace Formal.Decimal

def minI128 : Int := -(2 ^ 127 : Nat)
def maxI128 : Int := (2 ^ 127 : Nat) - 1
def maxScale : Nat := 28

def inI128 (x : Int) : Bool := decide (minI128 ≤ x ∧ x ≤ maxI128)
def checkedI128 (x : Int) : Option Int := if inI128 x then some x else none

def checkedRemI128 (a b : Int) : Option Int :=
  if decide (b = 0) || (decide (a = minI128) && decide (b = -1)) then none
  else some (Int.tmod a b)

structure Decimal where
  units : Int
  scale : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

def Decimal.Valid (d : Decimal) : Prop := inI128 d.units = true ∧ d.scale ≤ maxScale

/-- Exact match to `pow10` in `decimal.rs:212-221` (`10^38 < 2^127 - 1 < 10^39`). -/
def pow10 (n : Nat) : Option Int :=
  if n > 38 then none else some (Int.ofNat (10 ^ n))

def Decimal.fromInt (v : Int) : Decimal :=
  { units := v, scale := 0 }

def Decimal.rescale (d : Decimal) (target : Nat) : Option Decimal :=
  if target < d.scale then none
  else
    match pow10 (target - d.scale) with
    | none => none
    | some factor =>
      match checkedI128 (d.units * factor) with
      | none => none
      | some units => some { units := units, scale := target }

def Decimal.align (a b : Decimal) : Option (Int × Int × Nat) :=
  let scale := Nat.max a.scale b.scale
  match a.rescale scale with
  | none => none
  | some ra =>
    match b.rescale scale with
    | none => none
    | some rb => some (ra.units, rb.units, scale)

def Decimal.add (a b : Decimal) : Option Decimal :=
  match a.align b with
  | none => none
  | some (au, bu, scale) =>
    match checkedI128 (au + bu) with
    | none => none
    | some units => some { units := units, scale := scale }

def Decimal.sub (a b : Decimal) : Option Decimal :=
  match a.align b with
  | none => none
  | some (au, bu, scale) =>
    match checkedI128 (au - bu) with
    | none => none
    | some units => some { units := units, scale := scale }

def Decimal.mul (a b : Decimal) : Option Decimal :=
  let scale := a.scale + b.scale
  if scale > maxScale then none
  else
    match checkedI128 (a.units * b.units) with
    | none => none
    | some units => some { units := units, scale := scale }

def Decimal.rem (a b : Decimal) : Option Decimal :=
  if decide (b.units = 0) then none
  else
    match a.align b with
    | none => none
    | some (au, bu, scale) =>
      match checkedRemI128 au bu with
      | none => none
      | some units => some { units := units, scale := scale }

/-- Exact match to `Decimal::div` in `decimal.rs:154-196`.
`quotient + bump` models the unchecked `+` in Rust; `div_bump_no_overflow`
proves it never overflows `i128`. -/
def Decimal.div (a b : Decimal) : Option Decimal :=
  if decide (b.units = 0) then none
  else
    let scale := Nat.min (Nat.max a.scale b.scale + 8) maxScale
    match a.align b with
    | none => none
    | some (au, bu, _) =>
      match pow10 scale with
      | none => none
      | some factor =>
        match checkedI128 (au * factor) with
        | none => none
        | some numerator =>
          let quotient := Int.tdiv numerator bu
          let remainder := Int.tmod numerator bu
          let negative := decide (numerator < 0) != decide (bu < 0)
          match checkedI128 (Int.ofNat remainder.natAbs) with
          | none => none
          | some left =>
            match checkedI128 (Int.ofNat bu.natAbs) with
            | none => none
            | some whole =>
              let bump : Int :=
                if left ≥ whole - left then
                  if negative then -1 else 1
                else
                  0
              some { units := quotient + bump, scale := scale }

def Decimal.checkedEq (a b : Decimal) : Option Bool :=
  match a.align b with
  | none => none
  | some (au, bu, _) => some (decide (au = bu))

def Decimal.checkedCmp (a b : Decimal) : Option Ordering :=
  match a.align b with
  | none => none
  | some (au, bu, _) => some (compare au bu)

end Formal.Decimal
