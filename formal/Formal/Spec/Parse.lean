/-! Model of `integer`, `int` and `u64` of `std/parse.ft`. Bytes are natural
numbers below 256. -/

namespace Formal.Parse

def digit (b : Nat) : Int :=
  if 48 ≤ b ∧ b ≤ 57 then (b : Int) - 48
  else if 65 ≤ b ∧ b ≤ 90 then (b : Int) - 65 + 10
  else if 97 ≤ b ∧ b ≤ 122 then (b : Int) - 97 + 10
  else -1

def within (low high value : Int) : Option Int :=
  if low ≤ value ∧ value ≤ high then some value else none

/-- Checked `i128` arithmetic. -/
def i128 : Int → Option Int := within (-(2 ^ 127)) (2 ^ 127 - 1)

def gather (radix : Int) (negative : Bool) : List Nat → Int → Option Int
  | [], units => some units
  | b :: more, units => do
    let scaled ← i128 (units * radix)
    let next ← i128 (if negative then scaled - digit b else scaled + digit b)
    gather radix negative more next

def integer (text : List Nat) (radix : Int) (signed : Bool) : Option Int :=
  if 2 ≤ radix ∧ radix ≤ 36 then
    let first := text.headD 0
    let negative := first == 45
    let digits := if first == 43 || (signed && negative) then text.drop 1 else text
    if digits.isEmpty then none
    else if digits.all fun b => 0 ≤ digit b && digit b < radix then
      gather radix negative digits 0
    else none
  else none

def int (text : List Nat) (radix : Int) : Option Int :=
  (integer text radix true).bind (within (-(2 ^ 63)) (2 ^ 63 - 1))

def u64 (text : List Nat) (radix : Int) : Option Int :=
  (integer text radix false).bind (within 0 (2 ^ 64 - 1))

/-- The number that digits name. -/
def valueOf (radix : Int) (digits : List Nat) : Int :=
  digits.foldl (fun value b => value * radix + digit b) 0

def Digits (radix : Int) (digits : List Nat) : Prop :=
  digits ≠ [] ∧ ∀ b ∈ digits, 0 ≤ digit b ∧ digit b < radix

/-- Decimal digits of a natural number, as a program prints them. -/
def showNat (n : Nat) : List Nat := go (n + 1) n []
where
  go : Nat → Nat → List Nat → List Nat
    | 0, _, out => out
    | fuel + 1, n, out =>
      let out := (48 + n % 10) :: out
      if n < 10 then out else go fuel (n / 10) out

def showInt (n : Int) : List Nat :=
  if n < 0 then 45 :: showNat n.natAbs else showNat n.natAbs

end Formal.Parse
