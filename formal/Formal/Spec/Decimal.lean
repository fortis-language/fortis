/-!
Specification of fixed-scale decimal arithmetic, mirroring:
- `crates/fortis-graph/src/decimal.rs`

No `import Lean`. Total, pure definitions only.
-/

namespace Formal.Decimal

set_option backward.match.sparseCases false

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

/-- Exact match to `pow10` in `crates/fortis-graph/src/decimal.rs` (`10^38 < 2^127 - 1 < 10^39`). -/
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

/-- Scale of a quotient: eight more digits than the operands, at most 28. -/
def divScale (a b : Decimal) : Nat := Nat.min (Nat.max a.scale b.scale + 8) maxScale

/-- `n / m` rounded to the nearest whole number, a half away from zero. -/
def roundedDiv (n m : Nat) : Nat := n / m + if m ≤ 2 * (n % m) then 1 else 0

def signed (negative : Bool) (size : Nat) : Int :=
  if negative then -Int.ofNat size else Int.ofNat size

/-- Sign and size of the exact quotient at the scale `divScale a b`. -/
def divUnits (a b : Decimal) : Int :=
  signed (decide (a.units < 0) != decide (b.units < 0))
    (roundedDiv (a.units.natAbs * 10 ^ (divScale a b + b.scale - a.scale)) b.units.natAbs)

/-- The rule of the language: the rounded quotient, or no answer when the
divisor is zero or the rounded quotient does not fit. -/
def Decimal.div (a b : Decimal) : Option Decimal :=
  if decide (b.units = 0) then none
  else
    match checkedI128 (divUnits a b) with
    | none => none
    | some units => some { units := units, scale := divScale a b }

/-- `Decimal::div_fast` in `crates/fortis-graph/src/decimal.rs`: the steps on
`i128`, or `none` when one of them does not fit.
`quotient + bump` models the unchecked `+` in Rust; `div_bump_no_overflow`
proves it never overflows `i128`. -/
def Decimal.divFast (a b : Decimal) : Option Decimal :=
  if decide (b.units = 0) then none
  else
    let scale := divScale a b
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

/-- `add_rem`: carry and remainder of `(a + b) / m` for `a < m` and `b < m`. -/
def addRem (a b m : Nat) : Nat × Nat :=
  if m - a ≤ b then (1, b - (m - a)) else (0, b + a)

/-- One step of the long division: the next digit and the new remainder. -/
def nextDigit (r m : Nat) : Nat × Nat :=
  let s2 := addRem r r m
  let s4 := addRem s2.2 s2.2 m
  let s8 := addRem s4.2 s4.2 m
  let sa := addRem s8.2 s2.2 m
  (s2.1 * 5 + s4.1 * 2 + s8.1 + sa.1, sa.2)

/-- The loop of `Decimal::div_slow`; `none` when the quotient leaves `u128`. -/
def longDiv (m : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, q, r => some (q, r)
  | steps + 1, q, r =>
    let q := q * 10 + (nextDigit r m).1
    if q < 2 ^ 128 then longDiv m steps q (nextDigit r m).2 else none

/-- `Decimal::div_slow` in `crates/fortis-graph/src/decimal.rs`. -/
def Decimal.divSlow (a b : Decimal) : Option Decimal :=
  let m := b.units.natAbs
  match longDiv m (divScale a b + b.scale - a.scale) (a.units.natAbs / m) (a.units.natAbs % m) with
  | none => none
  | some (q, r) =>
    let size := q + if m - r ≤ r then 1 else 0
    if size < 2 ^ 128 then
      match checkedI128 (signed (decide (a.units < 0) != decide (b.units < 0)) size) with
      | none => none
      | some units => some { units := units, scale := divScale a b }
    else none

/-- `Decimal::div` as the compiler runs it. -/
def Decimal.divRun (a b : Decimal) : Option Decimal :=
  if decide (b.units = 0) then none
  else
    match a.divFast b with
    | some r => some r
    | none => a.divSlow b

/-- Fueled canonicalization: remove trailing decimal zeros, zero becomes `(0, 0)`. -/
def Decimal.canonAux : Nat → Decimal → Decimal
  | 0, d => d
  | fuel + 1, d =>
    if d.scale = 0 then d
    else if Int.tmod d.units 10 = 0 then
      Decimal.canonAux fuel
        { units := Int.tdiv d.units 10, scale := d.scale - 1 }
    else d

/-- Canonical form: trailing decimal zeros are removed and zero is `(0, 0)`. -/
def Decimal.canon (d : Decimal) : Decimal :=
  Decimal.canonAux d.scale d

/-- Total equality: alignment overflow means "not equal". -/
def Decimal.keyEq (a b : Decimal) : Bool :=
  match a.align b with
  | none => false
  | some (au, bu, _) => decide (au = bu)

/-- Exact mathematical comparison without any `i128` overflow. -/
def Decimal.exactCmp (a b : Decimal) : Ordering :=
  compare (a.units * ((10 ^ b.scale : Nat) : Int))
    (b.units * ((10 ^ a.scale : Nat) : Int))

/-- Total order: alignment overflow compares by the overflowing side's sign. -/
def Decimal.keyCmp (a b : Decimal) : Ordering :=
  match a.align b with
  | some (au, bu, _) => compare au bu
  | none =>
    if a.scale < b.scale then compare a.units 0
    else compare 0 b.units

/-- Bit length: how many bits a natural number needs, zero for zero. -/
def bitLen (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log2 n + 1

/-- Rounds `x` to a multiple of `2^shift` with nearest-even ties. -/
def roundDrop (x shift : Nat) : Nat :=
  if shift = 0 then x
  else
    let unit := 2 ^ shift
    let q := x / unit
    let r := x % unit
    let half := 2 ^ (shift - 1)
    let up := decide (r > half) || (decide (r = half) && decide (q % 2 = 1))
    (q + if up then 1 else 0) * unit

/-- Exact rounding of a natural number to `p` significant binary bits. -/
def roundToPrecision (p x : Nat) : Nat :=
  let len := bitLen x
  roundDrop x (if len ≤ p then 0 else len - p)

/-- Shift applied to a 128-bit magnitude before folding the lost bits into bit 0. -/
def stickyShift (m : Nat) : Nat :=
  if bitLen m ≤ 64 then 0 else bitLen m - 64

/-- Top 64 bits, with bit 0 set to remember any dropped bit. -/
def stickyOdd (m : Nat) : Nat :=
  let shift := stickyShift m
  let top := m / 2 ^ shift
  if decide (m % 2 ^ shift ≠ 0) && decide (top % 2 = 0) then top + 1 else top

/-- Shift, sticky bit, exact `p`-bit rounding, then the removed power of two. -/
def stickyRound (p m : Nat) : Nat :=
  roundToPrecision p (stickyOdd m) * 2 ^ stickyShift m

/-- Floor of `log2 (num / den)` for positive naturals. -/
def floorLog2Ratio (num den : Nat) : Int :=
  if num = 0 || den = 0 then 0
  else
    let bn := bitLen num
    let bd := bitLen den
    if bd ≤ bn then
      let e := bn - bd
      if den * 2 ^ e ≤ num then Int.ofNat e else Int.ofNat e - 1
    else
      let m := bd - bn
      if den ≤ num * 2 ^ m then -Int.ofNat m else -Int.ofNat (m + 1)

/-- Rounds `(num / den) * 2^(p - 1 - e)` to an integer with nearest-even ties,
returning the `p`-bit significand and any incremented exponent. -/
def roundRatioSignificand (p num den : Nat) (e : Int) : Nat × Int :=
  let s := Int.ofNat (p - 1) - e
  let (numerator, denominator) :=
    if 0 ≤ s then (num * 2 ^ s.toNat, den)
    else (num, den * 2 ^ (-s).toNat)
  let q := numerator / denominator
  let r := numerator % denominator
  let up := decide (2 * r > denominator) ||
    (decide (2 * r = denominator) && decide (q % 2 = 1))
  let q' := q + if up then 1 else 0
  if q' = 2 ^ p then (q' / 2, e + 1) else (q', e)

/-- IEEE-754 bit pattern for a decimal magnitude and scale. -/
def floatBits (p bias width : Nat) (negative : Bool) (mag scale : Nat) : Nat :=
  if mag = 0 then 0
  else
    let den := 10 ^ scale
    let e := floorLog2Ratio mag den
    let (q, e') := roundRatioSignificand p mag den e
    let expField := (e' + Int.ofNat bias).toNat
    let fraction := q - 2 ^ (p - 1)
    let body := expField * 2 ^ (p - 1) + fraction
    if negative then body + 2 ^ (width - 1) else body

def decimalFloatBits (p bias width : Nat) (units : Int) (scale : Nat) : Nat :=
  floatBits p bias width (decide (units < 0)) units.natAbs scale

def Decimal.toF64Bits (d : Decimal) : Nat :=
  decimalFloatBits 53 1023 64 d.units d.scale

def Decimal.toF32Bits (d : Decimal) : Nat :=
  decimalFloatBits 24 127 32 d.units d.scale

def intToF64Bits (v : Int) : Nat := decimalFloatBits 53 1023 64 v 0
def intToF32Bits (v : Int) : Nat := decimalFloatBits 24 127 32 v 0

end Formal.Decimal
