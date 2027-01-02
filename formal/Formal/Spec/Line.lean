import Formal.Spec.Utf8

/-! Model of `fortis-trap/src/line.rs`: one message on its way to standard
error. Characters are code points and bytes are natural numbers below 256. -/

namespace Formal.Line

open Formal.Utf8

/-! ## Escaping -/

/-- The characters that `special` refuses. -/
def refused (c : Nat) : Bool :=
  c ≤ 0x1f || c == 0x5c || (0x7f ≤ c && c ≤ 0x9f) ||
    (0x2028 ≤ c && c ≤ 0x202e) || (0x2066 ≤ c && c ≤ 0x2069)

/-- `special`: the character at the start if it must be escaped, and its width. -/
def special (text : List Nat) : Option Nat × Nat :=
  let low := fun at_ => byteAt text at_ % 64
  let first := byteAt text 0
  let checked := fun code => if refused code then some code else none
  if first ≤ 0x7f then (checked first, 1)
  else if 0xc0 ≤ first ∧ first ≤ 0xdf then (checked (first % 32 * 64 + low 1), 2)
  else if 0xe0 ≤ first ∧ first ≤ 0xef then
    (checked (first % 16 * 4096 + low 1 * 64 + low 2), 3)
  else if 0xf0 ≤ first ∧ first ≤ 0xff then (none, 4)
  else (none, 1)

def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n

/-- Count of hexadecimal digits of a positive number. -/
def hexCount (code : Nat) : Nat := (Nat.log2 code + 4) / 4

/-- `escape`. -/
def escape (code : Nat) : List Nat :=
  if code = 0x5c then [92, 92]
  else if code = 0x0a then [92, 110]
  else if code = 0x0d then [92, 114]
  else if code = 0x09 then [92, 116]
  else if code = 0 then [92, 48]
  else [92, 117, 123] ++
    (List.range (hexCount code)).reverse.map (fun d => hexDigit (code / 16 ^ d % 16)) ++ [125]

set_option backward.match.sparseCases false in
/-- The loop of `put` for a kind that escapes. -/
def putFrom : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | fuel + 1, text =>
    let (code, width) := special text
    (match code with
      | some code => escape code
      | none => text.take width) ++ putFrom fuel (text.drop width)

def put (text : List Nat) : List Nat := putFrom text.length text

/-- The same over characters. -/
def escapeText (cs : List Nat) : List Nat :=
  cs.flatMap fun c => if refused c then escape c else [c]

/-! ## Buffer -/

structure Line where
  sent : List (List Nat)
  buf : List Nat
  deriving DecidableEq, Inhabited

def send (line : Line) : Line :=
  if line.buf = [] then line else ⟨line.sent ++ [line.buf], []⟩

set_option backward.match.sparseCases false in
def raw (room : Nat) : Nat → Line → List Nat → Line
  | 0, line, _ => line
  | _, line, [] => line
  | fuel + 1, line, bytes =>
    let line := if line.buf.length = room then send line else line
    let now := min bytes.length (room - line.buf.length)
    raw room fuel ⟨line.sent, line.buf ++ bytes.take now⟩ (bytes.drop now)

/-- All pieces of a message, then `close`. -/
def write (room : Nat) (pieces : List (List Nat)) : List (List Nat) :=
  (send (pieces.foldl (fun line piece => raw room piece.length line piece) ⟨[], []⟩)).sent

/-! ## Calendar -/

structure Date where
  year : Int
  month : Int
  day : Int
  deriving DecidableEq, Repr, Inhabited

/-- Year of a day inside a 400-year era that begins on 1 March. -/
def yearOfEra (day : Int) : Int :=
  (day - day / 1460 + day / 36524 - day / 146096) / 365

/-- `date` before the check of the year. -/
def civil (days : Int) : Date :=
  let days := days + 719468
  let era := days / 146097
  let day := days % 146097
  let year := yearOfEra day
  let day := day - (365 * year + year / 4 - year / 100)
  let shifted := (5 * day + 2) / 153
  let month := if shifted < 10 then shifted + 3 else shifted - 9
  ⟨year + era * 400 + (if month ≤ 2 then 1 else 0), month, day - (153 * shifted + 2) / 5 + 1⟩

def date (days : Int) : Option Date :=
  let found := civil days
  if 0 ≤ found.year ∧ found.year ≤ 9999 then some found else none

def leap (year : Int) : Bool :=
  decide (year % 4 = 0) && (!decide (year % 100 = 0) || decide (year % 400 = 0))

def monthLength (year month : Int) : Int :=
  if month = 2 then (if leap year then 29 else 28)
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30
  else 31

/-- The Gregorian calendar itself: the day after a date. -/
def nextDay (d : Date) : Date :=
  if d.day < monthLength d.year d.month then ⟨d.year, d.month, d.day + 1⟩
  else if d.month < 12 then ⟨d.year, d.month + 1, 1⟩
  else ⟨d.year + 1, 1, 1⟩

/-- Hours, minutes, seconds and milliseconds of `stamp`. -/
def clock (millis : Int) : Int × Int × Int × Int :=
  let rest := millis % 86400000
  (rest / 3600000, rest / 60000 % 60, rest / 1000 % 60, rest % 1000)

end Formal.Line
