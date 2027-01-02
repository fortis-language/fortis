/-! UTF-8 as `std/text.ft` and `fortis-trap/src/line.rs` read it. Bytes are
natural numbers below 256. -/

namespace Formal.Utf8

def Scalar (c : Nat) : Prop := c < 0xD800 ∨ (0xE000 ≤ c ∧ c < 0x110000)

instance (c : Nat) : Decidable (Scalar c) := inferInstanceAs (Decidable (_ ∨ _))

/-- The bytes of a character. -/
def encode (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]

def encodeAll (cs : List Nat) : List Nat := cs.flatMap encode

def Valid (bytes : List Nat) : Prop := ∃ cs, (∀ c ∈ cs, Scalar c) ∧ bytes = encodeAll cs

/-- `is_continuation`. -/
def continuation (b : Nat) : Bool := 128 ≤ b && b < 192

/-- `utf8_width`. -/
def width (lead : Nat) : Nat :=
  if lead < 128 then 1 else if lead < 224 then 2 else if lead < 240 then 3 else 4

/-- `lead_payload`. -/
def leadPayload (lead width : Nat) : Nat :=
  if width = 1 then lead else lead % (128 >>> width)

/-- `scalar`: the character of `width` bytes at the start. -/
def scalar (bytes : List Nat) (width : Nat) : Nat :=
  ((bytes.drop 1).take (width - 1)).foldl (fun value next => value * 64 + next - 128)
    (leadPayload (bytes.headD 0) width)

/-- The byte at a place, or 0 past the end. It is written out because the
    library lookup depends on `Classical.choice`. -/
def byteAt : List Nat → Nat → Nat
  | [], _ => 0
  | b :: _, 0 => b
  | _ :: bs, i + 1 => byteAt bs i

end Formal.Utf8
