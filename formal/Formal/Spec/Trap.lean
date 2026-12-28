namespace Formal.Trap

inductive Channel where
  | Cause | Trap | Both
  deriving DecidableEq, Repr, BEq, Inhabited

def Channel.isCause : Channel → Bool
  | .Cause | .Both => true
  | .Trap => false

def Channel.isTrap : Channel → Bool
  | .Trap | .Both => true
  | .Cause => false

def Channel.name : Channel → String
  | .Cause => "Cause"
  | .Trap => "Trap"
  | .Both => "Both"

inductive Reason where
  | R1001 | R1002 | R1003 | R1004 | R1005 | R1006
  | R1007 | R1008 | R1009 | R1010 | R1011 | R1012
  | R1014 | R1015 | R1016 | R1017 | R1018 | R1019
  | R1020 | R1021 | R1022 | R1023
  deriving DecidableEq, Repr, BEq, Inhabited

def Reason.all : List Reason :=
  [.R1001, .R1002, .R1003, .R1004, .R1005, .R1006,
   .R1007, .R1008, .R1009, .R1010, .R1011, .R1012,
   .R1014, .R1015, .R1016, .R1017, .R1018, .R1019,
   .R1020, .R1021, .R1022, .R1023]

private def Reason.entry : Reason → Nat × String × Channel
  | .R1001 => (1001, "ArithmeticOverflow", .Both)
  | .R1002 => (1002, "DivisionByZero", .Both)
  | .R1003 => (1003, "StackLimitExceeded", .Trap)
  | .R1004 => (1004, "IndexOutOfBounds", .Both)
  | .R1005 => (1005, "KeyNotFound", .Both)
  | .R1006 => (1006, "ArenaExhausted", .Trap)
  | .R1007 => (1007, "EscapedArena", .Trap)
  | .R1008 => (1008, "CellBusy", .Trap)
  | .R1009 => (1009, "CellStopped", .Trap)
  | .R1010 => (1010, "CollectionModifiedDuringIteration", .Trap)
  | .R1011 => (1011, "ArenaSizeUnknown", .Trap)
  | .R1012 => (1012, "Rejected", .Cause)
  | .R1014 => (1014, "NotFound", .Cause)
  | .R1015 => (1015, "ExpectationFailed", .Trap)
  | .R1016 => (1016, "AssertionFailed", .Trap)
  | .R1017 => (1017, "EndOfInput", .Cause)
  | .R1018 => (1018, "LineTooLong", .Cause)
  | .R1019 => (1019, "NotUtf8", .Cause)
  | .R1020 => (1020, "ContractUnmet", .Cause)
  | .R1021 => (1021, "FieldUnset", .Cause)
  | .R1022 => (1022, "LetGo", .Cause)
  | .R1023 => (1023, "StaleHandle", .Cause)

def Reason.code (r : Reason) : Nat := r.entry.1

def Reason.id (r : Reason) : String := "R" ++ toString r.code

def Reason.name (r : Reason) : String := r.entry.2.1

def Reason.channel (r : Reason) : Channel := r.entry.2.2

def Reason.fromCode (code : Nat) : Option Reason :=
  Reason.all.find? (fun r => r.code == code)

/-- Sentinel site index meaning "no place": `2^24 - 1 = 0xFFFFFF`. -/
def unplaced : Nat := 2^24 - 1

/-- Maximum number of sites in one program (`2^24 - 1`). -/
def maxSites : Nat := 2^24 - 1

/-- Bit shift of the reason code in a packed cause. -/
def codeShift : Nat := 48

/-- Bit shift of the origin site in a packed cause. -/
def siteShift : Nat := 24

/-- Mask of each 24-bit cause field. -/
def fieldMask : Nat := 2^24 - 1

structure Cause where
  code : Nat
  received : Nat
  site : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Creates a cause at `site`; the site field is 24 bits wide. -/
def Cause.new (r : Reason) (site : Nat) : Option Cause :=
  if r.channel.isCause then some ⟨r.code, 0, site % 2^24⟩ else none

def Cause.received? (c : Cause) : Option Nat :=
  match c.received with
  | 0 => none
  | n + 1 => some n

/-- Records the first received site; a site at or beyond `2^24 - 1`
(including the sentinel) cannot be stored. -/
def Cause.receivedAt (c : Cause) (site : Nat) : Cause :=
  if c.received != 0 || site >= 2^24 - 1 then c else { c with received := site + 1 }

/-- Packs the fields into the 8-byte cause layout: `code` in bits 48–63,
`site` in bits 24–47, and `received` in bits 0–23. -/
def Cause.pack (c : Cause) : Nat :=
  2^24 * (c.code * 2^24 + c.site % 2^24) + c.received % 2^24

/-- Unpacks a cause from the 8-byte layout. -/
def Cause.unpack (bits : Nat) : Cause :=
  let upper := bits / 2^24
  { code := upper / 2^24,
    received := bits % 2^24,
    site := upper % 2^24 }

/-- A boxed `~T` stores its cause as `(cause << 1) | 1`. -/
def Cause.tag (c : Cause) : Nat := Cause.pack c * 2 + 1

/-- The runtime reads a tagged cause with a logical right shift by 1. -/
def Cause.untag (bits : Nat) : Cause := Cause.unpack (bits / 2)

def Cause.reason (c : Cause) : Option Reason := Reason.fromCode c.code

end Formal.Trap
