import Formal.Spec.Utf8

/-!
Model of the search and editing functions of `std/text.ft` over bytes.
A stop of `copy_string` (`or_stop`) is not modelled: the theorems show that
every cut keeps UTF-8 valid, so it cannot happen.
-/

namespace Formal.Text

open Formal.Utf8

abbrev Bytes := List Nat

def cut (text : Bytes) (start stop : Nat) : Bytes := (text.drop start).take (stop - start)

def matchesAt (text needle : Bytes) (at_ size : Nat) : Bool :=
  (List.range size).all fun i => byteAt text (at_ + i) == byteAt needle i

/-- `locate`; `stop` is `last + 1`, and `none` is `-1`. -/
def locate (text needle : Bytes) (from_ stop size : Nat) : Option Nat :=
  if size = 0 then some from_
  else (List.range' from_ (stop - from_)).find? fun i => matchesAt text needle i size

def stopOf (text needle : Bytes) : Nat := text.length + 1 - needle.length

def find (text needle : Bytes) : Option Nat :=
  locate text needle 0 (stopOf text needle) needle.length

def startsWith (text pre : Bytes) : Bool :=
  pre.length ≤ text.length && matchesAt text pre 0 pre.length

def endsWith (text post : Bytes) : Bool :=
  post.length ≤ text.length && matchesAt text post (text.length - post.length) post.length

def boundary (text : Bytes) (at_ : Nat) : Bool :=
  at_ == text.length || !continuation (byteAt text at_)

def slice (text : Bytes) (start stop : Nat) : Option Bytes :=
  if start ≤ stop && stop ≤ text.length && boundary text start && boundary text stop then
    some (cut text start stop)
  else none

def stripPrefix (text pre : Bytes) : Option Bytes :=
  if startsWith text pre then slice text pre.length text.length else none

def stripSuffix (text post : Bytes) : Option Bytes :=
  if endsWith text post then slice text 0 (text.length - post.length) else none

/-- Characters of the text from `start`: the loops with an empty separator. -/
def charsFrom (text : Bytes) : Nat → Nat → List Bytes
  | 0, _ => []
  | fuel + 1, start =>
    if start < text.length then
      let stop := start + width (byteAt text start)
      cut text start stop :: charsFrom text fuel stop
    else []

def splitFrom (text separator : Bytes) : Nat → Nat → List Bytes
  | 0, start => [cut text start text.length]
  | fuel + 1, start =>
    match locate text separator start (stopOf text separator) separator.length with
    | some at_ => cut text start at_ :: splitFrom text separator fuel (at_ + separator.length)
    | none => [cut text start text.length]

def split (text separator : Bytes) : List Bytes :=
  if separator.length = 0 then charsFrom text text.length 0
  else splitFrom text separator text.length 0

def hitsFrom (text needle : Bytes) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, start =>
    match locate text needle start (stopOf text needle) needle.length with
    | some at_ => 1 + hitsFrom text needle fuel (at_ + needle.length)
    | none => 0

def replaceFrom (text needle replacement : Bytes) : Nat → Nat → Bytes
  | 0, start => cut text start text.length
  | fuel + 1, start =>
    match locate text needle start (stopOf text needle) needle.length with
    | some at_ => cut text start at_ ++ replacement ++
        replaceFrom text needle replacement fuel (at_ + needle.length)
    | none => cut text start text.length

def replace (text needle replacement : Bytes) : Bytes :=
  if needle.length = 0 && replacement.length = 0 then text
  else if needle.length = 0 then
    replacement ++ (charsFrom text text.length 0).flatMap (· ++ replacement)
  else
    let hits := hitsFrom text needle text.length 0
    if text.length - hits * needle.length + hits * replacement.length = 0 then []
    else replaceFrom text needle replacement text.length 0

def join (items : List Bytes) (separator : Bytes) : Bytes := (items.intersperse separator).flatten

/-- `is_space`. -/
def isSpace (c : Nat) : Bool :=
  (9 ≤ c && c ≤ 13) || c == 32 || c == 133 || c == 160 || c == 5760 ||
    (8192 ≤ c && c ≤ 8202) || c == 8232 || c == 8233 || c == 8239 || c == 8287 || c == 12288

def trimLeftFrom (text : Bytes) : Nat → Nat → Nat
  | 0, at_ => at_
  | fuel + 1, at_ =>
    if at_ < text.length then
      let w := width (byteAt text at_)
      if isSpace (scalar (text.drop at_) w) then trimLeftFrom text fuel (at_ + w) else at_
    else at_

def trimLeft (text : Bytes) : Nat := trimLeftFrom text text.length 0

/-- Goes back from `at_` over continuation bytes. -/
def leadBefore (text : Bytes) : Nat → Nat
  | 0 => 0
  | at_ + 1 => if continuation (byteAt text (at_ + 1)) then leadBefore text at_ else at_ + 1

def trimRightFrom (text : Bytes) (start : Nat) : Nat → Nat → Nat
  | 0, stop => stop
  | fuel + 1, stop =>
    if start < stop then
      let at_ := leadBefore text (stop - 1)
      if isSpace (scalar (text.drop at_) (stop - at_)) then trimRightFrom text start fuel at_
      else stop
    else stop

def trimRight (text : Bytes) (start : Nat) : Nat := trimRightFrom text start text.length text.length

def trim (text : Bytes) : Bytes :=
  let start := trimLeft text
  cut text start (trimRight text start)

def trimStart (text : Bytes) : Bytes := cut text (trimLeft text) text.length

def trimEnd (text : Bytes) : Bytes := cut text 0 (trimRight text 0)

end Formal.Text
