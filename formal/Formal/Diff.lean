import Formal.Spec.Contracts
import Formal.Spec.Graph
import Formal.Spec.Decimal
import Formal.Spec.Trap
import Formal.Spec.Layout
import Formal.Spec.Freeing
import Formal.Spec.Capabilities
import Formal.Spec.Moves
import Formal.Spec.LostCost
import Formal.Spec.Arena
import Formal.Spec.ConstSpec
import Formal.Spec.LayoutRec
import Formal.Spec.WriteProof
import Formal.Spec.FreeingViews
import Formal.Spec.FreeingReg
import Formal.Spec.UserContracts
import Formal.Spec.MachineLayout
import Formal.Spec.Match
import Formal.Spec.Rollback
import Formal.Spec.Cells
import Formal.Spec.Sort
import Formal.Spec.Utf8
import Formal.Spec.Text
import Formal.Spec.Line
import Formal.Spec.Parse
import Formal.Spec.Pool
import Formal.Spec.TypeRings
import Formal.Spec.Tree
import Formal.Proofs.Actions

namespace Formal.Diff

open Formal.Contracts Formal.Graph Formal.Decimal Formal.Trap Formal.Layout Formal.Freeing

private def fields (line : String) : List String :=
  (line.toList.map (fun c =>
    if c == ' ' || ('\t' ≤ c && c ≤ '\r' && c != '\x0B') then ' ' else c)
    |> String.ofList |>.splitOn " ").filter (· != "")

private def items (s sep : String) : List String :=
  if s == "-" then [] else s.splitOn sep

private def csv [ToString α] (xs : List α) : String :=
  if xs.isEmpty then "-" else String.intercalate "," (xs.map toString)

private def flag (s : String) : Except String Bool :=
  match s with
  | "0" => .ok false
  | "1" => .ok true
  | _ => .error s!"invalid flag: {s}"

private def digit (b : Bool) : String :=
  if b then "1" else "0"

private def number (s : String) : Except String Nat := do
  let unsigned := if s.startsWith "+" then (s.drop 1).toString else s
  let some n := unsigned.toNat? | throw s!"invalid integer: {s}"
  unless n < 2^32 do throw s!"integer out of range: {s}"
  return n

private def param (n : Nat) : EffectParamId :=
  ⟨0, 0, n⟩

private def parseParam (s : String) : Except String EffectParamId := do
  match s.splitOn "." with
  | [index] => return param (← number index)
  | [file, start, index] => return ⟨← number file, ← number start, ← number index⟩
  | _ => throw s!"invalid parameter identity: {s}"

private def showParam (id : EffectParamId) : String :=
  if id.file == 0 && id.start == 0 then toString id.index
  else s!"{id.file}.{id.start}.{id.index}"

private def spec (hasList words : String) : Except String ContractSpec := do
  let hasList ← flag hasList
  -- A word list can carry its own scope as words|name=id,name=id.
  let (words, scope) ← match words.splitOn "|" with
    | [words] => pure (words, [("E0", param 0), ("E1", param 1)])
    | [words, scope] => do
      let entries ← (items scope ",").mapM fun entry => do
        let [name, id] := entry.splitOn "=" | throw s!"invalid effect scope entry: {entry}"
        return (name, ← parseParam id)
      pure (words, entries)
    | _ => throw s!"invalid scoped effect list: {words}"
  return ContractSpec.fromEffects (if hasList then some (items words ",") else none) scope

private def boundary (s : ContractSpec) : String :=
  let b := s.boundary
  s!"{b.mask.toNat} {csv (b.vars.map showParam)} {digit b.settled}"

private def parseSubstEntry (entry : String) : Except String (EffectParamId × EffectSet) := do
  let [id, mask, vars, settled] := entry.splitOn ":" | throw s!"invalid substitution: {entry}"
  let id ← parseParam id
  let bits ← number mask
  unless bits < 2^21 do throw s!"effect mask out of range: {mask}"
  let vars ← (items vars ",").mapM parseParam
  let vars := EffectParamId.unionSorted [] vars
  return (id, ⟨BitVec.ofNat 21 bits, vars, ← flag settled⟩)

private def contractReply (query : String) : Except String String := do
  match fields query with
  | ["C", "BOUND", hasList, words] => return boundary (← spec hasList words)
  | ["C", "PERMITS", hasList, words, effect] =>
    return digit ((← spec hasList words).permits effect)
  | ["C", "ACCEPTS", ah, aw, bh, bw] =>
    return digit ((← spec ah aw).accepts (← spec bh bw))
  | ["C", "COMMON", ah, aw, bh, bw] =>
    let common := (← spec ah aw).common (← spec bh bw)
    return s!"{csv common.words} {digit common.trace.isSome} {boundary common}"
  | ["C", "SUBST", hasList, words, pairs] =>
    let entries ← (items pairs ";").mapM parseSubstEntry
    let subst id := (entries.reverse.find? (fun entry => entry.1 == id)).map Prod.snd
    return boundary ((← spec hasList words).substituted subst)
  | _ => throw s!"invalid contract query: {query}"

private def parseInstr (token : String) : Except String SimpleInstr := do
  if token == "O" then return .other
  let id ← number (token.drop 1).toString
  match token.toList.head? with
  | some 'L' => return .load id
  | some 'S' => return .store id
  | _ => throw s!"invalid instruction: {token}"

private def parseBlock (count regionCount : Nat) (block : String) : Except String Block := do
  let [region, succs, instrs] := block.splitOn ":" | throw s!"invalid block: {block}"
  let region ← number region
  let succs ← (items succs ",").mapM number
  unless region < regionCount && succs.length ≤ 2 && succs.all (· < count) do
    throw s!"invalid region or successors: {block}"
  return { region, succs, instrs := ← (items instrs ",").mapM parseInstr }

private def parseRegion (entry : Nat × String) : Except String (Option RegionId) := do
  let (index, parent) := entry
  if index == 0 then
    unless parent == "-" do throw "invalid root region"
    return none
  let parent ← number parent
  unless parent < index do throw s!"invalid parent for region {index}"
  return some parent

private def parseGraph (query : String) : Except String Graph := do
  let header :: rawBlocks := query.splitOn " | " | throw s!"missing graph header: {query}"
  let ["G", "RUN", count, regions] := fields header | throw s!"invalid graph header: {header}"
  let count ← number count
  unless count > 0 && count == rawBlocks.length do throw "invalid block count"
  let regions ← ((regions.splitOn ",").zipIdx.map Prod.swap).mapM parseRegion
  let blocks ← rawBlocks.mapM (parseBlock count regions.length)
  return ⟨blocks.toArray, regions.toArray⟩

private def sortedIds (ids : List Nat) : List Nat :=
  ids.mergeSort (· ≤ ·)

private def showGraph (graph : Graph) : String :=
  let reach := reachable graph
  let ids := graph.blocks.toList.flatMap (fun block => block.instrs.filterMap (fun
    | .load id | .store id => some id
    | .other => none))
  let bindings := sortedIds ids.eraseDups
  let live (sets : Array (List BindingId)) :=
    String.intercalate ";" (sets.toList.map (fun ids => csv (sortedIds ids)))
  let last := bindings.flatMap (fun id =>
    let points := (lastNeeded graph reach [id]).mergeSort (fun a b =>
      a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
    points.map (fun (block, index) => s!"{id}@{block}:{index}"))
  let edges := (List.range graph.blocks.size).flatMap (fun source =>
    let ends := (endsOnEdge graph reach source).mergeSort (fun a b => a.1 ≤ b.1)
    ends.map (fun (to, ids) => s!"{source}->{to}:{csv (sortedIds ids)}"))
  let escapes := (leaves graph reach).map (fun l => s!"{l.binding}:{l.fromReg}->{l.toReg}")
  s!"IN {live reach.into} | OUT {live reach.out} | LAST {csv last} | EDGE {csv edges} | LEAVES {csv escapes}"

private def graphReply (query : String) : Except String String :=
  showGraph <$> parseGraph query

private def parseSignedInt (s : String) : Except String Int := do
  if s.startsWith "-" then
    let some n := (s.drop 1).toString.toNat? | throw s!"invalid signed int: {s}"
    return -(Int.ofNat n)
  else
    let unsigned := if s.startsWith "+" then (s.drop 1).toString else s
    let some n := unsigned.toNat? | throw s!"invalid signed int: {s}"
    return Int.ofNat n

private def parseDecimal (u s : String) : Except String Decimal := do
  let units ← parseSignedInt u
  let scale ← number s
  return ⟨units, scale⟩

private def showOptDecimal : Option Decimal → String
  | none => "NONE"
  | some d => s!"SOME {d.units} {d.scale}"

private def decimalReply (query : String) : Except String String := do
  match fields query with
  | ["D", "OP", op, u1, s1, u2, s2] =>
    let a ← parseDecimal u1 s1
    let b ← parseDecimal u2 s2
    match op with
    | "add" => return showOptDecimal (a.add b)
    | "sub" => return showOptDecimal (a.sub b)
    | "mul" => return showOptDecimal (a.mul b)
    | "rem" => return showOptDecimal (a.rem b)
    | "div" => return showOptDecimal (a.div b)
    | _ => throw s!"invalid decimal op: {op}"
  | ["D", "EQ", u1, s1, u2, s2] =>
    let a ← parseDecimal u1 s1
    let b ← parseDecimal u2 s2
    return digit (a.keyEq b)
  | ["D", "CMP", u1, s1, u2, s2] =>
    let a ← parseDecimal u1 s1
    let b ← parseDecimal u2 s2
    match a.keyCmp b with
    | .lt => return "LT"
    | .eq => return "EQ"
    | .gt => return "GT"
  | ["D", "KEYEQ", u1, s1, u2, s2] =>
    let a ← parseDecimal u1 s1
    let b ← parseDecimal u2 s2
    return digit (a.keyEq b)
  | ["D", "KEYCMP", u1, s1, u2, s2] =>
    let a ← parseDecimal u1 s1
    let b ← parseDecimal u2 s2
    match a.keyCmp b with
    | .lt => return "LT"
    | .eq => return "EQ"
    | .gt => return "GT"

  | ["D", "CANON", u1, s1] =>
    let a ← parseDecimal u1 s1
    let c := a.canon
    return s!"{c.units} {c.scale}"
  | ["D", "F64", u1, s1] =>
    let a ← parseDecimal u1 s1
    return toString a.toF64Bits
  | ["D", "F32", u1, s1] =>
    let a ← parseDecimal u1 s1
    return toString a.toF32Bits
  | ["D", "I128_F64", u] =>
    let n ← parseSignedInt u
    return toString (intToF64Bits n)
  | ["D", "I128_F32", u] =>
    let n ← parseSignedInt u
    return toString (intToF32Bits n)
  | _ => throw s!"invalid decimal query: {query}"

private def trapReply (query : String) : Except String String := do
  match fields query with
  | ["T", "FROM_CODE", codeStr] =>
    let code ← number codeStr
    match Reason.fromCode code with
    | none => return "NONE"
    | some r => return s!"SOME {r.id} {r.name} {r.channel.name}"
  | ["T", "CAUSE", codeStr, siteStr, recsStr] =>
    let code ← number codeStr
    let site ← number siteStr
    let recs ← (items recsStr ",").mapM number
    match Reason.fromCode code with
    | none => return "NONE"
    | some r =>
      match Cause.new r site with
      | none => return "NONE"
      | some c0 =>
        let c := recs.foldl Cause.receivedAt c0
        let recStr := match c.received? with | none => "-" | some n => toString n
        let rId := match c.reason with | none => "-" | some rr => rr.id
        return s!"SOME {c.code} {c.site} {recStr} {rId}"
  | _ => throw s!"invalid trap query: {query}"

private def parseSize (s : String) : Except String Formal.Layout.Size := do
  if s == "D" then return .dynamic
  if s == "U" then return .unknown
  let some n := s.toNat? | throw s!"invalid size: {s}"
  return .fixed n

private def showSize : Formal.Layout.Size → String
  | .fixed n => toString n
  | .dynamic => "D"
  | .unknown => "U"

private def layoutReply (query : String) : Except String String := do
  match fields query with
  | ["L", "TAG", variantsStr] =>
    let some v := variantsStr.toNat? | throw s!"invalid variant count: {variantsStr}"
    return toString (tagBytes v)
  | ["L", "OPT", sizeStr] =>
    let sz ← parseSize sizeStr
    return showSize (optionalSize sz)
  | ["L", "OFFSETS", sizesStr] =>
    let sizes ← (items sizesStr ",").mapM parseSize
    let offsets := fieldOffsets sizes
    let rendered := offsets.map (fun | none => "-" | some n => toString n)
    return csv rendered
  | _ => throw s!"invalid layout query: {query}"

section
open Formal.LayoutRec

mutual
  private def layoutTy : Nat → List String → Except String (TyDesc × List String)
    | fuel + 1, "O" :: rest => do
      let (inner, rest) ← layoutTy fuel rest
      return (.optional inner, rest)
    | fuel + 1, "S" :: count :: rest => do
      let (fs, rest) ← layoutFields fuel (← number count) rest
      return (.record fs, rest)
    | fuel + 1, "E" :: count :: rest => do
      let (vs, rest) ← layoutVariants fuel (← number count) rest
      return (.enumTy vs, rest)
    | _ + 1, "I" :: n :: rest => return (.int (← number n), rest)
    | _ + 1, "F" :: n :: rest => return (.float (← number n), rest)
    | _ + 1, tag :: rest => do
      let ty ← match tag with
        | "U" => pure TyDesc.unit
        | "B" => pure .bool
        | "C" => pure .char
        | "D" => pure .decimal
        | "H" => pure .handle
        | "R" => pure .resource
        | "K" => pure .cause
        | "Y" => pure .dynamic
        | "X" => pure .unknown
        | _ => throw s!"invalid layout type: {tag}"
      return (ty, rest)
    | _, _ => throw "missing layout type"
  private def layoutFields : Nat → Nat → List String → Except String (List TyDesc × List String)
    | _, 0, rest => pure ([], rest)
    | fuel + 1, count + 1, rest => do
      let (ty, rest) ← layoutTy fuel rest
      let (fs, rest) ← layoutFields fuel count rest
      return (ty :: fs, rest)
    | _, _, _ => throw "missing layout fields"
  private def layoutVariants : Nat → Nat → List String →
      Except String (List (List TyDesc) × List String)
    | _, 0, rest => pure ([], rest)
    | fuel + 1, count + 1, size :: rest => do
      let (fs, rest) ← layoutFields fuel (← number size) rest
      let (vs, rest) ← layoutVariants fuel count rest
      return (fs :: vs, rest)
    | _, _, _ => throw "missing layout variants"
end

private def showRecSize : Size → String
  | .fixed n => s!"fixed {n}"
  | .dynamic => "dynamic"
  | .unknown => "unknown"

private def layoutRecReply (query : String) : Except String String := do
  match fields query with
  | "LR" :: "MEAS" :: "DOUBLE" :: count :: tokens =>
    let count ← number count
    unless count ≤ 64 do throw "too many layout doublings"
    let (ty, []) ← layoutTy (tokens.length + 1) tokens | throw "trailing layout type tokens"
    -- Each level is a record with two fields of the previous type. Share
    -- the preceding measurement so the overflow case takes linear time.
    return showRecSize ((List.range count).foldl (fun size _ => Size.add size size) (measureTy ty))
  | "LR" :: "MEAS" :: tokens =>
    let (ty, []) ← layoutTy (tokens.length + 1) tokens | throw "trailing layout type tokens"
    return showRecSize (measureTy ty)
  | "LR" :: "OFFSETS" :: count :: tokens =>
    let (fs, []) ← layoutFields (tokens.length + 1) (← number count) tokens
      | throw "trailing layout field tokens"
    return match recordOffsets fs with
      | none => "none"
      | some os => String.intercalate " " ("some" :: os.map toString)
  | _ => throw s!"invalid recursive layout query: {query}"
end

section
open Formal.WriteProof

private def writeOrigin (token : String) : Except String Origin := do
  match token.splitOn "." with
  | ["o", n] => return .owned (← number n)
  | ["p", n] => return .borrowedParam (← number n)
  | ["r"] => return .borrowedReceiver
  | ["x"] => return .unknownExternal
  | _ => throw s!"invalid write origin: {token}"

private def writeOrigins (token : String) : Except String OriginSet :=
  (items token "+").mapM writeOrigin

private def writeCall (token : String) : Except String CallSite := do
  let [callee, recv, args] := token.splitOn ":" | throw s!"invalid call site: {token}"
  let callee ← if callee == "-" then pure none else some <$> number callee
  let recv ← if recv == "-" then pure none else some <$> writeOrigins recv
  return ⟨callee, recv, ← (items args ",").mapM writeOrigins⟩

private def writeBody (token : String) : Except String FnBody := do
  let direct :: calls := token.splitOn ";" | throw "missing write body"
  return ⟨recordWriteOrigins WriteSummary.empty (← writeOrigins direct), ← calls.mapM writeCall⟩

/-- A declared signature: `written;recv;unknown;demands`, or `-` when missing. -/
private def writeSignature (token : String) : Except String (List Signature) := do
  if token == "-" then return []
  let [written, recv, unknown, demands] := token.splitOn ";"
    | throw s!"invalid write signature: {token}"
  return [{
    writtenParams := ← (items written ",").mapM number
    writesReceiver := recv == "1"
    unknownExternal := unknown == "1"
    demands := (← (items demands ",").mapM number).map (⟨·, true⟩) }]

/-- Boundary masks substituted for effect parameters: `param=mask,…`. -/
private def writeSubst (token : String) : Except String WriteProof.EffectSubst := do
  let pairs ← (items token ",").mapM fun pair => do
    let [param, mask] := pair.splitOn "=" | throw s!"invalid substitution: {pair}"
    return (← number param, ← number mask)
  return fun param => pairs.lookup param

private def bindingScope (token : String) : Except String BindingScope := do
  match token.splitOn ":" with
  | ["g"] => return .globalConst
  | ["e"] => return .enumSymbol
  | ["t"] => return .temporary
  | ["s", n] => return .lexical (← number n)
  | _ => throw s!"invalid binding scope: {token}"

private def writeProofReply (query : String) : Except String String := do
  match fields query with
  | "WP" :: "WRITE" :: target :: rawBodies =>
    let target ← number target
    let bodies ← rawBodies.mapM writeBody
    unless target < bodies.length do throw "write target outside call graph"
    unless bodies.all (fun b => b.calls.all (fun c => c.callee.all (· < bodies.length))) do
      throw "callee outside write graph"
    let summaries := propagateFuel bodies ((bodies.length + 1) * (query.length + 1))
      (bodies.map (fun _ => WriteSummary.empty))
    return digit (pureAllows (listGetD summaries target WriteSummary.empty))
  | ["WP", "CALL", place, signature, subst, call, body] =>
    let foreign ← match place with
      | "foreign" => pure true
      | "local" => pure false
      | _ => throw s!"invalid call place: {place}"
    let body ← writeBody body
    unless body.calls.isEmpty do throw "callee body must not call"
    let summary := applyCallWithBoundary foreign [body.direct] (← writeSignature signature)
      (← writeSubst subst) WriteSummary.empty (← writeCall call)
    return digit (pureAllows summary)
  | ["WP", "INV", root, parents, refs] =>
    let parents ← (parents.splitOn ",").zipIdx.mapM fun (parent, index) =>
      if parent == "-" then pure none else parseRegion (index, parent)
    let root ← number root
    unless root < parents.length do throw "invariant root outside scope tree"
    let refs ← (items refs ",").mapM bindingScope
    unless refs.all (fun | .lexical s => s < parents.length | _ => true) do
      throw "binding outside scope tree"
    return digit (invariantValid ⟨parents.toArray⟩ root refs)
  | _ => throw s!"invalid write/proof query: {query}"
end

private def parseGivenPoint (token : String) : Except String (BlockId × Nat) := do
  let [blkStr, idxStr] := token.splitOn ":" | throw s!"invalid given point: {token}"
  return (← number blkStr, ← number idxStr)

private def showWhere : Formal.Freeing.Where → String
  | .entry => "E"
  | .after blk idx => s!"A{blk}:{idx}"
  | .onEdge fromBlk toBlk => s!"O{fromBlk}->{toBlk}"

private def freeingReply (query : String) : Except String String := do
  let header :: rest := query.splitOn " | " | throw s!"missing freeing header: {query}"
  let ["F", "RUN", ownerStr, givenStr] := fields header | throw s!"invalid freeing header: {header}"
  let owner ← number ownerStr
  let given ← (items givenStr ",").mapM parseGivenPoint
  let graph ← parseGraph ("G RUN " ++ String.intercalate " | " rest)
  let reach := reachable graph
  let points := Formal.Freeing.freeing graph reach owner given
  return csv (points.map (fun p => showWhere p.atPlace))

private def freeingViewsReply (query : String) : Except String String := do
  let header :: rest := query.splitOn " | " | throw s!"missing freeing header: {query}"
  let ["FV", "RUN", owner, given, views] := fields header
    | throw s!"invalid freeing/views header: {header}"
  let owner ← number owner
  let given ← (items given ",").mapM parseGivenPoint
  let views ← (items views ",").mapM parseGivenPoint
  let graph ← parseGraph ("G RUN " ++ String.intercalate " | " rest)
  let points := Formal.FreeingViews.freeingWithViews graph (reachable graph) views owner given
  return csv (points.map (fun p => showWhere p.atPlace))

private def parseRegInstr (token : String) : Except String Formal.FreeingReg.RegInstr := do
  let [simple, dest, operands, views] := token.splitOn "~"
    | throw s!"invalid register instruction: {token}"
  let dest ← if dest == "-" then pure none else some <$> number dest
  return ⟨← parseInstr simple, dest, ← (items operands ".").mapM number,
    ← (items views ".").mapM number⟩

private def parseRegBlock (count regionCount : Nat) (token : String) :
    Except String Formal.FreeingReg.RegBlock := do
  let [region, succs, instrs, ends] := token.splitOn ":" | throw s!"invalid block: {token}"
  let block ← parseBlock count regionCount s!"{region}:{succs}:-"
  return ⟨block.region, block.succs, ← (items instrs ",").mapM parseRegInstr,
    ← (items ends ".").mapM number⟩

private def parseRegGraph (graphHeader : String) (rawBlocks : List String) :
    Except String Formal.FreeingReg.RegGraph := do
  let [count, regions] := fields graphHeader | throw s!"invalid graph header: {graphHeader}"
  let count ← number count
  unless count > 0 && count == rawBlocks.length do throw "invalid block count"
  let regions ← ((regions.splitOn ",").zipIdx.map Prod.swap).mapM parseRegion
  let blocks ← rawBlocks.mapM (parseRegBlock count regions.length)
  return ⟨blocks.toArray, regions.toArray⟩

private def regGraphReply (query : String) : Except String String := do
  let _ :: graphHeader :: rawBlocks := query.splitOn " | " | throw "missing register graph header"
  let graph ← parseRegGraph graphHeader rawBlocks
  return showGraph (Formal.FreeingReg.eraseRegs graph)

private def freeingRegReply (query : String) : Except String String := do
  let header :: graphHeader :: rawBlocks := query.splitOn " | " | throw "missing register graph header"
  let ["FR", "RUN", owner, given, views] := fields header
    | throw s!"invalid register graph header: {header}"
  let owner ← number owner
  let given ← (items given ",").mapM parseGivenPoint
  let views ← (items views ",").mapM parseGivenPoint
  let graph ← parseRegGraph graphHeader rawBlocks
  let reach := reachable (Formal.FreeingReg.eraseRegs graph)
  let points := Formal.FreeingReg.freeingReg graph reach views owner given
  return csv (points.map (fun p => showWhere p.atPlace))

section
open Formal.UserContracts

private def parseUserBinOp : String → Except String BinOp
  | "add" => pure .add
  | "sub" => pure .sub
  | "mul" => pure .mul
  | "tdiv" => pure .tdiv
  | "tmod" => pure .tmod
  | "add64" => pure .add64
  | "sub64" => pure .sub64
  | "mul64" => pure .mul64
  | "tdiv64" => pure .tdiv64
  | "tmod64" => pure .tmod64
  | "eq" => pure .eq
  | "ne" => pure .ne
  | "lt" => pure .lt
  | "le" => pure .le
  | "gt" => pure .gt
  | "ge" => pure .ge
  | "and" => pure .and
  | "or" => pure .or
  | tok => throw s!"invalid user contract op: {tok}"

private def parsePureExpr : Nat → List String → Except String (PureExpr × List String)
  | 0, _ => throw "user contract expression too deep"
  | _ + 1, "I" :: n :: rest => return (.intLit (← parseSignedInt n), rest)
  | _ + 1, "B" :: b :: rest => return (.boolLit (← flag b), rest)
  | _ + 1, "V" :: x :: rest => return (.var (← number x), rest)
  | fuel + 1, "NEG" :: rest => do
    let (e, rest) ← parsePureExpr fuel rest
    return (.neg e, rest)
  | fuel + 1, "NEG64" :: rest => do
    let (e, rest) ← parsePureExpr fuel rest
    return (.neg64 e, rest)
  | fuel + 1, "NOT" :: rest => do
    let (e, rest) ← parsePureExpr fuel rest
    return (.not e, rest)
  | fuel + 1, "OP" :: op :: rest => do
    let op ← parseUserBinOp op
    let (l, rest) ← parsePureExpr fuel rest
    let (r, rest) ← parsePureExpr fuel rest
    return (.binOp op l r, rest)
  | fuel + 1, "IF" :: rest => do
    let (c, rest) ← parsePureExpr fuel rest
    let (t, rest) ← parsePureExpr fuel rest
    let (e, rest) ← parsePureExpr fuel rest
    return (.ite c t e, rest)
  | fuel + 1, "LET" :: x :: rest => do
    let x ← number x
    let (rhs, rest) ← parsePureExpr fuel rest
    let (body, rest) ← parsePureExpr fuel rest
    return (.letIn x rhs body, rest)
  | _, toks => throw s!"invalid user contract expression: {String.intercalate " " toks}"

private def parseEnvEntry (tok : String) : Except String (VarId × Val) := do
  match tok.splitOn "=" with
  | [x, val] =>
    let id ← number x
    if val == "true" then return (id, .bool true)
    else if val == "false" then return (id, .bool false)
    else return (id, .int (← parseSignedInt val))
  | _ => throw s!"invalid env entry: {tok}"

private def showOptVal : Option Val → String
  | none => "none"
  | some (.int n) => s!"int {n}"
  | some (.bool b) => s!"bool {digit b}"

private def showGuardOutcome : GuardOutcome Unit → String
  | .done () => "done"
  | .unmet => "unmet"
  | .fault => "fault"

private abbrev PostParser (α : Type) := StateT (List String) (Except String) α

private def nextTok : PostParser String := do
  match ← get with
  | [] => throw "unexpected end of a postcondition query"
  | tok :: rest => set rest; return tok

private def exprTok : PostParser PureExpr := do
  let toks ← get
  let (e, rest) ← parsePureExpr (toks.length + 1) toks
  set rest
  return e

/-- Runs a parser on one group of tokens to the end. -/
private def whole {α : Type} (p : PostParser α) (group : String) : Except String α := do
  let (a, []) ← p.run (fields group) | throw s!"trailing tokens: {group}"
  return a

private def groups {α : Type} (p : PostParser α) (part : String) : Except String (List α) :=
  if part == "-" then pure [] else (part.splitOn " ; ").mapM (whole p)

private def layeredTok : Nat → PostParser ResultExpr
  | 0 => throw "result too deep"
  | fuel + 1 => do
    match ← nextTok with
    | "VAL" => return .val (← exprTok)
    | "UNIT" => return .unit
    | "EMPTY" => return .empty
    | "FAULT" =>
      let tag ← number (← nextTok)
      let arity ← number (← nextTok)
      return .fault tag (← (List.range arity).mapM (fun _ => exprTok))
    | "SOME" => return .present (← layeredTok fuel)
    | tok => throw s!"invalid result: {tok}"

private def postTok : Nat → PostParser Post
  | 0 => throw "clause too long"
  | fuel + 1 => do
    if (← get).isEmpty then return []
    let pat ← match ← nextTok with
      | "T" => do
        let n ← number (← nextTok)
        let x ← number (← nextTok)
        pure (.typed n x)
      | "A" => pure .absent
      | "UNIT" => pure .unit
      | "ANYFAULT" => pure .anyFault
      | "FAULT" => do
        let tag ← number (← nextTok)
        let bindings ← (items (← nextTok) ",").mapM fun entry => do
          let [i, x] := entry.splitOn "=" | throw s!"invalid fault binding: {entry}"
          return (← number i, ← number x)
        pure (.fault tag bindings)
      | "ANY" => pure .any
      | tok => throw s!"invalid arm: {tok}"
    let e ← exprTok
    return (pat, e) :: (← postTok fuel)

private def exitTok : Nat → Exit → PostParser Exit
  | 0, _ => throw "exit too long"
  | fuel + 1, exit => do
    match ← nextTok with
    | "G" => do exitTok fuel { exit with guard := ← exprTok }
    | "W" => do
      let x ← number (← nextTok)
      exitTok fuel { exit with writes := exit.writes ++ [(x, ← exprTok)] }
    | "U" => do
      let x ← number (← nextTok)
      exitTok fuel { exit with undo := exit.undo ++ [(x, ← exprTok)] }
    | "R" => return { exit with result := ← layeredTok 8 }
    | tok => throw s!"invalid exit: {tok}"

private def showLayered : Layered → String
  | .val v => s!"val {showOptVal (some v)}"
  | .unit => "unit"
  | .empty => "empty"
  | .fault tag fields => s!"named {tag} {csv (fields.map (showOptVal ∘ some))}"
  | .present r => s!"some {showLayered r}"

private def showEval : EvalResult → String
  | .ok => "1"
  | .false => "0"
  | .fault => "F"

/-- `UC CALL env | requires | exits | clauses`: the outcome, the places after the call,
and the answer of every clause about a value the body returned. -/
private def postCallReply (envTok reqs exits posts : String) : Except String String := do
  let env ← (items envTok ",").mapM parseEnvEntry
  let f : EnsuredFn := {
    requires := ← groups exprTok reqs
    body := ← groups (exitTok 16 ⟨.boolLit true, [], [], .empty⟩) exits
    posts := ← groups (postTok 8) posts }
  let outcome := call env f
  let post := stateAfter env outcome
  let state := csv (env.map fun (x, _) => showOptVal (envLookup post x))
  match outcome with
  | .unmet => return "unmet"
  | .fault => return "fault"
  | .returned r _ =>
    let answers := csv (f.posts.map fun p => showEval (postResult post r p))
    return s!"{showLayered r} / {state} / {answers}"

/-- `UC FACT env | clause | writes`: whether a clause learned before the writes is
still used after them, and whether it is still true. -/
private def factReply (envTok clause writes : String) : Except String String := do
  let s : Store := ⟨← (items envTok ",").mapM parseEnvEntry, fun _ => 0⟩
  let p ← whole (postTok 8) clause
  let after := s.trace (← (items writes ",").mapM parseEnvEntry)
  let fact := importFact s .empty p
  return s!"{digit (fact.usable after)} {showEval (postResult after.vals .empty p)}"

private def userContractsReply (query : String) : Except String String := do
  match query.splitOn " | " with
  | [header, reqs, exits, posts] =>
    let ["UC", "CALL", env] := fields header | throw s!"invalid UC header: {header}"
    postCallReply env reqs exits posts
  | [header, clause, writes] =>
    let ["UC", "FACT", env] := fields header | throw s!"invalid UC header: {header}"
    factReply env clause writes
  | [header, exprPart] =>
    let ["UC", mode, envTok] := fields header | throw s!"invalid UC header: {header}"
    let env ← (items envTok ",").mapM parseEnvEntry
    let toks := fields exprPart
    let (expr, []) ← parsePureExpr (toks.length + 1) toks | throw "trailing UC expr tokens"
    match mode with
    | "EVAL" => return showOptVal (eval env expr)
    | "GUARD" =>
      let outcome := fun removed => showGuardOutcome (runGuards env (.done ()) [(expr, removed)])
      return s!"{outcome false} {outcome true}"
    | _ => throw s!"invalid UC mode: {mode}"
  | [single] =>
    match fields single with
    | ["UC", "SAFEDIV", nStr] =>
      let n ← parseSignedInt nStr
      return showOptVal (eval [(0, .int n)] (safeDivReq 0))
    | ["UC", "EVEN", nStr] =>
      let n ← parseSignedInt nStr
      return showOptVal (eval [(0, .int n)] (evenReq 0))
    | _ => throw s!"invalid UC query: {query}"
  | _ => throw s!"invalid UC query: {query}"
end

section
open Formal.Capabilities

mutual
private def capTypeGo : Nat → List String → Except String (Ty × List String)
  | fuel + 1, "map" :: rest => do
    let (k, rest) ← capTypeGo fuel rest
    let (v, rest) ← capTypeGo fuel rest
    return (.map false k v, rest)
  | fuel + 1, "treemap" :: rest => do
    let (k, rest) ← capTypeGo fuel rest
    let (v, rest) ← capTypeGo fuel rest
    return (.map true k v, rest)
  | fuel + 1, "list" :: rest => do
    let (t, rest) ← capTypeGo fuel rest
    return (.list t, rest)
  | fuel + 1, "opt" :: rest => do
    let (t, rest) ← capTypeGo fuel rest
    return (.opt t [], rest)
  | fuel + 1, "fallible" :: n :: rest => do
    let (success, rest) ← capTypeGo fuel rest
    let (faults, rest) ← capTypesGo fuel (← number n) rest
    return (.opt success faults, rest)
  | fuel + 1, "record" :: n :: rest => do
    let (fields, rest) ← capTypesGo fuel (← number n) rest
    return (.record fields, rest)
  | fuel + 1, "fn" :: nc :: n :: rest => do
    let (params, rest) ← capTypesGo fuel (← number n) rest
    let (ret, rest) ← capTypeGo fuel rest
    return (.fnTy (← flag nc) params ret, rest)
  | fuel + 1, "ref" :: rest => do
    let (t, rest) ← capTypeGo fuel rest
    return (.ref t, rest)
  | fuel + 1, "ptr" :: rest => do
    let (t, rest) ← capTypeGo fuel rest
    return (.ptr t, rest)
  | fuel + 1, "span" :: rest => do
    let (t, rest) ← capTypeGo fuel rest
    return (.span t, rest)
  | fuel + 1, "mutspan" :: rest => do
    let (t, rest) ← capTypeGo fuel rest
    return (.mutSpan t, rest)
  | _ + 1, tag :: rest => do
    let t ← match tag with
      | "int" => pure Ty.int
      | "float" => pure .float
      | "bool" => pure .bool
      | "char" => pure .char
      | "str" => pure .str
      | "decimal" => pure .decimal
      | "unit" => pure .unit
      | "cell" => pure .cell
      | "arena" => pure .arena
      | "resource" => pure .resource
      | "T" => pure (.var 0)
      | "U" => pure (.var 1)
      | _ => throw s!"invalid capability type: {tag}"
    return (t, rest)
  | _, _ => throw "missing capability type"

private def capTypesGo : Nat → Nat → List String → Except String (List Ty × List String)
  | _, 0, rest => pure ([], rest)
  | fuel + 1, n + 1, rest => do
    let (ty, rest) ← capTypeGo fuel rest
    let (tys, rest) ← capTypesGo fuel n rest
    return (ty :: tys, rest)
  | 0, _, _ => throw "missing capability types"
end

private def capType (wire : String) : Except String Ty := do
  let tokens := wire.splitOn ":"
  let (t, []) ← capTypeGo tokens.length tokens | throw s!"trailing type tokens: {wire}"
  return t

private def capability : String → Except String Capability
  | "ordered" => pure .ordered
  | "equatable" => pure .equatable
  | "copyable" => pure .copyable
  | "printable" => pure .printable
  | word => throw s!"invalid capability: {word}"

private def capReply (query : String) : Except String String := do
  match fields query with
  | ["CAP", "REF", wire] =>
    return match refIssue (← capType wire) with
      | none => "none"
      | some .kept => "kept"
      | some .pointer => "pointer"
      | some .cellOwner => "cell"
      | some .copied => "copied"
      | some .function => "function"
  | ["CAP", "PTR", wire] => return digit (ptrAllowed (← capType wire))
  | ["CAP", "ORD", wire] => return digit (← capType wire).isOrdered
  | ["CAP", "SUBST", wire, t, u, expected] =>
    let t ← capType t
    let u ← capType u
    return digit ((← capType wire).subst (fun i => if i == 0 then t else u) == (← capType expected))
  | ["CAP", op, word, wire, bounds] =>
    let caps ← (items bounds ",").foldlM
      (fun caps word => return Caps.withCap caps (← capability word)) Caps.none
    let env := fun _ => caps
    let t ← capType wire
    let cap ← capability word
    match op, cap with
    | "HAS", _ => return digit (t.hasCapability cap env)
    | "PRED", .equatable => return digit (t.isEquatable env)
    | "PRED", .copyable => return digit (t.isCopyable env)
    | "PRED", .printable => return digit (t.isPrintable env)
    | _, _ => throw s!"invalid capability operation: {query}"
  | _ => throw s!"invalid capability query: {query}"
end

section
open Formal.Moves

private def fieldPath (s : String) : Except String FieldPath :=
  if s == "root" then pure [] else (s.splitOn ",").mapM number

private def loanPath (s : String) : Except String (List PathStep) :=
  (items s ",").mapM fun step => do
    match step.splitOn ":" with
    | ["f", n] => return .field (← number n)
    | ["n", n] => return .number (← number n)
    | ["x"] => return .computed
    | _ => throw s!"invalid loan path step: {step}"

private def movesReply (query : String) : Except String String := do
  match fields query with
  | ["M", "FLOW", left, right, write, indexed, read] =>
    let moved ← (items left ";").mapM fieldPath
    let other ← (items right ";").mapM fieldPath
    let merged := mergeMoved moved other
    let after ← if write == "-" then pure (some merged)
      else pure (assignField merged (← fieldPath write) (← flag indexed))
    let path ← fieldPath read
    return digit (after.any (fun s => !isBlocked s path))
  | ["M", "LOAN", change, path, usePath, action] =>
    let touch ← match action with
      | "read" => pure Touch.read
      | "write" => pure .write
      | "replace" => pure .replace
      | _ => throw s!"invalid loan touch: {action}"
    return digit (!(loanConflicts (← flag change) (← loanPath path) (← loanPath usePath) touch))
  | ["M", "LEAVE", roots] =>
    let rs ← (items roots ",").mapM fun root => do
      match root with
      | "r" => return Root.reference
      | "o" => return Root.owner
      | _ => throw s!"invalid move root: {root}"
    return digit (mayLeave rs)
  | _ => throw s!"invalid moves query: {query}"
end

section
open Formal.LostCost

private def lostTy : String → Except String LostTy
  | "i" => pure .nonUnit
  | "u" => pure .unit
  | "I" => pure (.optional .nonUnit)
  | "U" => pure (.optional .unit)
  | "II" => pure (.optional (.optional .nonUnit))
  | word => throw s!"invalid lost type: {word}"

private def lostStatement (token : String) : Except String LStmt := do
  let reads := fun s => (items s ",").mapM number
  match token.splitOn ":" with
  | ["E", ty, tail, leaving, vars] =>
    return .exprStmt (← lostTy ty) (← flag tail) (← flag leaving) (← reads vars)
  | ["L", id, ty, vars] => return .letStmt (← number id) (← lostTy ty) (← reads vars)
  | ["W", id, ty, sub, compound, vars] =>
    return .assignStmt (← number id) (← lostTy ty) (← flag sub) (← flag compound) (← reads vars)
  | ["O", vars] => return .otherStmt (← reads vars)
  | _ => throw s!"invalid lost statement: {token}"

private def costSpends (tokens : List String) : Except String (List SpendKind) := do
  let spends ← tokens.mapM fun token =>
    match token with
    | "scalar" => pure (placeReadSpend .scalar)
    | "str" => pure (placeReadSpend .str)
    | "list" => pure (placeReadSpend .list)
    | "opt-list" => pure (placeReadSpend (.optional .list))
    | "alloc" => pure (some SpendKind.allocation)
    | "copy" => pure (some SpendKind.copy)
    | _ => throw s!"invalid cost token: {token}"
  return spends.filterMap id

private def lostCostReply (query : String) : Except String String := do
  match fields query with
  | "LC" :: "LOST" :: rest => return toString (countLostErrors (← rest.mapM lostStatement))
  | "LC" :: "COST" :: rest => return digit (noAllocOk (← costSpends rest))
  | "LC" :: "SPEND" :: rest =>
    let spends ← costSpends rest
    return csv ([SpendKind.allocation, .copy, .indirection].map fun k =>
      (spends.filter (· == k)).length)
  | _ => throw s!"invalid lost/cost query: {query}"
end

section
open Formal.Arena

-- The stack holds reversed blocks. A '[' opens a child; a branch or loop
-- consumes its child blocks and adds the compound statement to its parent.
private def arenaStep (stack : List (List AStmt)) (token : String) :
    Except String (List (List AStmt)) := do
  match token.splitOn ":", stack with
  | ["["], _ => return [] :: stack
  | ["alloc", n], top :: rest => return (.alloc (← number n) :: top) :: rest
  | ["exit", n], top :: rest => return (.exit (← number n) :: top) :: rest
  | ["if", "dyn", n], no :: yes :: top :: rest =>
    return (.ifDyn (← number n) yes.reverse no.reverse :: top) :: rest
  | ["if", b, n], no :: yes :: top :: rest =>
    return (.ifKnown (← flag b) (← number n) yes.reverse no.reverse :: top) :: rest
  | ["while", n], body :: top :: rest =>
    return (.whileStmt (← number n) body.reverse :: top) :: rest
  | ["undo"], body :: top :: rest => return (.undoStmt body.reverse :: top) :: rest
  | _, _ => throw s!"invalid arena token or nesting: {token}"

private def arenaReply (query : String) : Except String String := do
  let "A" :: cap :: tokens := fields query | throw s!"invalid arena query: {query}"
  let [block] ← tokens.foldlM arenaStep [[]] | throw "unclosed arena block"
  return digit (lowerBlock block.reverse > (← number cap))
end

section
open Formal.ConstSpec

private def constSpecReply (query : String) : Except String String := do
  match fields query with
  | ["CS", "CONST", idx, deps, nonPure, nonConst] =>
    let decl : ConstDecl := ⟨← number idx, ← (items deps ",").mapM number,
      ← flag nonPure, ← flag nonConst⟩
    if constAllowed decl then return "-"
    return csv ((if constOrderValid decl && !decl.usesNonConstName then [] else ["E9007"]) ++
      (if decl.usesNonPure then ["E9008"] else []))
  | ["CS", "STEP", seen, checked, next] =>
    let key (n : Nat) : SpecKey := ⟨n, [0]⟩
    let state : SpecState := ⟨(List.range (← number seen)).map key,
      (List.range (← number checked)).map key⟩
    let next := key (← number next)
    match stepSpec state ⟨next, next⟩ with
    | .limitReached => return "E4043"
    | .accepted _ | .skipped _ => return "-"
  | ["CS", "VIS", target, vis, site] =>
    let vis ← match vis with
      | "private" => pure Vis.priv
      | "unspecified" => pure Vis.unspecified
      | "public" => pure Vis.pub
      | _ => throw s!"invalid visibility: {vis}"
    let site ← match site with
      | "same" => pure AccessSite.sameModule
      | "entry-scenario" | "imported-scenario" => pure AccessSite.sameModuleScenario
      | "external" => pure AccessSite.external
      | _ => throw s!"invalid access site: {site}"
    let visible ← match target with
      | "name" => pure (canSee vis site)
      | "field" => pure (FieldDecl.visibleAt ⟨vis, false⟩ site)
      | "cell-field" => pure (FieldDecl.visibleAt ⟨vis, true⟩ site)
      | _ => throw s!"invalid visibility target: {target}"
    return if visible then "-" else "E8003"
  | _ => throw s!"invalid const/specialization/visibility query: {query}"
end

section
open Formal.MachineLayout

private def splitTopLevel (sep : Char) (s : String) : List String := Id.run do
  if s.isEmpty then return []
  let mut parts : List String := []
  let mut cur : List Char := []
  let mut depth : Nat := 0
  for c in s.toList do
    if c == '(' then
      depth := depth + 1
      cur := c :: cur
    else if c == ')' then
      depth := depth - 1
      cur := c :: cur
    else if c == sep && depth == 0 then
      parts := String.ofList cur.reverse :: parts
      cur := []
    else
      cur := c :: cur
  parts := String.ofList cur.reverse :: parts
  return parts.reverse

private partial def parseMachineKind (tok : String) : Except String MachineKind := do
  if tok.startsWith "opt(" && tok.endsWith ")" then
    let inner := ((tok.drop 4).dropEnd 1).toString
    return .maybe (← parseMachineKind inner)
  if tok.startsWith "rec:" then
    return .record (← number (tok.drop 4).toString)
  if tok.startsWith "var:" then
    return .variant (← number (tok.drop 4).toString)
  if tok.startsWith "fallible:" then
    return .fallible (← number (tok.drop 9).toString)
  match tok with
  | "i8" => return .int 8 true
  | "i16" => return .int 16 true
  | "i32" => return .int 32 true
  | "i64" => return .int 64 true
  | "i128" => return .int 128 true
  | "u8" => return .int 8 false
  | "u16" => return .int 16 false
  | "u32" => return .int 32 false
  | "u64" => return .int 64 false
  | "f32" => return .float 32
  | "f64" => return .float 64
  | "dec" => return .decimal
  | "bool" => return .bool
  | "handle" => return .handle
  | "closure" => return .closure
  | "text" => return .text
  | "range" => return .range
  | "view" => return .view
  | "unit" => return .unit
  | "other" => return .other
  | _ => throw s!"invalid machine kind: {tok}"

private def parseMachineShape (tok : String) : Except String MachineShape := do
  let parts := splitTopLevel '/' tok
  match parts with
  | ["R", fieldsStr] =>
    let fields ← if fieldsStr == "-" then pure [] else (splitTopLevel ',' fieldsStr).mapM parseMachineKind
    return { fields, variants := [], payloadBytes := 0 }
  | ["V", countStr, payloadStr] =>
    let count ← number countStr
    let payloadBytes ← number payloadStr
    return { fields := [], variants := List.replicate count [], payloadBytes }
  | _ => throw s!"invalid machine shape: {tok}"

private def parseMachineShapes (s : String) : Except String (List MachineShape) :=
  if s == "-" then pure [] else (splitTopLevel ';' s).mapM parseMachineShape

private def machineLayoutReply (query : String) : Except String String := do
  match fields query with
  | ["ML", "SIZE", shapesStr, kindStr] =>
    let shapes ← parseMachineShapes shapesStr
    let kind ← parseMachineKind kindStr
    return toString (kindSize shapes kind)
  | ["ML", "RECORD", shapesStr, idStr] =>
    let shapes ← parseMachineShapes shapesStr
    let id ← number idStr
    let some shape := Formal.Layout.listAt? shapes id | throw s!"unknown shape id: {id}"
    return s!"{recordSize shapes shape} {csv (fieldOffsets shapes shape)}"
  | ["ML", "WRITE", shapesStr, idStr, idxStr, valStr] =>
    let shapes ← parseMachineShapes shapesStr
    let id ← number idStr
    let idx ← number idxStr
    let valKind ← parseMachineKind valStr
    let (off, slotB, valB, safe) := queryWrite shapes id idx valKind
    return s!"{off} {slotB} {valB} {digit safe}"
  | _ => throw s!"invalid machine layout query: {query}"
end

section
open Formal.Match

private partial def parseMatchTy (tok : String) : Except String MatchTy := do
  if tok.startsWith "rec(" && tok.endsWith ")" then
    let inner := ((tok.drop 4).dropEnd 1).toString
    let fs ← if inner == "-" || inner.isEmpty then pure [] else (splitTopLevel ',' inner).mapM parseMatchTy
    return .record fs
  if tok.startsWith "enum(" && tok.endsWith ")" then
    let inner := ((tok.drop 5).dropEnd 1).toString
    let vs ← if inner.isEmpty then pure [] else
      (splitTopLevel ';' inner).mapM fun v =>
        if v == "-" || v.isEmpty then pure [] else (splitTopLevel ',' v).mapM parseMatchTy
    return .enumTy vs
  match tok with
  | "bool" => return .bool
  | "inf" => return .infinite
  | _ => throw s!"invalid match type: {tok}"

private partial def parseMatchPat (tok : String) : Except String Pat := do
  if tok == "_" then return .wild
  if tok == "true" then return .boolLit true
  if tok == "false" then return .boolLit false
  if tok.startsWith "i:" then
    return .intLit (← parseSignedInt (tok.drop 2).toString)
  if tok.startsWith "c:" then
    return .constRef (← number (tok.drop 2).toString)
  if tok.startsWith "r:" then
    let body := (tok.drop 2).toString
    let [loStr, hiStr] := body.splitOn ".." | throw s!"invalid range pattern: {tok}"
    let lo ← parseSignedInt loStr
    let hi ← if hiStr.isEmpty then pure none else pure (some (← parseSignedInt hiStr))
    return .range lo hi
  if tok.startsWith "rec(" && tok.endsWith ")" then
    let inner := ((tok.drop 4).dropEnd 1).toString
    let fs ← if inner == "-" || inner.isEmpty then pure [] else (splitTopLevel ',' inner).mapM parseMatchPat
    return .record fs
  if tok.startsWith "v:" then
    let body := (tok.drop 2).toString
    match body.splitOn "(" with
    | [tagStr] =>
      return .variant (← number tagStr) []
    | tagStr :: rest =>
      let joined := String.intercalate "(" rest
      if !joined.endsWith ")" then throw s!"unclosed variant pattern: {tok}"
      let inner := (joined.dropEnd 1).toString
      let args ← if inner == "-" || inner.isEmpty then pure [] else (splitTopLevel ',' inner).mapM parseMatchPat
      return .variant (← number tagStr) args
    | [] => throw s!"invalid variant pattern: {tok}"
  throw s!"invalid match pattern: {tok}"

private def matchReply (query : String) : Except String String := do
  let showCheck := fun (exhaustive : Bool) (dead : Option Nat) =>
    s!"{digit exhaustive} {dead.map toString |>.getD "-"}"
  match fields query with
  | ["MC", "VALUE", value, constant] =>
    let value ← parseSignedInt value
    let constant ← parseSignedInt constant
    let matched := matchesPat (fun name => if name == 0 then some (.int constant) else none)
      (.int value) (.constRef 0)
    return digit matched
  | "MC" :: "FALLIBLE" :: layers :: unit :: faults :: wireArms =>
    let faultTypes ← (splitTopLevel ';' faults).mapM fun fault =>
      if fault == "-" then pure none else some <$> parseMatchTy fault
    let ty : FallibleSubject := ⟨← number layers, ← flag unit, faultTypes⟩
    let arms ← wireArms.mapM fun arm => match arm with
      | "_" => pure FalliblePat.wild
      | "unit" => pure .unit
      | "empty" => pure .unnamed
      | "fault" => pure .anyFault
      | _ => match arm.splitOn "=" with
        | ["success", n] => do pure (.success (← number n))
        | [tag, payload] => do pure (.named (← number tag) (← parseMatchPat payload))
        | _ => throw s!"invalid fallible pattern: {arm}"
    return showCheck (fallibleExhaustive ty arms) (firstUnreachableFallible ty arms)
  | "MC" :: "CHECK" :: tyStr :: armStrs =>
    let ty ← parseMatchTy tyStr
    let arms ← match armStrs with
      | ["-"] => pure []
      | xs => xs.mapM parseMatchPat
    return showCheck (isExhaustive ty arms) (firstUnreachableArm ty arms)
  | _ => throw s!"invalid match query: {query}"
end

section
open Formal.Rollback

private partial def parseRbOp (tok : String) : Except String RbOp := do
  if tok.startsWith "push:" then
    match (tok.drop 5).toString.splitOn ":" with
    | [idStr, vStr] => return .push (← number idStr) (← parseSignedInt vStr)
    | _ => throw s!"invalid rb push: {tok}"
  if tok.startsWith "put:" then
    match (tok.drop 4).toString.splitOn ":" with
    | [idStr, kStr, vStr] =>
      return .put (← number idStr) (← number kStr) (← parseSignedInt vStr)
    | _ => throw s!"invalid rb put: {tok}"
  if tok.startsWith "scope:" then
    let body := (tok.drop 6).toString
    match body.splitOn "(" with
    | abStr :: rest =>
      let joined := String.intercalate "(" rest
      if !joined.endsWith ")" then throw s!"unclosed rb scope: {tok}"
      let inner := (joined.dropEnd 1).toString
      let ops ← if inner == "-" || inner.isEmpty then pure [] else
        (splitTopLevel ',' inner).mapM parseRbOp
      return .scope ops (← flag abStr)
    | [] => throw s!"invalid rb scope: {tok}"
  throw s!"invalid rb op: {tok}"

private def parseRbInit (s : String) : Except String Store := do
  if s == "-" then return emptyStore
  let mut st := emptyStore
  for entry in splitTopLevel ';' s do
    if entry.startsWith "L:" then
      match (entry.drop 2).toString.splitOn "=" with
      | [idStr, valsStr] =>
        let id ← number idStr
        let vals ← if valsStr == "-" || valsStr.isEmpty then pure [] else
          (valsStr.splitOn ",").mapM parseSignedInt
        st := listSet st id vals
      | _ => throw s!"invalid rb init list: {entry}"
    else if entry.startsWith "M:" then
      match (entry.drop 2).toString.splitOn "=" with
      | [idKey, vStr] =>
        match idKey.splitOn ":" with
        | [idStr, kStr] =>
          st := mapSet st (← number idStr) (← number kStr) (← parseSignedInt vStr)
        | _ => throw s!"invalid rb init map key: {entry}"
      | _ => throw s!"invalid rb init map: {entry}"
    else
      throw s!"invalid rb init entry: {entry}"
  return st

private def showRbList (xs : List Int) : String :=
  if xs.isEmpty then "-" else String.intercalate "," (xs.map toString)

private def showRbOpt (v : Option Int) : String :=
  match v with
  | none => "-"
  | some n => toString n

private def rollbackReply (query : String) : Except String String := do
  match fields query with
  | "RB" :: "RUN" :: abortedStr :: initStr :: probeLists :: probeMaps :: opToks =>
    let aborted ← flag abortedStr
    let initStore ← parseRbInit initStr
    let ops ← match opToks with
      | ["-"] => pure []
      | xs => xs.mapM parseRbOp
    let finalStore := runRollback initStore ops aborted
    let listOut ← if probeLists == "-" then pure "-" else do
      let ids ← (probeLists.splitOn ",").mapM number
      pure (String.intercalate ";" (ids.map fun id => showRbList (listGet finalStore id)))
    let mapOut ← if probeMaps == "-" then pure "-" else do
      let pairs ← (probeMaps.splitOn ",").mapM fun tok => do
        match tok.splitOn ":" with
        | [idStr, kStr] => pure (← number idStr, ← number kStr)
        | _ => throw s!"invalid rb probe map: {tok}"
      pure (String.intercalate "," (pairs.map fun (id, k) => showRbOpt (mapLookup finalStore id k)))
    return s!"{listOut} | {mapOut}"
  | ["RB", "WRITE", initStr, removed, kStr, vStr, inserts, probeMaps] =>
    let initStore ← parseRbInit initStr
    let k ← number kStr
    let store := if ← flag removed then mapRemove initStore 1 k else initStore
    match mapWrite store 1 k (← parseSignedInt vStr) (← flag inserts) with
    | none => return "stop1005"
    | some out =>
      let pairs ← (probeMaps.splitOn ",").mapM fun tok => do
        match tok.splitOn ":" with
        | [idStr, key] => pure (← number idStr, ← number key)
        | _ => throw s!"invalid rb probe map: {tok}"
      return String.intercalate "," (pairs.map fun (id, key) => showRbOpt (mapLookup out id key))
  | _ => throw s!"invalid rollback query: {query}"
end

section
open Formal.Rollback

private partial def parseRbCmd (tok : String) : Except String RbCmd := do
  if tok == "E" then return .enter []
  if tok.startsWith "E:" then
    let rest := (tok.drop 2).toString
    let own ←
      if rest.isEmpty then pure []
      else (rest.splitOn ":").mapM number
    return .enter own
  if tok.startsWith "P:" then
    match (tok.drop 2).toString.splitOn ":" with
    | [idStr, vStr] =>
      return .push (← number idStr) (← parseSignedInt vStr)
    | _ => throw s!"invalid rb push command: {tok}"
  if tok.startsWith "M:" then
    match (tok.drop 2).toString.splitOn ":" with
    | [idStr, kStr, vStr] =>
      return .put (← number idStr) (← number kStr) (← parseSignedInt vStr)
    | _ => throw s!"invalid rb put command: {tok}"
  if tok.startsWith "O:" then
    return .observe (← number (tok.drop 2).toString)
  if tok == "K" then return .commit
  if tok == "X" then return .abort
  if tok == "F" then return .fail
  if tok.startsWith "T:" then
    return .mark (tok.drop 2).toString
  throw s!"invalid rb frame command: {tok}"

private def framesReply (query : String) : Except String String := do
  match fields query with
  | ["RB", "FRAMES", script, initStr, probeLists, probeMaps] =>
    let cmds :=
      if script == "-" then []
      else (script.splitOn ",").map fun tok => tok
    let parsed ← cmds.mapM parseRbCmd
    let initStore ← parseRbInit initStr
    let st := runRbCmds
      { store := initStore, frames := [], seen := [], mark := none }
      parsed
    let obsOut :=
      if st.seen.isEmpty then "-"
      else String.intercalate "," (st.seen.map toString)
    let listOut ← if probeLists == "-" then pure "-" else do
      let ids ← (probeLists.splitOn ",").mapM number
      pure (String.intercalate "," (ids.map fun id =>
        toString (listGet st.store id).length))
    let mapOut ← if probeMaps == "-" then pure "-" else do
      let pairs ← (probeMaps.splitOn ",").mapM fun tok => do
        match tok.splitOn ":" with
        | [idStr, kStr] => pure (← number idStr, ← number kStr)
        | _ => throw s!"invalid rb probe map: {tok}"
      pure (String.intercalate "," (pairs.map fun (id, k) => showRbOpt (mapLookup st.store id k)))
    let mark := st.mark.getD "-"
    return s!"{obsOut} | {listOut} | {mapOut} | {mark}"
  | _ => throw s!"invalid frames query: {query}"

end

section
open Formal.Cells

private def showCellError : CellError → String
  | .E4012 => "E4012"
  | .E5005 => "E5005"
  | .E5010 => "E5010"
  | .E5013 => "E5013"
  | .E5015 => "E5015"
  | .E5018 => "E5018"
  | .E5019 => "E5019"
  | .E6001 => "E6001"
  | .E6003 => "E6003"
  | .E6006 => "E6006"
  | .E6007 => "E6007"
  | .E6009 => "E6009"
  | .E6010 => "E6010"
  | .E6012 => "E6012"
  | .E6013 => "E6013"

private def showCellErrors (es : List CellError) : String :=
  let strs := es.map showCellError
  let sorted := strs.mergeSort (· ≤ ·)
  let dedup := sorted.foldr (fun s acc =>
    match acc with
    | [] => [s]
    | h :: _ => if h == s then acc else s :: acc) []
  csv dedup

private def parseOwnerPlacement : String → Except String OwnerPlacement
  | "local" => pure .localBind
  | "move" => pure .sameBlockMove
  | "copy" => pure .copy
  | "reassign" => pure .reassign
  | "escape" => pure .escapeOrContainer
  | "ref" => pure .refOrPtr
  | "field" => pure .externalField
  | tok => throw s!"invalid owner placement: {tok}"

private def parsePayloadKind : String → Except String PayloadKind
  | "plain" => pure .plain
  | "addr" => pure .addr
  | "nocap" => pure .noCaptureFn
  | "ref" => pure .refOrPtr
  | "view" => pure .arenaView
  | "cap" => pure .capturingFn
  | "unclassified" => pure .unclassified
  | "movedfield" => pure .movedStateField
  | tok => throw s!"invalid payload kind: {tok}"

private def parseReceiverKind : String → Except String ReceiverKind
  | "owner" => pure .owner
  | "addr" => pure .addr
  | tok => throw s!"invalid receiver kind: {tok}"

private def parseMsgOp : String → Except String MsgOp
  | "post" => pure .post
  | "ask" => pure .ask
  | "emit" => pure .emit
  | "drain" => pure .drain
  | tok => throw s!"invalid msg op: {tok}"

private def parseHandlerKind : String → Except String HandlerKind
  | "missing" => pure .missing
  | "void" => pure .void
  | "answer" => pure .hasAnswer
  | tok => throw s!"invalid handler kind: {tok}"

private def cellsReply (query : String) : Except String String := do
  match fields query with
  | ["CELL", "BOUNDARY", opStr, pkStr] =>
    return showCellErrors (boundaryErrors (← parseOwnerPlacement opStr) (← parsePayloadKind pkStr))
  | ["CELL", "MESSAGE", recvStr, opStr, hStr, inAtStr, concStr, panicStr, waitStr, allocStr] =>
    let decl : DeclaredEffects := {
      hasConc := ← flag concStr
      hasPanic := ← flag panicStr
      hasWait := ← flag waitStr
      hasAlloc := ← flag allocStr
    }
    return showCellErrors (messageFullErrors
      (← parseReceiverKind recvStr)
      (← parseMsgOp opStr)
      (← parseHandlerKind hStr)
      (← flag inAtStr)
      decl)
  | ["CELL", "ATOMIC", onCell, hasAsk, hasPost, hasDrain, hasForb, hasUnpure, hasEmitIo] =>
    let facts : AtomicBodyFacts := {
      onCellHandler := ← flag onCell
      hasAsk := ← flag hasAsk
      hasImmediatePost := ← flag hasPost
      hasImmediateDrain := ← flag hasDrain
      hasForbiddenImmediateEffect := ← flag hasForb
      hasUnpureFnValueCall := ← flag hasUnpure
      hasDeferredEmitWithRecipientIo := ← flag hasEmitIo
    }
    return showCellErrors (atomicErrors facts)
  | ["CELL", "TURN", before, after, held, tag, payload] =>
    let outcome : TurnOutcome Nat Nat ← match tag with
      | "commit" => pure (.commit (← number payload))
      | "empty" => pure .rollbackEmpty
      | "fault" => pure (.rollbackFault (← number payload))
      | "trap" => pure (.trap (← number payload))
      | _ => throw s!"invalid turn outcome: {tag}"
    let (state, letters, result) := resolveAtomicTurn (← number before) (← number after)
      [← number held] outcome
    match result with
    | .trap code => return s!"trap {code}"
    | .commit value => return s!"commit {value} {state} {letters.sum}"
    | .rollbackEmpty => return s!"empty {state} {letters.sum}"
    | .rollbackFault value => return s!"fault {value} {state} {letters.sum}"
  | _ => throw s!"invalid cells query: {query}"
end

section
open Formal.Sort

private def showPart (p : Part) : String := s!"{p.a}/{p.m}/{p.b}"

/-- Runs the machine to the end and lists its questions and swaps. The answer
comes from `next`, which sees the question and the list. -/
private partial def sortEvents {σ α : Type}
    (next : σ → Nat × Nat → List α → Bool × σ) (s : σ)
    (c : Config α) (seen : Array String) : Array String × List α :=
  match ask c.1.2 with
  | none => (seen, c.2)
  | some (x, y) =>
    let (before, s) := next s (x, y) c.2
    let r := settle c.1.1 c.1.2 before
    let seen := seen.push s!"{x}?{y}"
    let seen := match r.1 with
      | some p => seen.push (showPart p)
      | none => seen
    sortEvents next s (turn r c.2) seen

private def showEvents (events : Array String) : String :=
  if events.isEmpty then "-" else String.intercalate ";" events.toList

private def sortOrder : String → Except String (Int → Int → Bool)
  | "asc" => pure (ascending id)
  | "desc" => pure (descending id)
  | tok => throw s!"invalid sort order: {tok}"

/-- Items with their first places, so that equal keys can be told apart. -/
private def placed (keys : List Int) : List (Int × Nat) :=
  keys.zip (List.range keys.length)

private def sortReply (query : String) : Except String String := do
  match fields query with
  | ["SO", "KEYS", order, keys] =>
    let before ← sortOrder order
    let keys ← (items keys ",").mapM parseSignedInt
    let by_key := fun (x y : Int × Nat) => before x.1 y.1
    let (events, sorted) := sortEvents
      (fun (_ : Unit) (x, y) xs => (asks by_key (item xs x) (item xs y), ()))
      () (start keys.length, placed keys) #[]
    unless sorted = sort by_key (placed keys) do
      throw "the machine and the function disagree"
    return s!"{showEvents events} {csv (sorted.map (·.2))}"
  | ["SO", "ANSWERS", len, bits] =>
    let len ← number len
    let bits := (if bits == "-" then "" else bits).toList.map (· == '1')
    let (events, sorted) := sortEvents
      (fun (left : List Bool) _ _ => (left.headD false, left.tail))
      bits (start len, List.range len) #[]
    return s!"{showEvents events} {csv sorted}"
  | ["SO", "PROGRAM", order, keys] =>
    let before ← sortOrder order
    let xs ← (items keys ",").mapM parseSignedInt
    return csv (sort (fun x y => before (x.tmod 4) (y.tmod 4)) xs)
  | _ => throw s!"invalid sort query: {query}"
end

section
open Formal.Actions

/-- A condition may write a line or stop the program with a code. -/
private abbrev Act := ExceptT Nat (StateM (Array String))

private def note (name : Char) (x : Int) : Act Unit :=
  modify (·.push s!"{name}{x}")

private def over (x y : Int) : Act Int :=
  if y = 0 then throw 1002 else pure (x.tdiv y)

private def checkedAdd (x y : Int) : Act Int :=
  let s := x + y
  if -(2 ^ 63) ≤ s ∧ s < 2 ^ 63 then pure s else throw 1001

private def condition (name : Char) (x : Int) : Act Bool := do
  note name x
  if name == 'a' then return x.tmod 2 == 1
  return (← over 12 (x - 3)) < 5

private def change (name : Char) (x : Int) : Act Int := do
  note name x
  if name == 'c' then return x * 3 - 4
  if name == 'd' then return ← over 60 (x - 1)
  return x.tmod 2 * 2 ^ 62

private def isCondition (name : Char) : Bool := name == 'a' || name == 'b'

private def isChange (name : Char) : Bool :=
  name == 'c' || name == 'd' || name == 'e'

private def stagesOf : List Char → Stages Act Int Int
  | [] => .done
  | name :: rest =>
    if isCondition name then .keep (condition name) (stagesOf rest)
    else .map (change name) (stagesOf rest)

private def showRun {ρ : Type} (show_ : ρ → String) (act : Act ρ) : String :=
  let (result, seen) := act.run.run #[]
  let result := match result with
    | .ok r => show_ r
    | .error code => s!"stop{code}"
  s!"{csv seen.toList} {result}"

private def actionsReply (query : String) : Except String String := do
  match fields query with
  | ["AC", "STATE", xs] =>
    let (fused, staged) := Formal.Proofs.Actions.sharedStateMaps (← (items xs ",").mapM parseSignedInt)
    return s!"{csv fused} {csv staged}"
  | ["AC", stages, last, how, xs] =>
    let names := if stages == "-" then [] else stages.toList
    unless names.all fun name => isCondition name || isChange name do
      throw s!"invalid stages: {stages}"
    let xs ← (items xs ",").mapM parseSignedInt
    let [how] := how.toList | throw s!"invalid action: {how}"
    let looks := last == "find" || last == "any" || last == "count" ||
      last == "keep"
    unless (if looks then isCondition how else isChange how) do
      throw s!"invalid action: {last} {how}"
    let stages := stagesOf names
    let ints := fun (r : List Int) => csv r
    match last with
    | "find" =>
      return showRun (fun | some x => toString x | none => "none")
        (run stages (.find (condition how)) xs)
    | "any" =>
      return showRun toString (run stages (.any (condition how)) xs)
    | "count" =>
      return showRun toString (run stages (.count (condition how)) xs)
    | "keep" => return showRun ints (run stages (.keep (condition how)) xs)
    | "map" => return showRun ints (run stages (.map (change how)) xs)
    | "sum" =>
      return showRun toString
        (run stages (.sum checkedAdd (change how)) xs)
    | _ => throw s!"invalid action: {last}"
  | _ => throw s!"invalid actions query: {query}"
end

section
private def bytesOfString (s : String) : List Nat :=
  s.toUTF8.toList.map (fun b => b.toNat)

private def boolBytes (b : Bool) : List Nat :=
  bytesOfString (if b then "true" else "false")

private def optNatBytes : Option Nat → List Nat
  | none => bytesOfString "n"
  | some n => bytesOfString "s" ++ bytesOfString (toString n)

private def optBytesBytes : Option (List Nat) → List Nat
  | none => bytesOfString "n"
  | some bs => bytesOfString "s" ++ bs

private def csvLines (lines : List (List Nat)) : String :=
  if lines.isEmpty then "-" else String.intercalate ";" (lines.map csv)

private def parseNatList (s : String) : Except String (List Nat) := do
  if s == "-" then return []
  (s.splitOn ",").mapM fun tok => number tok

private def parseBytes (s : String) : Except String (List Nat) := do
  let ns ← parseNatList s
  unless ns.all (· < 256) do throw s!"byte out of range: {s}"
  return ns

private def nthList {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthList xs n

private def mustSome {α : Type} (o : Option α) (msg : String) : Except String α :=
  match o with
  | some x => pure x
  | none => throw msg
end

section
open Formal.Parse

private def prsTextBytes : List (List Nat) := [
  [], bytesOfString "+", bytesOfString "-", bytesOfString "0",
  bytesOfString "-0", bytesOfString "42", bytesOfString "-42",
  bytesOfString "+000101", bytesOfString "aF", bytesOfString "0x10",
  bytesOfString "1_2", bytesOfString " 1", [49, 0],
  bytesOfString "9223372036854775807", bytesOfString "-9223372036854775808",
  bytesOfString "9223372036854775808", bytesOfString "-9223372036854775809",
  bytesOfString "18446744073709551615", bytesOfString "18446744073709551616",
  bytesOfString "z", [195, 169]
]

private def showOptInt : Option Int → String
  | none => "none"
  | some n => toString n

private def prsReply (query : String) : Except String String := do
  match fields query with
  | ["PRS", "RUN"] =>
    let radices : List Int := [10, 16, 2, 36, 1, 37]
    let lines := prsTextBytes.flatMap fun bytes =>
      radices.map fun radix =>
        s!"I {showOptInt (Formal.Parse.int bytes radix)} U {showOptInt (Formal.Parse.u64 bytes radix)}"
    return String.intercalate ";" lines
  | _ => throw s!"invalid parse query: {query}"
end

section
private def txtInputBytes : List (List Nat) := [
  bytesOfString "  Hello World  ",
  Formal.Utf8.encodeAll [9, 32, 65, 160, 66, 32, 8195],
  [],
  Formal.Utf8.encodeAll [233, 233, 32, 233],
  bytesOfString "   ",
  bytesOfString "abc",
  Formal.Utf8.encodeAll [97, 8195, 98],
  Formal.Utf8.encodeAll [32, 8232, 32, 120, 32, 8233, 32]
]

private def txtLinesFor (t : List Nat) : List (List Nat) :=
  let sp := bytesOfString " "
  let a := bytesOfString "a"
  let empty : List Nat := []
  let comma := bytesOfString ","
  let bar := bytesOfString "|"
  [
    bytesOfString "len " ++ bytesOfString (toString t.length),
    bytesOfString "trim " ++ Formal.Text.trim t,
    bytesOfString "l " ++ Formal.Text.trimStart t,
    bytesOfString "r " ++ Formal.Text.trimEnd t,
    bytesOfString "find " ++ optNatBytes (Formal.Text.find t sp) ++ sp ++
      optNatBytes (Formal.Text.find t a) ++ sp ++
      optNatBytes (Formal.Text.find t empty),
    bytesOfString "ends " ++ boolBytes (Formal.Text.startsWith t a) ++ sp ++
      boolBytes (Formal.Text.endsWith t sp),
    bytesOfString "slice " ++
      optBytesBytes (Formal.Text.slice t 0 t.length) ++ sp ++
      optBytesBytes (Formal.Text.slice t 1 1),
    bytesOfString "strip " ++
      optBytesBytes (Formal.Text.stripPrefix t a) ++ sp ++
      optBytesBytes (Formal.Text.stripSuffix t sp),
    bytesOfString "split " ++ Formal.Text.join (Formal.Text.split t sp) comma,
    bytesOfString "split0 " ++ Formal.Text.join (Formal.Text.split t a) bar,
    bytesOfString "join0 " ++ Formal.Text.join (Formal.Text.split t empty) comma,
    bytesOfString "rep " ++ Formal.Text.replace t a (bytesOfString "xy"),
    bytesOfString "rep0 " ++ Formal.Text.replace t empty (bytesOfString "_")
  ]

private def txtReply (query : String) : Except String String := do
  match fields query with
  | ["TXT", "RUN"] =>
    let lines := txtInputBytes.flatMap txtLinesFor
    return csvLines lines
  | _ => throw s!"invalid text query: {query}"
end

section
private def lineReply (query : String) : Except String String := do
  match fields query with
  | ["LN", "PUT", bytesStr] =>
    let bytes ← parseBytes bytesStr
    return csv (Formal.Line.put bytes)
  | ["LN", "WRITE", lengthsStr] =>
    let lengths ← parseNatList lengthsStr
    let pieces := lengths.map (fun n => List.replicate n (97 : Nat))
    let chunks := Formal.Line.write 4096 pieces
    return csv (chunks.map List.length)
  | _ => throw s!"invalid line query: {query}"
end

section
private def poolVal (p : Formal.Pool.Pool Nat) (h : Formal.Pool.Handle) : Int :=
  match Formal.Pool.get p h with
  | some v => (v : Int)
  | none => -1

private def poolReply (query : String) : Except String String := do
  match fields query with
  | ["POOL", "BITS", placeStr, genStr] =>
    let place ← number placeStr
    let generation ← number genStr
    let bits := Formal.Pool.orBits 64 (place * Formal.Pool.limit) generation
    let high := bits / Formal.Pool.limit
    let low := Formal.Pool.andBits 64 bits 4294967295
    return s!"{bits} {high} {low}"
  | ["POOL", "RUN"] =>
    let p0 : Formal.Pool.Pool Nat := Formal.Pool.empty 0
    let (h1, p1) ← mustSome (Formal.Pool.insert p0 10) "i1"
    let (h2, p2) ← mustSome (Formal.Pool.insert p1 20) "i2"
    let v1 := poolVal p2 h1
    let v2 := poolVal p2 h2
    let p3 ← mustSome (Formal.Pool.edit p2 h2 (fun _ => 25)) "edit"
    let v2b := poolVal p3 h2
    let removed := (Formal.Pool.remove p3 h1).isSome
    let p4 ← mustSome (Formal.Pool.remove p3 h1) "rm1"
    let (h3, p5) ← mustSome (Formal.Pool.insert p4 30) "i3"
    let v3 := poolVal p5 h3
    let r2 := (Formal.Pool.remove p5 h2).isSome
    let p6 ← mustSome (Formal.Pool.remove p5 h2) "rm2"
    let r3 := (Formal.Pool.remove p6 h3).isSome
    let p7 ← mustSome (Formal.Pool.remove p6 h3) "rm3"
    let q0 : Formal.Pool.Pool Nat := Formal.Pool.empty 1
    let (hq, q1) ← mustSome (Formal.Pool.insert q0 99) "iq"
    let qv := poolVal q1 hq
    let lines : List String := [
      s!"len {p2.count}",
      s!"has1 {Formal.Pool.has p2 h1} {Formal.Pool.has p2 h2}",
      s!"v1 {v1}",
      s!"v2 {v2}",
      s!"edit true",
      s!"v2b {v2b}",
      s!"rm1 {removed}",
      s!"len1 {p4.count}",
      s!"has2 {Formal.Pool.has p4 h1} {Formal.Pool.has p4 h2}",
      s!"old {poolVal p4 h1}",
      s!"ins3 {decide (h3 = h1)} {decide (h3 = h2)}",
      s!"v3 {v3}",
      s!"rm2 {r2} {r3}",
      s!"len0 {p7.count}",
      s!"qhas {Formal.Pool.has q1 h1} {Formal.Pool.has q1 h3}",
      s!"qlen {q1.count}",
      s!"qv {qv}"
    ]
    return String.intercalate ";" lines
  | _ => throw s!"invalid pool query: {query}"
end

section
private def ringValueEdges : List (List Formal.TypeRings.Edge) := [
  [⟨0, 0, false⟩],
  [⟨0, 1, false⟩, ⟨1, 2, false⟩, ⟨2, 0, false⟩],
  [⟨0, 1, false⟩],
  [],
  [⟨0, 0, false⟩]
]

private def ringGrowEdges : List (List Formal.TypeRings.Edge) := [
  [⟨0, 0, true⟩],
  [⟨0, 0, false⟩],
  [⟨0, 1, true⟩, ⟨1, 0, false⟩],
  [⟨0, 1, false⟩],
  [⟨0, 1, false⟩, ⟨1, 0, false⟩]
]

private def ringReply (query : String) : Except String String := do
  match fields query with
  | ["RING", "V", idxStr] =>
    let idx ← number idxStr
    match nthList ringValueEdges idx with
    | none => throw s!"ring index out of range: {idx}"
    | some edges =>
      return if Formal.TypeRings.ring edges 0 then "1" else "0"
  | ["RING", "G", idxStr] =>
    let idx ← number idxStr
    match nthList ringGrowEdges idx with
    | none => throw s!"ring index out of range: {idx}"
    | some edges =>
      return if Formal.TypeRings.endless edges then "1" else "0"
  | _ => throw s!"invalid ring query: {query}"
end

section
open Formal.Tree

private partial def treeRun (tree : Tree Nat) (ops : List String) (obs : List String) :
    Except String (Tree Nat × List String) := do
  match ops with
  | [] => pure (tree, obs)
  | tok :: rest =>
    match tok.splitOn ":" with
    | ["I", rankStr, valStr] =>
      let rank ← number rankStr
      let value ← number valStr
      match Formal.Tree.Tree.insert tree rank value with
      | some next => treeRun next rest (obs ++ ["I ok"])
      | none => treeRun tree rest (obs ++ ["I none"])
    | ["R", rankStr] =>
      let rank ← number rankStr
      match Formal.Tree.Tree.remove tree rank with
      | some next => treeRun next rest (obs ++ ["R ok"])
      | none => treeRun tree rest (obs ++ ["R none"])
    | ["A", rankStr] =>
      let rank ← number rankStr
      match Formal.Tree.Tree.at tree rank with
      | some value => treeRun tree rest (obs ++ [s!"A {value}"])
      | none => treeRun tree rest (obs ++ ["A none"])
    | ["F", keyStr] =>
      let key ← number keyStr
      let (rank, found) := Formal.Tree.Tree.find (fun e => compare key e) tree
      treeRun tree rest (obs ++ [s!"F {rank} {if found then 1 else 0}"])
    | _ => throw s!"invalid tree operation: {tok}"

private def treeReply (query : String) : Except String String := do
  match fields query with
  | "TREE" :: ops =>
    let (tree, obs) ← treeRun (Formal.Tree.Tree.empty : Tree Nat) ops []
    let values := Formal.Tree.Tree.list tree
    let vline := s!"V {if values.isEmpty then "-" else csv values}"
    return String.intercalate ";" (obs ++ [vline])
  | _ => throw s!"invalid tree query: {query}"
end

def run : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let query := if line.endsWith "\n" then (line.dropEnd 1).toString else line
    let query := if query.endsWith "\r" then (query.dropEnd 1).toString else query
    let result :=
      match (fields query).head? with
      | some "G" => graphReply query
      | some "F" => freeingReply query
      | some "FV" => freeingViewsReply query
      | some "FR" => freeingRegReply query
      | some "GR" => regGraphReply query
      | some "UC" => userContractsReply query
      | some "LR" => layoutRecReply query
      | some "WP" => writeProofReply query
      | some "D" => decimalReply query
      | some "T" => trapReply query
      | some "L" => layoutReply query
      | some "CAP" => capReply query
      | some "M" => movesReply query
      | some "LC" => lostCostReply query
      | some "A" => arenaReply query
      | some "CS" => constSpecReply query
      | some "ML" => machineLayoutReply query
      | some "MC" => matchReply query
      | some "RB" =>
        match fields query with
        | ["RB", "FRAMES", _, _, _, _] => framesReply query
        | _ => rollbackReply query
      | some "CELL" => cellsReply query
      | some "SO" => sortReply query
      | some "AC" => actionsReply query
      | some "PRS" => prsReply query
      | some "TXT" => txtReply query
      | some "POOL" => poolReply query
      | some "LN" => lineReply query
      | some "RING" => ringReply query
      | some "TREE" => treeReply query
      | _ => contractReply query
    match result with
    | .error message => throw (IO.userError message)
    | .ok reply =>
      stdout.write ((reply ++ "\n").toUTF8)
      stdout.flush

end Formal.Diff

def main : IO Unit := Formal.Diff.run
