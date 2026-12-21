import Lean.Data.Json
import Std.Data.HashMap
import Chassis.WellFormed
import Chassis.StrictJson

/-!
# design.json → `ValidDesign`

The parser is strict: unknown keys, missing keys, `null`, wrong JSON types and
unknown enum strings are all errors, reported with a JSON path such as
`$.members[3].section.od`. Numbers are converted to `Rat` exactly (JSON numbers
are decimals, and every decimal is a rational).

After the shape is parsed, `diagnose` lists every well-formedness problem, and
`diagnose_eq_nil_iff` turns an empty list into a proof of `WellFormed`. So the
only way to get a `ValidDesign` is through the same check that produces the
error messages.
-/

open Lean

namespace Chassis.Parse

abbrev M := Except String

def formatName : String := "fsae-chassis-design"
def formatVersion : Nat := 1

def fields (path : String) : Json → M (List (String × Json))
  | .obj kvs => .ok kvs.toList
  | _ => .error s!"{path}: expected an object"

def quoteAll (ks : List String) : String := ", ".intercalate (ks.map quote)

/-- Every key must be in `required ++ optional`, and every required key must be present. -/
def expectKeys (path : String) (kvs : List (String × Json))
    (required : List String) (optional : List String := []) : M Unit := do
  for (k, _) in kvs do
    unless required.contains k || optional.contains k do
      throw s!"{path}: unknown key {quote k} (allowed keys: {quoteAll (required ++ optional)})"
  for k in required do
    unless kvs.any (·.1 == k) do
      throw s!"{path}: missing key {quote k}"

def get (path : String) (kvs : List (String × Json)) (k : String) : M Json :=
  match kvs.lookup k with
  | some j => .ok j
  | none => .error s!"{path}: missing key {quote k}"

/-- An optional key: absent means `none`. `null` is rejected (leave the key out instead). -/
def get? (path : String) (kvs : List (String × Json)) (k : String) : M (Option Json) :=
  match kvs.lookup k with
  | none => .ok none
  | some .null => .error s!"{path}.{k}: null is not allowed; omit the key instead"
  | some j => .ok (some j)

def asString (path : String) : Json → M String
  | .str s => .ok s
  | _ => .error s!"{path}: expected a string"

def jsonNumberToRat (n : JsonNumber) : Rat :=
  (n.mantissa : Rat) / ((10 : Rat) ^ n.exponent)

def asRat (path : String) : Json → M Rat
  | .num n => .ok (jsonNumberToRat n)
  | _ => .error s!"{path}: expected a number"

def asArray (path : String) : Json → M (List Json)
  | .arr xs => .ok xs.toList
  | _ => .error s!"{path}: expected an array"

def asEnum (path : String) (what : String) (ofString? : String → Option α)
    (allowed : List String) (j : Json) : M α := do
  let s ← asString path j
  match ofString? s with
  | some a => pure a
  | none => throw s!"{path}: unknown {what} {quote s} (expected one of: {quoteAll allowed})"

def field (path : String) (kvs : List (String × Json)) (k : String)
    (f : String → Json → M α) : M α := do
  f s!"{path}.{k}" (← get path kvs k)

def mapIdx (path : String) (xs : List Json) (f : String → Json → M α) : M (List α) :=
  (xs.zipIdx).mapM (fun (j, i) => f s!"{path}[{i}]" j)

def parsePoint (path : String) (j : Json) : M Vec3 := do
  let kvs ← fields path j
  expectKeys path kvs ["x", "y", "z"]
  return ⟨← field path kvs "x" asRat, ← field path kvs "y" asRat, ← field path kvs "z" asRat⟩

def parseNode (path : String) (j : Json) : M Node := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "x", "y", "z"]
  return { id := ← field path kvs "id" asString,
           pos := ⟨← field path kvs "x" asRat, ← field path kvs "y" asRat,
                   ← field path kvs "z" asRat⟩ }

abbrev NodeIndex := Std.HashMap String Nat

def nodeRef (index : NodeIndex) (path : String) (j : Json) : M Nat := do
  let id ← asString path j
  match index.get? id with
  | some i => pure i
  | none => throw s!"{path}: unknown node {quote id}"

def parseSegment (index : NodeIndex) (path : String) (j : Json) : M Segment := do
  let kvs ← fields path j
  let kind ← field path kvs "kind" asString
  match kind with
  | "line" =>
    expectKeys path kvs ["kind", "from", "to"]
    return .line (← field path kvs "from" (nodeRef index)) (← field path kvs "to" (nodeRef index))
  | "arc" =>
    expectKeys path kvs ["kind", "from", "via", "to"]
    return .arc (← field path kvs "from" (nodeRef index)) (← field path kvs "via" parsePoint)
      (← field path kvs "to" (nodeRef index))
  | other => throw s!"{path}.kind: unknown segment kind {quote other} (expected \"line\" or \"arc\")"

def parseSection (path : String) (j : Json) : M Section := do
  let kvs ← fields path j
  expectKeys path kvs ["shape", "od", "wall"]
  return { shape := ← field path kvs "shape" (asEnum · "shape" Shape.ofString? ["round", "square"]),
           od := ← field path kvs "od" asRat,
           wall := ← field path kvs "wall" asRat }

def parseMember (index : NodeIndex) (path : String) (j : Json) : M Member := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "role", "material", "section", "segments"] ["sourceIds"]
  let sourceIds ← match ← get? path kvs "sourceIds" with
    | none => pure []
    | some sj => do mapIdx s!"{path}.sourceIds" (← asArray s!"{path}.sourceIds" sj) asString
  return { id := ← field path kvs "id" asString,
           role := ← field path kvs "role"
             (asEnum · "role" Role.ofString? (Role.all.map Role.toString)),
           material := ← field path kvs "material"
             (asEnum · "material" Material.ofString? ["steel", "aluminum"]),
           profile := ← field path kvs "section" parseSection,
           segments := ← field path kvs "segments" fun p sj => do
             mapIdx p (← asArray p sj) (parseSegment index),
           sourceIds }

def parseSteeringWheel (path : String) (j : Json) : M SteeringWheel := do
  let kvs ← fields path j
  expectKeys path kvs ["center", "normal", "outerRadius"]
  return { center := ← field path kvs "center" parsePoint,
           normal := ← field path kvs "normal" parsePoint,
           outerRadius := ← field path kvs "outerRadius" asRat }

def parseDriverTemplate (path : String) (j : Json) : M DriverTemplate := do
  let kvs ← fields path j
  expectKeys path kvs ["hip", "shoulder", "head"]
  return { hip := ← field path kvs "hip" parsePoint,
           shoulder := ← field path kvs "shoulder" parsePoint,
           head := ← field path kvs "head" parsePoint }

def parseWheel (path : String) (j : Json) : M Wheel := do
  let kvs ← fields path j
  expectKeys path kvs ["position", "center", "axis", "radius", "width"]
  return { position := ← field path kvs "position"
             (asEnum · "wheel position" WheelPosition.ofString? ["FL", "FR", "RL", "RR"]),
           center := ← field path kvs "center" parsePoint,
           axis := ← field path kvs "axis" parsePoint,
           radius := ← field path kvs "radius" asRat,
           width := ← field path kvs "width" asRat }

def certUnits : List String := ["mm", "deg", "N", "kN", "g", "J", "kg", "MPa", "GPa", "s", "%"]

def parseCertificate (path : String) (j : Json) : M Certificate := do
  let kvs ← fields path j
  expectKeys path kvs ["rule", "quantity", "value", "unit", "source"] ["subject"]
  let subject ← match ← get? path kvs "subject" with
    | none => pure none
    | some sj => some <$> asString s!"{path}.subject" sj
  return { rule := ← field path kvs "rule" asString,
           quantity := ← field path kvs "quantity" asString,
           value := ← field path kvs "value" asRat,
           unit := ← field path kvs "unit" (asEnum · "unit" CertUnit.ofString? certUnits),
           subject,
           source := ← field path kvs "source" asString }

def parseSource (path : String) (j : Json) : M Source := do
  let kvs ← fields path j
  expectKeys path kvs ["tool", "document", "exporter", "exportedAt"]
  return { tool := ← field path kvs "tool" asString,
           document := ← field path kvs "document" asString,
           exporter := ← field path kvs "exporter" asString,
           exportedAt := ← field path kvs "exportedAt" asString }

def parseVehicle (path : String) (j : Json) : M Vehicle := do
  let kvs ← fields path j
  expectKeys path kvs ["powertrain", "construction"]
  return { powertrain := ← field path kvs "powertrain"
             (asEnum · "powertrain" Powertrain.ofString? ["IC", "EV"]),
           construction := ← field path kvs "construction"
             (asEnum · "construction" Construction.ofString? ["tubeFrame"]) }

def parseUnits (path : String) (j : Json) : M Unit := do
  let kvs ← fields path j
  expectKeys path kvs ["length"]
  let u ← field path kvs "length" asString
  unless u == "mm" do
    throw s!"{path}.length: must be \"mm\" (got {quote u}); the exporter converts Fusion's centimetres to millimetres"

/-- Parse the JSON shape. Does not check well-formedness. -/
def parseDesignJson (j : Json) : M Design := do
  let path := "$"
  let kvs ← fields path j
  expectKeys path kvs ["format", "formatVersion", "units", "source", "vehicle", "nodes", "members"]
    ["steeringWheel", "wheels", "certificates", "driverTemplate"]
  let fmtName ← field path kvs "format" asString
  unless fmtName == formatName do
    throw s!"$.format: expected {quote formatName} (got {quote fmtName})"
  let ver ← field path kvs "formatVersion" asRat
  unless ver == (formatVersion : Rat) do
    throw s!"$.formatVersion: this checker reads version {formatVersion} (got {ver})"
  field path kvs "units" parseUnits
  let source ← field path kvs "source" parseSource
  let vehicle ← field path kvs "vehicle" parseVehicle
  let nodes ← field path kvs "nodes" fun p nj => do mapIdx p (← asArray p nj) parseNode
  -- First occurrence wins; duplicates are reported by `diagnose`.
  let index : NodeIndex := nodes.zipIdx.foldl
    (fun m (n, i) => if m.contains n.id then m else m.insert n.id i) {}
  let members ← field path kvs "members" fun p mj => do
    mapIdx p (← asArray p mj) (parseMember index)
  let steeringWheel ← match ← get? path kvs "steeringWheel" with
    | none => pure none
    | some sj => some <$> parseSteeringWheel "$.steeringWheel" sj
  let wheels ← match ← get? path kvs "wheels" with
    | none => pure []
    | some wj => do mapIdx "$.wheels" (← asArray "$.wheels" wj) parseWheel
  let certificates ← match ← get? path kvs "certificates" with
    | none => pure []
    | some cj => do mapIdx "$.certificates" (← asArray "$.certificates" cj) parseCertificate
  let driverTemplate ← match ← get? path kvs "driverTemplate" with
    | none => pure none
    | some tj => some <$> parseDriverTemplate "$.driverTemplate" tj
  return { source, vehicle, nodes, members, steeringWheel, wheels, certificates, driverTemplate }

/-- The whole pipeline from text. Errors are returned as a list so the AI loop
can fix several problems per round. -/
def parseText (text : String) : Except (List String) ValidDesign := do
  match StrictJson.scan text with
  | .error e => throw [e]
  | .ok () => pure ()
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw [s!"invalid JSON: {e}"]
  let d ← match parseDesignJson j with
    | .ok d => pure d
    | .error e => throw [e]
  match h : diagnose d with
  | [] => pure ⟨d, (diagnose_eq_nil_iff d).mp h⟩
  | errs => throw errs

end Chassis.Parse
