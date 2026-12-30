import Fsae.Parse
import Fsae.Report
import Fsae.Rules.Ground
import Fsae.Rules.Aero
import Fsae.Rules.Shutdown
import Fsae.Rules.Fluids
import Fsae.Rules.Exhaust
import Fsae.Rules.Drivetrain
import Fsae.Rules.Floor

/-!
# Car layout: `layout.json` → `Design`, and the rules checked on it

A car layout (for example `reference_car/car-layout/layout.json`, written by
`layout.py`) is the first step of the car design: wheels, the 95th percentile
driver template, components as boxes and a few points. It has no frame, so it
becomes a `Design` with no nodes or members, and only the rules in
`layoutChecks` are reported; every frame rule waits for the frame.

The parser is strict in the same way as `Fsae/Parse.lean`: unknown keys,
missing keys, wrong types and unknown enum strings are errors, and numbers are
exact rationals. Rules read a part only through its `role` and typed fields
(`material`, `construction`, `kind`, `covers`), never through its name.

Wheels in a layout are steered straight: each axle direction is y.
-/

open Lean

namespace Fsae.Layout

open Fsae.Parse

def formatName : String := "fsae-car-layout"
def formatVersion : Nat := 1

def parseVec (path : String) (j : Json) : M Vec3 := do
  match ← asArray path j with
  | [x, y, z] => return ⟨← asRat s!"{path}[0]" x, ← asRat s!"{path}[1]" y, ← asRat s!"{path}[2]" z⟩
  | _ => throw s!"{path}: expected [x, y, z]"

/-- A side-view point `[x, z]`, placed on the centre plane y = 0. -/
def parseXZ (path : String) (j : Json) : M Vec3 := do
  match ← asArray path j with
  | [x, z] => return ⟨← asRat s!"{path}[0]" x, 0, ← asRat s!"{path}[1]" z⟩
  | _ => throw s!"{path}: expected [x, z]"

def enumOf (pairs : List (String × α)) : String → Option α := fun s => pairs.lookup s

def partRoles : List (String × PartRole) :=
  [("antiIntrusionPlate", .antiIntrusionPlate), ("impactAttenuator", .impactAttenuator),
   ("pedalBox", .pedalBox), ("nonCrushable", .nonCrushable),
   ("seat", .seat), ("lowVoltageBattery", .lowVoltageBattery), ("control", .control), ("airIntake", .airIntake),
   ("fuelSystem", .fuelSystem), ("firewall", .firewall), ("chainGuard", .chainGuard),
   ("headRestraint", .headRestraint), ("engine", .engine), ("coolant", .coolant),
   ("brakeMasterCylinder", .brakeMasterCylinder), ("brakeReservoir", .brakeReservoir), ("bodywork", .bodywork), ("aeroDevice", .aeroDevice), ("catchCan", .catchCan), ("exhaust", .exhaust), ("jackingPoint", .jackingPoint),
   ("floorCloseout", .floorCloseout),
   ("steeringColumn", .steeringColumn), ("steeringRack", .steeringRack),
   ("other", .other)]
def circuits : List (String × BrakeCircuit) := [("front", .front), ("rear", .rear)]
def intakeComponents : List (String × IntakeComponent) :=
  [("airFilter", .airFilter), ("throttleBody", .throttleBody), ("carburetor", .carburetor),
   ("restrictor", .restrictor), ("compressor", .compressor), ("intercooler", .intercooler), ("plenum", .plenum),
   ("runner", .runner), ("other", .other)]
def fuelTypes : List (String × FuelType) := [("gasoline", .gasoline), ("e85", .e85)]
def fuelComponents : List (String × FuelComponent) :=
  [("tank", .tank), ("fillerNeck", .fillerNeck), ("sightTube", .sightTube), ("other", .other)]
def materials : List (String × PartMaterial) :=
  [("steel", .steel), ("aluminum", .aluminum), ("composite", .composite), ("other", .other)]
def constructions : List (String × PartConstruction) := [("solid", .solid), ("other", .other)]
def kinds : List (String × AttenuatorKind) :=
  [("standardHoneycomb", .standardHoneycomb), ("standardFoam", .standardFoam), ("custom", .custom)]
def pointRoles : List (String × PointRole) :=
  [("brakeLight", .brakeLight), ("primaryMasterSwitch", .primaryMasterSwitch), ("control", .control),
   ("lapBeltAnchor", .lapBeltAnchor), ("shoulderBeltAnchor", .shoulderBeltAnchor),
   ("antiSubmarineBeltAnchor", .antiSubmarineBeltAnchor), ("groin", .groin), ("exhaustOutlet", .exhaustOutlet),
   ("steeringWheel", .steeringWheel), ("brakeOverTravelSwitch", .brakeOverTravelSwitch),
   ("inertiaSwitch", .inertiaSwitch), ("drainHole", .drainHole), ("other", .other)]
def exhaustComponents : List (String × ExhaustComponent) :=
  [("header", .header), ("collector", .collector), ("silencer", .silencer), ("other", .other)]
def catchSystems : List (String × CatchSystem) :=
  [("coolant", .coolant), ("engineOil", .engineOil), ("differential", .differential), ("gearbox", .gearbox),
   ("other", .other)]

def optEnum (path : String) (kvs : List (String × Json)) (k what : String) (pairs : List (String × α)) :
    M (Option α) := do
  match ← get? path kvs k with
  | none => pure none
  | some j => some <$> asEnum s!"{path}.{k}" what (enumOf pairs) (pairs.map (·.1)) j

def parsePart (path name : String) (j : Json) : M Part := do
  let kvs ← fields path j
  expectKeys path kvs ["min", "max", "role"]
    ["material", "construction", "kind", "covers", "note", "circuit", "fuelComponent", "innerDiameterMm",
     "axisFromVerticalDeg", "clear", "intakeComponent", "flowOrder", "fuel", "forwardEdgeRadiusMm",
     "system", "capacityL", "systemFluidL", "ventHoseInnerDiameterMm", "ventHoseOutletZ", "component"]
  let clear ← match ← get? path kvs "clear" with
    | none => pure false
    | some (.bool b) => pure b
    | some _ => throw s!"{path}.clear: expected true or false"
  let optRat (k : String) : M (Option Rat) := do
    match ← get? path kvs k with
    | none => pure none
    | some j => some <$> asRat s!"{path}.{k}" j
  let covers ← match ← get? path kvs "covers" with
    | none => pure false
    | some c => do
      let s ← asString s!"{path}.covers" c
      unless s == "fullTravelAndAdjustment" do
        throw s!"{path}.covers: unknown value {quote s} (expected \"fullTravelAndAdjustment\")"
      pure true
  if let some n := kvs.lookup "note" then discard <| asString s!"{path}.note" n
  return { name, min := ← field path kvs "min" parseVec, max := ← field path kvs "max" parseVec,
           role := ← field path kvs "role" (asEnum · "role" (enumOf partRoles) (partRoles.map (·.1))),
           material := ← optEnum path kvs "material" "material" materials,
           construction := ← optEnum path kvs "construction" "construction" constructions,
           kind := ← optEnum path kvs "kind" "attenuator kind" kinds,
           coversFullTravel := covers,
           circuit := ← optEnum path kvs "circuit" "brake circuit" circuits,
           fuelComponent := ← optEnum path kvs "fuelComponent" "fuel component" fuelComponents,
           innerDiameterMm := ← optRat "innerDiameterMm",
           axisFromVerticalDeg := ← optRat "axisFromVerticalDeg", clear,
           intakeComponent := ← optEnum path kvs "intakeComponent" "intake component" intakeComponents,
           flowOrder := ← optRat "flowOrder",
           fuel := ← optEnum path kvs "fuel" "fuel" fuelTypes,
           forwardEdgeRadiusMm := ← optRat "forwardEdgeRadiusMm",
           catchSystem := ← optEnum path kvs "system" "catch can system" catchSystems,
           capacityL := ← optRat "capacityL", systemFluidL := ← optRat "systemFluidL",
           ventHoseInnerDiameterMm := ← optRat "ventHoseInnerDiameterMm",
           ventHoseOutletZ := ← optRat "ventHoseOutletZ",
           exhaustComponent := ← optEnum path kvs "component" "exhaust component" exhaustComponents }

def parsePointEntry (path name : String) (j : Json) : M NamedPoint := do
  let kvs ← fields path j
  expectKeys path kvs ["at", "role"] ["note", "diameterMm"]
  if let some n := kvs.lookup "note" then discard <| asString s!"{path}.note" n
  return { name, at_ := ← field path kvs "at" parseVec,
           role := ← field path kvs "role" (asEnum · "role" (enumOf pointRoles) (pointRoles.map (·.1))),
           diameterMm := ← (match kvs.lookup "diameterMm" with
             | none => pure none
             | some v => some <$> asRat s!"{path}.diameterMm" v) }

def parseLayoutWheel (path : String) (pos : WheelPosition) (j : Json) : M Wheel := do
  let kvs ← fields path j
  expectKeys path kvs ["center", "radius", "width"]
  return { position := pos, center := ← field path kvs "center" parseVec, axis := ⟨0, 1, 0⟩,
           radius := ← field path kvs "radius" asRat, width := ← field path kvs "width" asRat }

def parseTemplate (path : String) (j : Json) : M DriverTemplate := do
  let kvs ← fields path j
  expectKeys path kvs ["hips", "shoulder", "head"] ["backDeg", "pedalFaceX"]
  return { hip := ← field path kvs "hips" parseXZ, shoulder := ← field path kvs "shoulder" parseXZ,
           head := ← field path kvs "head" parseXZ }

def parseLayoutJson (j : Json) : M Design := do
  let path := "$"
  let kvs ← fields path j
  expectKeys path kvs ["format", "formatVersion", "units", "wheels", "boxes", "points"]
    ["axes", "wheelbase", "driver95", "notes", "source"]
  let fmtName ← field path kvs "format" asString
  unless fmtName == formatName do
    throw s!"$.format: expected {quote formatName} (got {quote fmtName})"
  let ver ← field path kvs "formatVersion" asRat
  unless ver == (formatVersion : Rat) do
    throw s!"$.formatVersion: this checker reads version {formatVersion} (got {ver})"
  let src ← match ← get? path kvs "source" with
    | none => pure "layout.json"
    | some sj => asString "$.source" sj
  let u ← field path kvs "units" asString
  unless u == "mm" do throw s!"$.units: must be \"mm\" (got {quote u})"
  let wkvs ← fields "$.wheels" (← get path kvs "wheels")
  let wheels ← wkvs.mapM fun (k, wj) => do
    match WheelPosition.ofString? k with
    | some p => parseLayoutWheel s!"$.wheels.{k}" p wj
    | none => throw s!"$.wheels: unknown wheel {quote k} (expected FL, FR, RL, RR)"
  let parts ← (← fields "$.boxes" (← get path kvs "boxes")).mapM fun (k, bj) =>
    parsePart s!"$.boxes[{quote k}]" k bj
  let points ← (← fields "$.points" (← get path kvs "points")).mapM fun (k, pj) =>
    parsePointEntry s!"$.points[{quote k}]" k pj
  let driverTemplate ← match ← get? path kvs "driver95" with
    | none => pure none
    | some tj => some <$> parseTemplate "$.driver95" tj
  return { source := { tool := "car layout", document := "", exporter := src, exportedAt := "" },
           vehicle := { powertrain := .IC, construction := .tubeFrame },
           nodes := [], members := [], steeringWheel := none, wheels, certificates := [],
           driverTemplate, parts, points }

/-! ## Gate

The frame gate `diagnose` (wheel sizes and set, template bounds) plus the
layout's own sanity checks below. No rule check relies on them for its proof:
each check is correct for every `Design` (empty boxes, missing roles and so on
give vacuous passes or "undetermined"). They exist to catch unit mistakes and
ambiguous input. -/

def inBounds (v : Vec3) : Bool :=
  decide (-Limits.coord ≤ v.x ∧ v.x ≤ Limits.coord ∧ -Limits.coord ≤ v.y ∧ v.y ≤ Limits.coord ∧
    -Limits.coord ≤ v.z ∧ v.z ≤ Limits.coord)

def layoutDiag (d : Design) : List String :=
  let parts := d.parts.flatMap fun p =>
    (if decide (p.min.x ≤ p.max.x ∧ p.min.y ≤ p.max.y ∧ p.min.z ≤ p.max.z) then []
     else [s!"boxes[{quote p.name}]: min must be ≤ max in x, y and z"]) ++
    (if inBounds p.min && inBounds p.max then [] else [s!"boxes[{quote p.name}]: outside ±10000 mm"])
  let pts := d.points.flatMap fun q =>
    if inBounds q.at_ then [] else [s!"points[{quote q.name}]: outside ±10000 mm"]
  let partRole := [PartRole.antiIntrusionPlate, .impactAttenuator, .pedalBox].flatMap fun r =>
    let n := (d.parts.filter (·.role == r)).length
    if n ≤ 1 then [] else [s!"boxes: {n} boxes have role {((partRoles.find? (·.2 == r)).map (·.1)).getD "?"}; give at most one"]
  let ptRole := [PointRole.brakeLight, .primaryMasterSwitch].flatMap fun r =>
    let n := (d.points.filter (·.role == r)).length
    if n ≤ 1 then [] else [s!"points: {n} points have role {((pointRoles.find? (·.2 == r)).map (·.1)).getD "?"}; give at most one"]
  diagnose d ++ parts ++ pts ++ partRole ++ ptRole

def parseText (text : String) : Except (List String) Design := do
  match StrictJson.scan text with
  | .error e => throw [e]
  | .ok () => pure ()
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw [s!"invalid JSON: {e}"]
  let d ← match parseLayoutJson j with
    | .ok d => pure d
    | .error e => throw [e]
  match layoutDiag d with
  | [] => pure d
  | errs => throw errs

/-! ## Suspension data parser

`parseSuspension` reads `suspension.json` for chain and wheel-travel data.
The design must say which wheels are driven (`drive`): no check uses it, but it is
not guessed from the chain. Each sprocket must give its tooth count (`teeth`), which sets
the gear ratio; no check uses it either. Other fields that the layout checks do not need are ignored. -/

def driveTypes : List String := ["RWD", "FWD", "AWD"]

/-- A tooth count: a whole number above 0. -/
def checkTeeth (path : String) (j : Json) : M Unit := do
  let r ← asRat path j
  unless 0 < r && r.den == 1 do throw s!"{path}: must be a whole number above 0"

def parseSprocket (path : String) (j : Json) : M Sprocket := do
  let kvs ← fields path j
  expectKeys path kvs ["center", "radius", "teeth"]
  field path kvs "teeth" checkTeeth
  return { center := ← field path kvs "center" parseVec,
           radius := ← field path kvs "radius" (asRat ·) }

def parseChain (path : String) (j : Json) : M ChainData := do
  let kvs ← fields path j
  expectKeys path kvs ["planeY", "widthMm", "drive", "driven"]
  return { planeY := ← field path kvs "planeY" (asRat ·),
           widthMm := ← field path kvs "widthMm" (asRat ·),
           drive := ← field path kvs "drive" parseSprocket,
           driven := ← field path kvs "driven" parseSprocket }

def parseWheelTravel (path : String) (corners : Json) : M (List WheelTravel) := do
  let kvs ← fields path corners
  let mut result : List WheelTravel := []
  for ⟨k, v⟩ in kvs do
    let coKvs ← fields s!"{path}.{k}" v
    let p := s!"{path}.{k}"
    let bump ← field p coKvs "wheelZFullBump" (asRat ·)
    let droop ← field p coKvs "wheelZFullDroop" (asRat ·)
    let opt {α : Type} (key : String) (f : String → Json → M α) : M (Option α) :=
      match coKvs.lookup key with
      | some v => some <$> f s!"{p}.{key}" v
      | none => pure none
    let kingpinLower ← opt "kingpinLower" parseVec
    let kingpinUpper ← opt "kingpinUpper" parseVec
    let maxLeftDeg ← opt "maxSteerLeftDeg" asRat
    let maxRightDeg ← opt "maxSteerRightDeg" asRat
    let freePlayDeg ← opt "steeringFreePlayDeg" asRat
    result := result ++ [{ id := k, bump, droop, kingpinLower, kingpinUpper, maxLeftDeg, maxRightDeg, freePlayDeg }]
  return result

def parseSuspensionJson (j : Json) : Except String (Option ChainData × List WheelTravel) := do
  let kvs ← match j with
    | .obj o => pure o.toList
    | _ => throw "suspension.json: expected a JSON object"
  match kvs.lookup "drive" with
  | some (.str s) => unless driveTypes.contains s do
      throw s!"drive: unknown value {quote s} (expected RWD, FWD or AWD)"
  | some _ => throw "drive: expected a string (RWD, FWD or AWD)"
  | none => throw "drive: missing; say which wheels are driven (RWD, FWD or AWD)"
  let chain ← match kvs.lookup "chain" with
    | some cj => match parseChain "chain" cj with
      | .ok c => pure (some c)
      | .error e => throw e
    | none => pure none
  let travel ← match kvs.lookup "corners" with
    | some cj => match parseWheelTravel "corners" cj with
      | .ok t => pure t
      | .error e => throw e
    | none => pure []
  return (chain, travel)

def parseSuspensionText (text : String) : Except (List String) (Option ChainData × List WheelTravel) := do
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw [s!"invalid JSON: {e}"]
  match parseSuspensionJson j with
  | .ok r => pure r
  | .error e => throw [e]

/-! ## Low voltage circuit parser (`fsae-lv-circuit`, version 1) -/

def sourceKinds : List (String × SourceKind) := [("battery", .battery), ("alternator", .alternator)]
def switchKinds : List (String × SwitchKind) :=
  [("primaryMasterSwitch", .primaryMasterSwitch), ("cockpitMainSwitch", .cockpitMainSwitch),
   ("brakeOverTravelSwitch", .brakeOverTravelSwitch), ("inertiaSwitch", .inertiaSwitch), ("bspd", .bspd),
   ("pushButton", .pushButton), ("other", .other)]
def switchTypes : List (String × SwitchType) :=
  [("pushPull", .pushPull), ("pushRotate", .pushRotate), ("flip", .flip), ("rotary", .rotary), ("other", .other)]
def relayKinds : List (String × RelayKind) := [("relay", .relay), ("solenoid", .solenoid)]
def loadKinds : List (String × LoadKind) :=
  [("fuelPump", .fuelPump), ("ignition", .ignition), ("injectors", .injectors), ("starter", .starter),
   ("brakeLight", .brakeLight), ("electronicThrottle", .electronicThrottle), ("other", .other)]

def arr (path : String) (j : Json) : M (List Json) :=
  match j with
  | .arr a => pure a.toList
  | _ => throw s!"{path}: expected an array"

def optBool (path : String) (kvs : List (String × Json)) (k : String) : M (Option Bool) :=
  match kvs.lookup k with
  | none => pure none
  | some (.bool b) => pure (some b)
  | some _ => throw s!"{path}.{k}: expected true or false"

def parsePair (path : String) (j : Json) : M (String × String) := do
  match ← arr path j with
  | [a, b] => return (← asString s!"{path}[0]" a, ← asString s!"{path}[1]" b)
  | _ => throw s!"{path}: expected [netA, netB]"

def parsePairs (path : String) (j : Json) : M (List (String × String)) := do
  let xs ← arr path j
  ((List.range xs.length).zip xs).mapM fun (i, x) => parsePair s!"{path}[{i}]" x

def strList (path : String) (j : Json) : M (List String) := do
  let xs ← arr path j
  ((List.range xs.length).zip xs).mapM fun (i, x) => asString s!"{path}[{i}]" x

def listOf (kvs : List (String × Json)) (k : String) (f : String → Json → M α) : M (List α) := do
  match kvs.lookup k with
  | none => pure []
  | some j => do
    let xs ← arr k j
    ((List.range xs.length).zip xs).mapM fun (i, x) => f s!"{k}[{i}]" x

def parseCSource (path : String) (j : Json) : M CSource := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "kind", "positive"] ["note"]
  return { id := ← field path kvs "id" asString,
           kind := ← field path kvs "kind" (asEnum · "source kind" (enumOf sourceKinds) (sourceKinds.map (·.1))),
           positive := ← field path kvs "positive" asString }

def parseCSwitch (path : String) (j : Json) : M CSwitch := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "kind", "actuation", "normally", "contacts"]
    ["type", "diameterMm", "latching", "driverResettable", "note"]
  let act ← field path kvs "actuation" asString
  let norm ← field path kvs "normally" asString
  unless norm == "closed" || norm == "open" do throw s!"{path}.normally: expected \"closed\" or \"open\""
  return { id := ← field path kvs "id" asString,
           kind := ← field path kvs "kind" (asEnum · "switch kind" (enumOf switchKinds) (switchKinds.map (·.1))),
           direct := act == "direct", normallyClosed := norm == "closed",
           contacts := ← field path kvs "contacts" parsePairs,
           type := ← optEnum path kvs "type" "switch type" switchTypes,
           diameterMm := ← (match kvs.lookup "diameterMm" with
             | none => pure none
             | some v => some <$> asRat s!"{path}.diameterMm" v),
           latching := ← optBool path kvs "latching",
           driverResettable := ← optBool path kvs "driverResettable" }

def parseCFuse (path : String) (j : Json) : M CFuse := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "ratingA", "from", "to"] ["note"]
  return { id := ← field path kvs "id" asString, ratingA := ← field path kvs "ratingA" (asRat ·),
           a := ← field path kvs "from" asString, b := ← field path kvs "to" asString }

def parseCRelay (path : String) (j : Json) : M CRelay := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "kind", "coil", "contacts"] ["note"]
  return { id := ← field path kvs "id" asString,
           kind := ← field path kvs "kind" (asEnum · "relay kind" (enumOf relayKinds) (relayKinds.map (·.1))),
           coil := ← field path kvs "coil" asString, contacts := ← field path kvs "contacts" parsePairs }

def parseCController (path : String) (j : Json) : M CController := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "kind", "supply", "outputs"] ["note"]
  discard <| field path kvs "kind" asString
  return { id := ← field path kvs "id" asString, supply := ← field path kvs "supply" asString,
           outputs := ← field path kvs "outputs" strList }

def parseCLoad (path : String) (j : Json) : M CLoad := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "kind", "supply"] ["switchedBy", "note"]
  return { id := ← field path kvs "id" asString,
           kind := ← field path kvs "kind" (asEnum · "load kind" (enumOf loadKinds) (loadKinds.map (·.1))),
           supply := ← field path kvs "supply" asString,
           switchedBy := ← (match kvs.lookup "switchedBy" with
             | none => pure none
             | some v => some <$> asString s!"{path}.switchedBy" v) }

def parseCircuitJson (j : Json) : M Circuit := do
  let kvs ← fields "$" j
  expectKeys "$" kvs ["format", "formatVersion", "sources"]
    ["note", "switches", "fuses", "relays", "controllers", "loads"]
  unless (← field "$" kvs "format" asString) == "fsae-lv-circuit" do throw "$.format: expected \"fsae-lv-circuit\""
  let v ← field "$" kvs "formatVersion" (asRat ·)
  unless v == 1 do throw "$.formatVersion: expected 1"
  let sources ← listOf kvs "sources" parseCSource
  let switches ← listOf kvs "switches" parseCSwitch
  let fuses ← listOf kvs "fuses" parseCFuse
  let relays ← listOf kvs "relays" parseCRelay
  let controllers ← listOf kvs "controllers" parseCController
  let loads ← listOf kvs "loads" parseCLoad
  let c : Circuit := { sources, switches, fuses, relays, controllers, loads }
  let ids := c.sources.map (·.id) ++ c.switches.map (·.id) ++ c.fuses.map (·.id) ++ c.relays.map (·.id) ++
    c.controllers.map (·.id) ++ c.loads.map (·.id)
  if let some dup := ids.find? (fun i => (ids.filter (· == i)).length > 1) then
    throw s!"id {quote dup} is used more than once"
  return c

def parseCircuitText (text : String) : Except (List String) Circuit := do
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw [s!"invalid JSON: {e}"]
  match parseCircuitJson j with
  | .ok c => pure c
  | .error e => throw [e]

end Fsae.Layout

namespace Fsae

/-! ## The layout's checks and catalogue -/

/-- Every check `layout-check` runs. Each has a proof (`FsaeProofs/Verified.lean`,
`layout_checks_verified`). V.1.2 and V.1.3.2 are the frame checker's own checks. -/
def layoutChecks : List CheckEntry := [
  V_1_2_side, V_1_2_axle, V_1_3_2, V_1_1_c,
  F_8_2_1, F_8_5_7_a, F_8_5_7_b, F_8_6_3_a, F_8_6_3_c,
  T_3_4_2_c, T_9_3_1_a, T_9_3_1_c
]

/-- With a frame (`--frame`): the layout checks, the rules that need the frame
as well, and the frame checker's driver template rules (on the layout's template). -/
def layoutFrameChecks : List CheckEntry := layoutChecks ++ [
  F_8_6_3_b, F_8_5_6_a, F_8_4_3,
  F_5_6_5, F_5_6_4_a, F_5_6_4_b, F_5_6_4_c,
  T_1_4_4, T_9_2_1, T_1_5_1, IC_1_2, T_9_3_1_b,
  T_1_8, T_2_8, IC_2_2_2, IC_9_4_2, V_3_1_1,
  T_2_5_4_a, T_2_5_5, T_2_6_2, T_2_6_3_a, T_2_7_2_a, T_2_4_1,
  T_3_1_9, T_3_1_3, T_3_1_4, T_2_6_1,
  F_9_1_2, F_9_1_1_a, F_9_1_1_b, IC_5_4_1, IC_5_4_2_a, IC_5_4_2_b, IC_5_4_3,
  V_1_1_a, V_1_1_b, F_8_6_1,
  VE_2_1_2_d, VE_2_1_2_e, VE_2_1_2_f, VE_2_1_2_g, VE_2_1_2_h, VE_2_1_2_i, IC_7_2_2_a, IC_7_2_2_b,
  T_2_5_4_b, T_1_1, T_1_2, V_3_2_4_a, V_3_2_5,
  IC_2_4_1, IC_2_4_2, IC_2_4_3, IC_3_1_1, V_1_4_1, V_1_4_2, V_1_4_2_should, V_1_4_2_a,
  T_7_1_2, T_7_1_3, T_7_1_4, T_7_1_5, T_7_2_3, T_7_2_4, T_7_4, T_7_5, T_7_6, T_7_7_1, T_7_7_2,
  IC_9_1_1, IC_9_1_2, IC_9_1_3, IC_9_2_1, IC_9_2_2_a, IC_9_2_2_b, IC_9_3_2_a, IC_9_3_2_b, IC_9_4_1_a, IC_9_4_1_b,
  T_3_3_2_a, T_3_3_2_b, T_3_3_3, T_3_3_4, T_3_3_5, T_9_4_1, T_9_4_2, T_9_4_3_a, T_9_4_3_b, T_9_4_3_c,
  T_5_5_1, T_5_5_2, T_5_5_3, T_5_5_4, T_5_5_5, T_5_6_1, T_5_6_2_a, T_5_6_2_b, T_5_6_2_c, T_5_6_3, T_5_6_4, T_5_6_5,
  IC_7_1_1, T_1_6_3, IC_7_2_3, T_1_6_1, IC_7_2_1, IC_7_2_4, IC_7_3_2, IC_7_4,
  T_5_2_1, T_5_2_2_a, T_5_2_2_b, T_5_2_2_c, T_5_2_2_d, T_5_2_5, T_5_2_7_a, T_5_2_7_b, T_5_2_7_c, T_5_2_7_d,
  T_5_2_9, T_5_2_10_a, T_5_2_10_b, T_5_2_10_c, T_3_1_8, IC_2_3_3_a, IC_2_3_3_b, IC_5_3_1_a, IC_5_3_1_b,
  T_1_7_1, T_1_7_2, T_1_7_3, T_1_7_4, T_1_8_1, T_1_8_3_a, T_1_8_3_b, T_1_8_4_a, T_1_8_4_b,
  T_1_8_6_a, T_1_8_6_b, T_1_8_6_c, T_1_8_6_d, T_1_8_6_e
]

/-- Rules reported with their findings but decided by evidence, not geometry (a reading that
fails still fails the rule). -/
def evidenceNotes : List (String × String) := [
  ("T.9.3.1.b", "distance reported; no limit in the rule"),
  ("IC.9.4.2", "distance reported; no limit in the rule"),
  ("V.3.2.5", "declared free play reported; the rule is measured on the car"),
  ("V.1.4.2.a", "an opening for measuring the ride height needs evidence"),
  ("IC.2.4.1", "one restrictor drawn; that all airflow passes through it, and that it is circular, needs evidence"),
  ("T.7.2.4", "declared radii checked; that they extend 45° along the top, sides and bottom, and are built, needs evidence"),
  ("T.7.1.2", "no powered device moves air from under the vehicle: needs evidence"),
  ("T.7.1.3", "Aerodynamic Device mounting rigidity: needs evidence"),
  ("T.7.2.3", "openings into the cockpit cannot be drawn as boxes: needs evidence"),
  ("IC.9.1.2", "demonstrated at Technical Inspection: needs evidence"),
  ("IC.9.1.3", "the electrical symbol near the switches: needs evidence"),
  ("T.9.4.2", "the Inertia Switch part and its mounting: needs evidence"),
  ("T.9.4.3.a", "the Inertia Switch trigger level: needs evidence"),
  ("T.5.6.1", "the required catch cans checked; that every powertrain vent has one needs evidence"),
  ("T.5.5.1", "sealing: needs evidence"), ("T.5.5.2", "45° tilt: needs evidence"),
  ("T.5.5.3", "leaks kept from the driver: needs evidence"), ("T.5.5.5", "absorbent material: needs evidence"),
  ("T.5.6.2.a", "boiling water: needs evidence"), ("T.5.6.2.c", "retention: needs evidence"),
  ("IC.7.1.1", "air gaps checked; radiation shielding and thicknesses need evidence"),
  ("T.1.6.3", "air gaps checked; radiation shielding, hoses and other surfaces need evidence"),
  ("T.1.6.1", "surface temperatures: needs evidence"), ("IC.7.2.1", "fume routing: needs evidence"),
  ("IC.7.2.4", "exhaust wrap: needs evidence"), ("IC.7.3.2", "tuning devices: needs evidence"),
  ("IC.7.4", "exhaust connections: needs evidence"),
  ("T.5.2.1", "scatter shields on every exposed drivetrain part: needs evidence"),
  ("T.5.2.2.c", "the boxes reach low enough at both ends; that the shield's own ends do needs its shape as evidence"),
  ("T.5.2.2.d", "drawn parts checked; undrawn brake lines, hoses and wiring, and anything listed below the guard, need evidence"),
  ("T.5.2.5", "gaps between shield pieces: needs evidence"),
  ("T.5.2.7.a", "steel declared; the 2.66 mm thickness needs evidence"),
  ("T.5.2.7.d", "shield alignment under load: needs evidence"),
  ("T.5.2.9", "shield fasteners: needs evidence"),
  ("T.5.2.10.a", "finger guard coverage: needs evidence"),
  ("T.5.2.10.b", "finger guard material: needs evidence"),
  ("T.5.2.10.c", "finger guard openings: needs evidence"),
  ("T.3.1.8", "shielding of the Brake System: needs evidence"),
  ("IC.2.3.3.a", "intake supports to the engine: needs evidence"),
  ("IC.2.3.3.b", "intake supports to the Chassis: needs evidence"),
  ("IC.5.3.1.a", "Fuel Tank mounting: needs evidence"),
  ("IC.5.3.1.b", "Fuel Tank loads: needs evidence"),
  ("T.1.8", "fore-aft lines of sight checked; systems-check T.1.8.2 checks oblique ones, past a panel's edges"),
  ("T.1.7.1", "track debris kept out: needs evidence"),
  ("T.1.7.4", "gaps between the boxes checked; the gap along the panels' own edges needs evidence"),
  ("T.1.8.1", "separation of the Driver Harness: needs evidence"),
  ("T.1.8.3.a", "firewall material: needs evidence"), ("T.1.8.3.b", "firewall mounting: needs evidence"),
  ("T.1.8.4.a", "aluminum firewall layer, with lithium batteries: needs evidence"),
  ("T.1.8.4.b", "grounding of that layer, with lithium batteries: needs evidence"),
  ("T.1.8.6.a", "bottom edges checked; other edges, joints, pass throughs and seals, and any slot listed, need evidence"),
  ("T.1.8.6.b", "overlap and sealing of firewall panels: needs evidence"),
  ("T.1.8.6.c", "firewall seals not stressed: needs evidence"),
  ("T.1.8.6.d", "grommets at pass throughs: needs evidence"),
  ("T.1.8.6.e", "rating of firewall seals and adhesives: needs evidence")]

def evidenceOnly : List String := evidenceNotes.map (·.1)

/-- Rules that wait for parts of the car the layout does not have yet. -/
def layoutRows : List Row := [
  ⟨"F.5.6.4", .notYetFormalised, "helmet clear of the hoop lines: waits for the roll hoops"⟩,
  ⟨"T.1.5.1", .notYetFormalised, "seat height: waits for the side impact structure"⟩,
  ⟨"F.8.5.6.a", .notYetFormalised, "attenuator height: waits for the lower side impact structure"⟩,
  ⟨"F.8.6.3.b", .notYetFormalised, "pedal clearance to the bulkhead structure: waits for the front bulkhead"⟩,
  ⟨"F.8.4.3", .notYetFormalised, "bulkhead brace: waits for the front bulkhead"⟩,
  ⟨"T.1.4.4", .notYetFormalised, "controls below the Front Hoop top: waits for the Front Hoop"⟩,
  ⟨"T.9.2.1", .notYetFormalised, "battery below the shoulder belt mount: waits for the harness mounts"⟩,
  ⟨"T.9.3.1.b", .notYetFormalised, "master switch near the Main Hoop: waits for the Main Hoop"⟩,
  ⟨"IC.1.2", .notYetFormalised, "intake location: waits for the hoops that bound the allowed space"⟩,
  ⟨"V.1.4", .notYetFormalised, "ground clearance: needs the frame (--frame)"⟩,
  ⟨"V.3.2", .notYetFormalised, "steering rules other than V.3.2.4.a and V.3.2.5: not formalised yet"⟩
]

/-- Rule text for ids outside the F and V.1 extract (2027 rules, verbatim). -/
def layoutTexts : List (String × String) := [
  ("T.3.4.2.c", "Mounted between the wheel centerline and driver’s shoulder level vertically and approximately " ++
    "on vehicle centerline laterally."),
  ("T.9.3.1.a", "On the driver’s right hand side of the vehicle"),
  ("T.9.3.1.c", "At the driver's shoulder height"),
  ("T.9.3.1.b", "In proximity to the Main Hoop"),
  ("T.2.5.4.a", "With an Upright Driving Position: The Lap Belt Side View Angle must be between 45° and 65° to " ++
    "the horizontal."),
  ("T.2.5.5", "With a Reclined Driving Position, the Lap Belt Side View Angle must be between 60° and 80° to " ++
    "the horizontal."),
  ("T.1.1", "The template shown below must pass through the cockpit opening. The template will be held " ++
    "horizontally, parallel to the ground, and inserted vertically from a height above any Primary Structure or " ++
    "bodywork that is between the Front Hoop and the Main Hoop until it meets the two of: Has passed 25 mm below " ++
    "the lowest point of the top of the Side Impact Structure; Is less than or equal to 320 mm above the lowest " ++
    "point in the cockpit"),
  ("T.1.2", "The cockpit must have a free internal cross section. The template shown below must pass through the " ++
    "cockpit. The template will be held vertically and inserted into the cockpit opening rearward of the rearmost " ++
    "portion of the steering column, then passed horizontally through the cockpit to a point 100 mm rearwards of " ++
    "the face of the rearmost pedal when in the inoperative position"),
  ("V.3.2.4.a", "The steering system must have positive steering stops that prevent the steering linkages from " ++
    "locking up (the inversion of a four bar linkage at one of the pivots). The stops: Must prevent the wheels and " ++
    "tires from contacting suspension, bodywork, or Chassis during the track events"),
  ("V.1.4.2.a", "There must be an opening for measuring the ride height at that point without removing " ++
    "aerodynamic devices"),
  ("IC.2.4.1", "All airflow to the engine(s) must pass through a single circular restrictor in the intake system."),
  ("IC.2.4.2", "The only permitted sequence of components is: For naturally aspirated engines, the sequence must " ++
    "be: throttle body, restrictor, and engine. For turbocharged or supercharged engines, the sequence must be: " ++
    "restrictor, compressor, throttle body, engine."),
  ("IC.2.4.3", "The maximum restrictor diameters at any time during the competition are: Gasoline fueled vehicles " ++
    "20.0 mm; E85 fueled vehicles 19.0 mm"),
  ("IC.3.1.1", "The vehicle must have a carburetor or throttle body. The carburetor or throttle body may be of any " ++
    "size or design. Boosted applications must not use carburetors."),
  ("V.3.2.5", "Steering system free play must be less than seven degrees (7°) total measured at the steering wheel"),
  ("T.2.5.4.b", "With an Upright Driving Position: The centerline of the Lap Belt at the seat bottom should be " ++
    "between 0 – 75 mm forward of the seat back to seat bottom junction."),
  ("VE.2.1.2.d", "The Jacking Point must be: Oriented laterally and perpendicular to the centerline of the vehicle"),
  ("VE.2.1.2.e", "The Jacking Point must be: Made from round, 25 - 30 mm OD aluminum or steel tube"),
  ("VE.2.1.2.f", "The Jacking Point must be: Exposed around the lower 180° of its circumference over a minimum " ++
    "length of 280 mm"),
  ("VE.2.1.2.g", "The Jacking Point must be: Access from the rear of the tube must be unobstructed for 300 mm or " ++
    "more of its length"),
  ("VE.2.1.2.h", "The Jacking Point must be: The height of the tube must give 75 mm minimum clearance from the " ++
    "bottom of the tube to the ground"),
  ("VE.2.1.2.i", "The Jacking Point must be: When the vehicle is raised to where the bottom of the tube is 200 mm " ++
    "above ground, the wheels do not touch the ground when they are in full rebound"),
  ("IC.7.2.2.a", "The Exhaust Outlet(s) must be: No more than 45 cm aft of the centerline of the rear axle"),
  ("IC.7.2.2.b", "The Exhaust Outlet(s) must be: No more than 60 cm above the ground."),
  ("F.8.6.1", "The only items permitted forward of the Anti Intrusion Plate in front view are the Impact " ++
    "Attenuator, fastener heads, and light bodywork / nosecones"),
  ("F.9.1.1.a", "These components must be in the Primary Structure (F.1.10): Any part of the Fuel System that " ++
    "is below the Upper Side Impact Structure"),
  ("F.9.1.1.b", "Parts of the Fuel Tank other than the Fuel Filler Neck and Sight Tube above the Upper Side " ++
    "Impact Structure IC.1.2"),
  ("F.9.1.2", "In side view, any portion of the Fuel System must not project below the lower surface of the chassis"),
  ("IC.5.4.1", "All Fuel Tanks must have a Fuel Filler Neck which must be: Minimum 35 mm inner diameter at any " ++
    "point between the Fuel Tank and the Fuel Filler cap"),
  ("IC.5.4.2.a", "The portion of the Fuel Filler Neck nearest to the Fuel Filler cap must be: Minimum 125 mm " ++
    "vertical height above the top level of the Fuel Tank"),
  ("IC.5.4.2.b", "The portion of the Fuel Filler Neck nearest to the Fuel Filler cap must be: Angled no more " ++
    "than 30° from the vertical"),
  ("IC.5.4.3", "The Fuel Filler Neck must be accompanied by a clear fuel resistant sight tube for reading the " ++
    "fuel level which must be: Visible vertical height 125 mm minimum; Inside diameter 6 mm minimum; Above the " ++
    "top surface of the Fuel Tank"),
  ("T.3.1.3", "The Brake System must have two independent hydraulic circuits A leak or failure at any point " ++
    "in the Brake System must maintain effective brake power on minimum two wheels"),
  ("T.3.1.4", "Each hydraulic circuit must have its own fluid reserve using separate reservoirs or an OEM style " ++
    "reservoir"),
  ("T.3.1.9", "In side view any portion of the Brake System that is mounted on the sprung part of the vehicle " ++
    "must not project below the lower surface of the chassis"),
  ("T.2.6.1", "From the driver’s shoulders rearwards to the mounting point or structural guide, the Shoulder " ++
    "Belt Side View Angle must be between 10° above the horizontal and 20° below the horizontal."),
  ("T.2.6.2", "The Shoulder Belt Mount Spacing must be between 175 mm and 235 mm, center to center"),
  ("T.2.6.3.a", "The Shoulder Belts must attach by one of the four: a. Wrap around the Shoulder Harness " ++
    "Mounting bar"),
  ("T.2.7.2.a", "The Anti-Submarine Belts of a 6 point harness must mount in one of the two: a. With the belts " ++
    "going vertically down from the groin, or with an Anti-Submarine Belt Side View Angle maximum 20° rearwards"),
  ("T.2.4.1", "The Lap Belt, Shoulder Belts and Anti-Submarine Belt(s) must be securely mounted in the Primary " ++
    "Structure Envelope"),
  ("T.1.4.4", "All Vehicle Controls must stay below the top-most point of the Front Hoop in any operational position"),
  ("T.1.5.1", "The Driver’s Seat must be protected by one of the two: a. In side view, the lowest point of any " ++
    "Driver’s Seat must be no lower than the upper surface of the lowest structural tube or equivalent b. A " ++
    "longitudinal tube (or tubes) that meets the requirements for Side Impact tubing (F.3.2.1.e), passing " ++
    "underneath the lowest point of the Driver Seat."),
  ("T.9.2.1", "All Low Voltage Batteries and onboard power supplies must be fully and securely mounted in the " ++
    "chassis structure below the height of the Shoulder Belt Mount T.2.6 This chassis structure must be " ++
    "sufficient for suspension mounting"),
  ("IC.1.2", "All parts of the engine air system and fuel control, delivery and storage systems (including the " ++
    "throttle or carburetor, and the complete air intake system, including the air cleaner and any air boxes) " ++
    "must lie in the Tire Surface Envelope F.1.14"),
  ("T.1.8", "A Firewall(s) must separate the driver compartment from: all components of the Fuel System, " ++
    "the engine oil, the liquid cooling systems, any lithium batteries (T.1.8.1.a). The Firewall must extend " ++
    "so that any point on the driver's body less than 100 mm above the bottom of the helmet must not be " ++
    "in direct line of sight with any part given in T.1.8.1 (T.1.8.2)"),
  ("T.1.7.1", "All vehicles must have a Floor Closeout to prevent track debris from entering"),
  ("T.1.7.2", "The Floor Closeout must extend from the foot area to the firewall"),
  ("T.1.7.3", "The panel(s) must be made of a solid, non brittle material"),
  ("T.1.7.4", "If multiple panels are used, gaps between panels must not exceed 3 mm"),
  ("T.1.8.1", "A Firewall(s) must separate the driver compartment and any portion of the Driver Harness from: All " ++
    "components of the Fuel System, the engine oil, the liquid cooling systems, any lithium batteries (T.1.8.1.a)"),
  ("T.1.8.3.a", "Any Firewall must: Be a non permeable surface made from a rigid, Nonflammable Material"),
  ("T.1.8.3.b", "Any Firewall must: Be mounted tightly"),
  ("T.1.8.4.a", "For EV or if batteries or battery packs with lithium chemistry are used: The Firewall or the part of " ++
    "the Firewall on the side towards the battery and/or Tractive System must be: Made of aluminum. The Firewall layer " ++
    "itself must not be aluminum tape."),
  ("T.1.8.4.b", "For EV or if batteries or battery packs with lithium chemistry are used: The Firewall or the part of " ++
    "the Firewall on the side towards the battery and/or Tractive System must be: Grounded, refer to EV.7.7 Grounding"),
  ("T.1.8.6.a", "Any Firewall must seal completely against the passage of fluids (the Firewall itself, joints, edges, " ++
    "any pass throughs and Floor Closeout)"),
  ("T.1.8.6.b", "Firewalls that have multiple panels must overlap and be sealed at the joints"),
  ("T.1.8.6.c", "Sealing between Firewalls must not be a stressed part of the Firewall"),
  ("T.1.8.6.d", "Grommets must be used to seal any pass through for wiring, cables, Pressurized Systems, etc"),
  ("T.1.8.6.e", "Any seals or adhesives used with the Firewall must be rated for the application environment"),
  ("T.2.8", "Head Restraint: within 25 mm of the helmet back (T.2.8.6.a), contact point ≥ 50 mm from every " ++
    "edge (T.2.8.6.b), ≥ 38 mm thick (T.2.8.7.b), ≥ 150 mm wide (T.2.8.7.c), ≥ 280 mm tall (T.2.8.7.d)"),
  ("IC.2.2", "Any portion of the air intake system that is less than 350 mm above the ground must be " ++
    "shielded from side or rear impacts by structure built per F.6.4"),
  ("IC.9.4.2", "The Cockpit Main Switch must be adjacent to the Steering Wheel"),
  ("V.3.1.1", "The vehicle must have usable minimum wheel travel of 50 mm, front and rear, with a driver seated"),
  ("T.7.1.2", "No power device may be used to move or remove air from under the vehicle. Power ground effects are strictly prohibited"),
  ("T.7.1.3", "All Aerodynamic Devices must meet: a. The mounting system provides sufficient rigidity in the static condition b. The Aerodynamic Devices do not oscillate or move excessively when the vehicle is moving. Refer to IN.6.2"),
  ("T.7.1.4", "All forward facing edges that could contact a pedestrian (wings, end plates, and undertrays) must have a minimum radius of 5 mm for all horizontal edges and 3 mm for vertical edges This may be the radius of the edges themselves, or additional permanently attached pieces designed to meet this requirement"),
  ("T.7.1.5", "Other edges that a person may touch must not be sharp"),
  ("T.7.2.3", "Bodywork must not contain openings into the cockpit from the front of the vehicle back to the Main Hoop or Firewall. The cockpit opening and minimal openings around the front suspension components are permitted."),
  ("T.7.2.4", "All forward facing edges on the Bodywork that could contact people, including the nose, must have forward facing radii minimum 38 mm. This minimum radius must extend 45° or more relative to the forward direction, along the top, sides and bottom of all affected edges."),
  ("T.7.4", "Any part of any Aerodynamic Device or Bodywork must meet V.1.1 and V.1.4.1"),
  ("T.7.5", "In plan view, any part of any Aerodynamic Device must be: a. No more than 700 mm forward of the fronts of the front tires b. No more than 250 mm rearward of the rear of the rear tires"),
  ("T.7.6", "In plan view, any part of any Aerodynamic Device must be: (T.7.6.1) when forward of the centerline of the front wheel axles: inboard of two vertical planes parallel to the centerline of the chassis touching the outside of the front tires at the height of the hubs; (T.7.6.2) when between the centerlines of the front and rear wheel axles: inboard of a line drawn connecting the outer surfaces of the front and rear tires at the height of the wheel centers; (T.7.6.3) when rearward of the centerline of the rear wheel axles: in the Rear Aerodynamic Zone"),
  ("T.7.7.1", "Any part of any Aerodynamic Device that is located: a. In the Rear Aerodynamic Zone must be no higher than 1200 mm above the ground b. Outside of the Rear Aerodynamic Zone must be no higher than 500 mm above the ground c. Forward of the centerline of the front wheel axles and outboard of two vertical planes parallel to the centerline of the chassis touching the inner surface of the front tires at the height of the hubs must be no higher than 250 mm above the ground"),
  ("T.7.7.2", "Bodywork height is not restricted when the Bodywork is located: • Between the transverse vertical planes positioned at the front and rear axle centerlines • Between two vertical fore and aft planes 400 mm outboard from the centerline on each side of the vehicle"),
  ("IC.9.1.1", "The Shutdown Circuit consists of these components: a. Primary Master Switch IC.9.3 b. Cockpit Main Switch IC.9.4 c. (ETC Only) Brake System Plausibility Device (BSPD) IC.4.8 d. Brake Overtravel Switch (BOTS) T.3.3 e. Inertia Switch (if used) T.9.4"),
  ("IC.9.1.2", "The team must be able to demonstrate all features and functions of the Shutdown Circuit and components at Technical Inspection"),
  ("IC.9.1.3", "The international electrical symbol (a red spark on a white edged blue triangle) must be near the Primary Master Switch and the Cockpit Main Switch."),
  ("IC.9.2.1", "The Shutdown Circuit must Open upon operation of, or detection from any of the components listed in IC.9.1.1"),
  ("IC.9.2.2.a", "Stop the engine"),
  ("IC.9.2.2.b", "Disconnect power to the: - Fuel Pump(s) - Ignition - (ETC only) Electronic Throttle IC.4.1.1"),
  ("IC.9.3.2.a", "Disconnect power to ALL electrical circuits, including the battery, alternator, lights, fuel pump(s), ignition and electrical controls. All battery current must flow through this switch"),
  ("IC.9.3.2.b", "Be direct acting, not act through a relay or logic."),
  ("IC.9.4.1.a", "Be a push-pull or push-rotate emergency stop switch (pushing the button is the OFF position)"),
  ("IC.9.4.1.b", "Have a diameter of 24 mm minimum"),
  ("T.3.3.2.a", "Be a mechanical single pole, single throw (two position) switch (push-pull, push-rotate or flip type)"),
  ("T.3.3.2.b", "Hold if operated to the OFF position"),
  ("T.3.3.3", "Operation of the BOTS to the OFF position must Open the Shutdown Circuit IC.9.2.2 / EV.8.2.2"),
  ("T.3.3.4", "The driver must not be able to reset the BOTS"),
  ("T.3.3.5", "The BOTS circuit must be implemented with analog components, not using programmable logic controllers, engine control units, or similar functioning digital controllers"),
  ("T.9.4.1", "Inertia Switch Requirement - (EV) Must have an Inertia Switch - (IC) Should have an Inertia Switch"),
  ("T.9.4.2", "The Inertia Switch must be: a. A resettable automotive crash sensor b. Mechanically and rigidly attached to the vehicle c. Removable to test functionality"),
  ("T.9.4.3.a", "Must trigger due to a longitudinal impact load which decelerates the vehicle at between 8 g and 11 g depending on the duration of the deceleration"),
  ("T.9.4.3.b", "Must Open the Shutdown Circuit IC.9.2.2 / EV.8.2.2 if triggered"),
  ("T.9.4.3.c", "Must latch until manually reset"),
  ("T.5.5.1", "Any cooling or lubrication system must be sealed to prevent leakage"),
  ("T.5.5.2", "The vehicle must be capable of being tilted to a 45° angle without leaking fluid of any type."),
  ("T.5.5.3", "Flammable liquid and vapors or other leaks must not collect or contact the driver"),
  ("T.5.5.4", "Two holes of minimum diameter 25 mm each must be provided in the structure or belly pan at the locations: a. The lowest point of the chassis b. Rearward of the driver position, forward of a fuel tank or other liquid source c. If the lowest point of the chassis obeys T.5.5.4.b, then only one set of holes T.5.5.4.a is necessary"),
  ("T.5.5.5", "Absorbent material and open collection devices (regardless of material) are prohibited in compartments containing engine, drivetrain, exhaust and fuel systems below the highest point on the exhaust system."),
  ("T.5.6.1", "The vehicle must have separate containers (catch cans) to retain fluids from any vents from the powertrain systems"),
  ("T.5.6.2.a", "Able to hold boiling water without deformation"),
  ("T.5.6.2.b", "Located rearwards of the Firewall below the driver’s shoulder level"),
  ("T.5.6.2.c", "Positively retained, using no tie wraps or tape"),
  ("T.5.6.3", "Catch cans for the engine coolant system and engine lubrication system must have a minimum capacity of 10% of the fluid being contained or 0.9 liter, whichever is higher"),
  ("T.5.6.4", "Catch cans for any vent on other systems containing liquid lubricant or coolant, including a differential, gearbox, or electric motor, must have a minimum capacity of 10% of the fluid being contained or 0.5 liter, whichever is higher"),
  ("T.5.6.5", "Any catch can on the cooling system must vent through a hose with a minimum internal diameter of 3 mm down to the bottom levels of the Chassis."),
  ("T.1.6.1", "When seated in the driving position, sufficient heat insulation must be provided to make sure that the driver will not contact any metal or other materials which may become heated to a surface temperature above 60°C"),
  ("T.1.6.3", "The design must address all three types of heat transfer between the heat source (examples include but are not limited to: exhaust pipe, coolant hose/tube, Tractive System) and a place that the driver could contact (including seat or floor): a. Conduction Isolation by one of the two: - No direct contact between the heat source and the place the driver could contact - A heat resistant, conduction isolation material with a minimum thickness of 8 mm between the heat source and the panel b. Convection Isolation by a minimum air gap of 25 mm between the heat source and the panel c. Radiation Isolation by one of the two: - A solid metal heat shield with a minimum thickness of 0.4 mm - Reflective foil or tape when combined with conduction insulation"),
  ("IC.7.1.1", "The exhaust system must be separated from any of these components by means given in T.1.6.3: a. Flammable materials, including the fuel and fuel system, the oil and oil system b. Thermally sensitive components, including brake lines, composite materials, and batteries"),
  ("IC.7.2.1", "The exhaust must be routed to prevent the driver from fumes at any speed considering the draft of the vehicle"),
  ("IC.7.2.3", "Any exhaust components (headers, mufflers, etc.) that protrude from the side of the body in front of the Main Hoop must be shielded to prevent contact by persons approaching the vehicle or a driver exiting the vehicle"),
  ("IC.7.2.4", "Fibrous/absorbent material, (such as header wrap), must not be used on the outside of an exhaust manifold or exhaust system."),
  ("IC.7.3.2", "Manually adjustable tuning devices must require tools to change"),
  ("IC.7.4", "Crankcase breathers that pass through the oil catch tank(s) to exhaust systems, or vacuum devices that connect directly to the exhaust system, are prohibited."),
  ("T.5.2.1", "Exposed high speed final drivetrain equipment such as Continuously Variable Transmissions (CVTs), sprockets, gears, pulleys, torque converters, clutches, belt drives, clutch drives and electric motors, must be fitted with scatter shields to contain drivetrain parts during radial failure"),
  ("T.5.2.2.a", "Be made with solid material (not perforated)"),
  ("T.5.2.2.b", "Cover the chain or belt from the drive sprocket to the driven sprocket/chain wheel/belt or pulley"),
  ("T.5.2.2.c", "Start and end no higher than parallel to the lowest point of the chain wheel/belt/pulley:"),
  ("T.5.2.2.d", "Cover the bottom of the chain or belt or rotating component when fuel, brake lines T.3.1.8, control, pressurized, electrical components are located below"),
  ("T.5.2.5", "Scatter shields may have multiple pieces. Any gaps must be small (< 3 mm)"),
  ("T.5.2.7.a", "Be made of 2.66 mm (0.105 inch) minimum thickness steel (no alternatives are permitted)"),
  ("T.5.2.7.b", "Have a minimum width equal to three times the width of the chain"),
  ("T.5.2.7.c", "Be centered on the center line of the chain"),
  ("T.5.2.7.d", "Stay aligned with the chain under all conditions"),
  ("T.5.2.9", "Attachment Fasteners - All fasteners attaching scatter shields and guards must be 6 mm or 1/4” minimum diameter Critical Fasteners, see T.8.2"),
  ("T.5.2.10.a", "Must cover any drivetrain parts that spin while the vehicle is stationary with the engine running."),
  ("T.5.2.10.b", "Must be made of material sufficient to resist finger forces."),
  ("T.5.2.10.c", "Mesh or perforated material may be used but must prevent the passage of a 12 mm diameter object through the guard."),
  ("T.3.1.8", "The Brake System must be protected with scatter shields from failure of the drive train (see T.5.2) or from minor collisions."),
  ("IC.2.3.3.a", "Supports to the engine must be rigid"),
  ("IC.2.3.3.b", "Supports to the Chassis must incorporate some isolation for engine movement and chassis flex"),
  ("IC.5.3.1.a", "Be securely attached to the vehicle structure. The mounting method must not let chassis flex to load the Fuel Tank."),
  ("IC.5.3.1.b", "Not carry any structural loads; from Roll Hoops, suspension, engine or gearbox mounts")
]

def layoutText (id : String) : String :=
  match layoutTexts.lookup id with
  | some t => t
  | none => ruleText id

/-- Ids reported, in order: the checked rules, then those waiting. A waiting row
is dropped once a check covers it (with the frame, F.5.6.4 by F.5.6.4.a–c). -/
def layoutIds (checks : List CheckEntry) : List String :=
  let ids := (checks.map (·.id)).eraseDups
  ids ++ (layoutRows.map (·.pattern)).filter fun p => !ids.any (fun i => i == p || i.startsWith (p ++ "."))

/-- How a check is run on a design: its verdict and its findings. -/
abbrev Look := CheckEntry → Design → Tri × List Finding
def lookPlain : Look := fun c d => (c.decide d, c.explain d)

def readingWith (look : Look) (d : Design) (c : CheckEntry) : ReadingResult :=
  let r := look c d
  { entry := c, verdict := r.1, findings := r.2 }

def evaluateLayoutRule (checks : List CheckEntry) (d : Design) (id : String) (look : Look := lookPlain) : RuleResult :=
  let checks := checks.filter (·.id == id)
  if !checks.isEmpty then
    let rs := checks.map (readingWith look d)
    if evidenceOnly.contains id && !rs.any (·.verdict == .no) then
      { id, text := layoutText id, status := .needsEvidence, note := (evidenceNotes.lookup id).getD "",
        readings := rs }
    else { id, text := layoutText id, status := combine rs, note := "", readings := rs }
  else
    let note := ((layoutRows.find? (·.pattern == id)).map (·.note)).getD ""
    { id, text := layoutText id, status := .notYetFormalised, note, readings := [] }

/-- The frame's nodes, members, steering wheel and certificates, with the
layout's wheels, driver template, parts and points. -/
def mergeFrame (frame layout : Design) : Design :=
  { frame with wheels := layout.wheels, driverTemplate := layout.driverTemplate,
               parts := layout.parts, points := layout.points,
               chain := layout.chain, wheelTravel := layout.wheelTravel, circuit := layout.circuit,
               systems := layout.systems }

/-- The results of `ev` on the design as exported and, unless `strict`, under the frame's input
assumptions (A-FRONT-PLANE, A-LEVEL-TUBE, A-LATERAL-PLANE), as in `fsae-check`. -/
def evaluateWith (ev : Design → List RuleResult) (scope : String) (d : Design) (strict : Bool) : Run :=
  let frontMoves := frontMoves d
  let levelMoves := levelMoves (frontSnapHoops d)
  let moves := bendMoves (levelSnap (frontSnapHoops d))
  let lit := ev d
  let base : Run := { strict, frontMoves, moves, levelMoves, applied := false, rejected := [], rules := lit, scope }
  if strict || (moves.isEmpty && frontMoves.isEmpty && levelMoves.isEmpty) then base
  else
    let d' := idealise d
    let errs := diagnose d'
    if !errs.isEmpty then { base with rejected := errs }
    else { base with applied := true, rules := mergeIdealised base.ids lit (ev d') }

/-- A layout run, with or without a frame. F.8.5.7.a depends on
A-PLATE-ON-BULKHEAD when the design has no Front Bulkhead (`--strict` reports it
undetermined instead). With a frame, the frame's input assumptions
(A-FRONT-PLANE, A-LATERAL-PLANE) apply as in `fsae-check`. -/
def evaluateLayout (d : Design) (strict : Bool) (frame : Bool := false) (look : Look := lookPlain) : Run :=
  let checks := if frame then layoutFrameChecks else layoutChecks
  let ids := layoutIds checks
  let run := evaluateWith (fun x => ids.map (evaluateLayoutRule checks x · look))
    (if frame then "the car layout and frame" else "the car layout") d strict
  if !(d.withRole .frontBulkhead).isEmpty then run
  else
    { run with
      rules := run.rules.map fun r =>
        if r.id != "F.8.5.7.a" then r
        else if strict then
          { r with status := .undetermined, readings := [],
                   note := s!"the design has no Front Bulkhead; --strict does not apply {plateOnBulkheadId}" }
        else { r with assumptions := r.assumptions ++ [plateOnBulkheadId], asExported := some .undetermined },
      notes := [(plateOnBulkheadId, plateOnBulkheadStatement)] }

end Fsae
