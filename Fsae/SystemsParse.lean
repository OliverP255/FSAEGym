import Fsae.Layout
import Fsae.Rules.Lines

/-! # Reading `systems.json` (format `fsae-car-systems` v1) and running its checks -/

namespace Fsae.Layout
open Lean Fsae.Parse

def lineSystems : List (String × LineSystem) :=
  [("brakeFront", .brakeFront), ("brakeRear", .brakeRear), ("fuelSupply", .fuelSupply), ("fuelReturn", .fuelReturn),
   ("fuelVent", .fuelVent), ("coolant", .coolant), ("coolantVent", .coolantVent), ("oilVent", .oilVent),
   ("throttleCable", .throttleCable), ("clutchCable", .clutchCable), ("wiring", .wiring)]
def lineConstructions : List (String × LineConstruction) :=
  [("steelTube", .steelTube), ("stainlessBraidedPtfe", .stainlessBraidedPtfe), ("metalBraidedHose", .metalBraidedHose),
   ("reinforcedRubberHose", .reinforcedRubberHose), ("rubberHose", .rubberHose), ("plasticTube", .plasticTube),
   ("steelBowdenCable", .steelBowdenCable), ("sheathedCopperCable", .sheathedCopperCable),
   ("other", .other)]
def lineFittings : List (String × LineFittings) :=
  [("threaded", .threaded), ("barbed", .barbed), ("beadedTube", .beadedTube), ("connector", .connector),
   ("other", .other)]
def lineClamps : List (String × LineClamps) :=
  [("fuelLine", .fuelLine), ("constantTension", .constantTension), ("wormGear", .wormGear), ("other", .other)]

def parseGrommet (path : String) (j : Json) : M Grommet := do
  let kvs ← fields path j
  expectKeys path kvs ["firewall", "at"] ["note"]
  return { firewall := ← field path kvs "firewall" asString, at_ := ← field path kvs "at" parseVec }

def parseLine (path : String) (j : Json) : M SystemLine := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "system", "odMm", "idMm", "construction", "path"]
    ["fittings", "clamps", "abrasionProtected", "grommets", "checkValve", "exitsOutsideBodywork", "securedToVehicle", "basis", "note"]
  let pts ← mapIdx s!"{path}.path" (← asArray s!"{path}.path" (← get path kvs "path")) parseVec
  if pts.length < 2 then throw s!"{path}.path: give at least two points"
  let od ← field path kvs "odMm" asRat
  let id ← field path kvs "idMm" asRat
  unless 0 < id && id < od do throw s!"{path}: idMm must be positive and less than odMm"
  let grommets ← match kvs.lookup "grommets" with
    | none => pure []
    | some g => do mapIdx s!"{path}.grommets" (← asArray s!"{path}.grommets" g) parseGrommet
  return { id := ← field path kvs "id" asString,
           system := ← field path kvs "system" (asEnum · "line system" (enumOf lineSystems) (lineSystems.map (·.1))),
           odMm := od, idMm := id,
           construction := ← field path kvs "construction"
             (asEnum · "construction" (enumOf lineConstructions) (lineConstructions.map (·.1))),
           fittings := ← optEnum path kvs "fittings" "fittings" lineFittings,
           clamps := ← optEnum path kvs "clamps" "clamps" lineClamps,
           abrasionProtected := ← optBool path kvs "abrasionProtected",
           path := pts, grommets, checkValve := ← optBool path kvs "checkValve" }

/-- Sections that are read. Any other section is named in the output, so that none is silently ignored. -/
def systemsSections : List String := ["lines"]
def systemsHeader : List String := ["format", "formatVersion", "source", "units", "note"]

def parseSystemsJson (j : Json) : M (Systems × List String) := do
  let kvs ← fields "$" j
  unless (← field "$" kvs "format" asString) == "fsae-car-systems" do throw "$.format: expected \"fsae-car-systems\""
  unless (← field "$" kvs "formatVersion" (asRat ·)) == 1 do throw "$.formatVersion: expected 1"
  let lines ← listOf kvs "lines" parseLine
  if let some dup := (lines.map (·.id)).find? (fun i => ((lines.map (·.id)).filter (· == i)).length > 1) then
    throw s!"lines: id {quote dup} is used more than once"
  let unread := (kvs.map (·.1)).filter fun k => !systemsSections.contains k && !systemsHeader.contains k
  return ({ lines }, unread)

def parseSystemsText (text : String) : Except (List String) (Systems × List String) := do
  match StrictJson.scan text with
  | .error e => throw [e]
  | .ok () => pure ()
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw [s!"invalid JSON: {e}"]
  match parseSystemsJson j with
  | .ok s => pure s
  | .error e => throw [e]

end Fsae.Layout

namespace Fsae

/-- Checks whose pass still needs evidence (a fail stays a fail). -/
def systemsNotes : List (String × String) := [
  ("T.1.6.3", "coolant lines checked; radiation shielding and other surfaces need evidence"),
  ("IC.7.1.1", "fuel, oil and brake lines checked; radiation shielding needs evidence"),
  ("IC.3.3.1.a", "smooth operation: needs evidence"), ("IC.3.3.1.b", "binding or sticking: needs evidence"),
  ("IC.3.3.1.c", "distance checked; that the cable is out of the exhaust stream needs evidence"),
  ("IC.3.3.1.d", "protection from the driver's foot: needs evidence"),
  ("IC.5.6.1", "fuel spill from the vents: needs evidence"),
  ("IC.5.6.2", "check valve declared; its fitting and function need evidence"),
  ("IC.5.7.1", "attachment of fuel lines: needs evidence"), ("IC.5.7.2", "shielding of fuel lines: needs evidence"),
  ("T.5.2.2.d", "drawn lines checked; anything listed below the guard, and undrawn lines, need evidence"),
  ("T.1.8.1.a", "drawn parts and lines checked; the firewall's cover of the section and lithium batteries need evidence"),
  ("T.1.8.6.d", "drawn lines checked; the grommets' sealing and undrawn lines need evidence")]

/-- Rule text for the ids the layout checker does not have (2027 rules, verbatim). -/
def systemsTexts : List (String × String) := [
  ("IC.3.3.1.a", "The throttle cable or rod must: Have smooth operation"),
  ("IC.3.3.1.b", "The throttle cable or rod must: Have no possibility of binding or sticking"),
  ("IC.3.3.1.c", "The throttle cable or rod must: Be minimum 50 mm from any exhaust system component and out of the exhaust stream"),
  ("IC.3.3.1.d", "The throttle cable or rod must: Be protected from being bent or kinked by the driver’s foot when it is " ++
    "operated by the driver or when the driver enters or exits the vehicle"),
  ("T.3.1.7", "Unarmored plastic brake lines are prohibited"),
  ("IC.5.6.1", "Venting systems for the fuel tank and fuel delivery system must not let fuel spill during hard cornering " ++
    "or acceleration"),
  ("IC.5.6.2", "All fuel vent lines must have a check valve to prevent fuel leakage when the tank is inverted"),
  ("IC.5.6.3", "All fuel vent lines must exit outside the bodywork"),
  ("IC.5.7.1", "Fuel lines must be securely attached to the vehicle and/or engine."),
  ("IC.5.7.2", "All fuel lines must be shielded from possible rotating equipment failure or collision damage."),
  ("IC.5.7.3", "Plastic fuel lines between the fuel tank and the engine (supply and return) are prohibited."),
  ("IC.5.7.4", "Any rubber fuel line or hose used must meet the two: a. The components over which the hose is clamped must " ++
    "have annular bulb or barbed fittings to retain the hose b. Clamps specifically designed for fuel lines must be used. " ++
    "These clamps have three features: a full 360° wrap, a nut and bolt system for tightening, and rolled edges to prevent " ++
    "the clamp cutting into the hose"),
  ("IC.5.7.5", "Worm gear type hose clamps must not be used on any fuel line."),
  ("IC.6.1.1", "Any Low Pressure flexible fuel lines must be one of: Metal braided hose with threaded fittings (crimped on " ++
    "or reusable); Reinforced rubber hose with some form of abrasion resistant protection"),
  ("T.1.8.1.a", "A Firewall(s) must separate the driver compartment and any portion of the Driver Harness from: All " ++
    "components of the Fuel System, the engine oil, the liquid cooling systems, any lithium batteries")]

def evaluateSystemsRule (d : Design) (id : String) : RuleResult :=
  let rs := (systemsChecks.filter (·.id == id)).map fun c => { entry := c, verdict := c.decide d, findings := c.explain d }
  let text := (systemsTexts.lookup id).getD (layoutText id)
  match systemsNotes.lookup id with
  | some note =>
    if rs.any (·.verdict == .no) then { id, text, status := combine rs, note := "", readings := rs }
    else { id, text, status := .needsEvidence, note, readings := rs }
  | none => { id, text, status := combine rs, note := "", readings := rs }

def evaluateSystems (d : Design) (strict : Bool) : Run :=
  evaluateWith (fun x => ((systemsChecks.map (·.id)).eraseDups).map (evaluateSystemsRule x)) "the car systems" d strict

end Fsae
