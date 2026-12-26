import Fsae.Layout
import Fsae.Rules.BrakeSystem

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

def partUses : List (String × PartUse) :=
  [("suspension", .suspension), ("steering", .steering), ("brake", .brake), ("brakePedal", .brakePedal),
   ("lapBelt", .lapBelt), ("shoulderBelt", .shoulderBelt), ("antiSubmarineBelt", .antiSubmarineBelt),
   ("harnessBracket", .harnessBracket), ("seat", .seat), ("headRestraint", .headRestraint), ("fuelRail", .fuelRail),
   ("intake", .intake), ("scatterShield", .scatterShield), ("engineMount", .engineMount), ("drivetrain", .drivetrain),
   ("primaryStructure", .primaryStructure), ("impactAttenuator", .impactAttenuator), ("other", .other)]
def gradeStandards : List (String × GradeStandard) :=
  [("metricClass", .metricClass), ("SAE", .SAE), ("AN", .AN), ("MS", .MS), ("other", .other)]
def fastenerHeads : List (String × FastenerHead) :=
  [("hex", .hex), ("socketCap", .socketCap), ("buttonHead", .buttonHead), ("flatHead", .flatHead), ("torx", .torx), ("other", .other)]
def fastenerLockings : List (String × FastenerLocking) :=
  [("safetyWire", .safetyWire), ("cotterPin", .cotterPin), ("prevailingTorqueNut", .prevailingTorqueNut),
   ("nylonLockNut", .nylonLockNut), ("allMetalLockNut", .allMetalLockNut), ("lockWasher", .lockWasher),
   ("nylonPatchBolt", .nylonPatchBolt), ("threadLocker", .threadLocker), ("none", .none), ("other", .other)]
def shearKinds : List (String × ShearKind) := [("single", .single), ("double", .double)]
def bracketAttachments : List (String × BracketAttachment) := [("welded", .welded), ("bolted", .bolted), ("other", .other)]
def jointKinds : List (String × JointKind) :=
  [("rodEnd", .rodEnd), ("sphericalBearing", .sphericalBearing), ("clevis", .clevis), ("welded", .welded), ("other", .other)]
def jointMountings : List (String × JointMounting) :=
  [("doubleShear", .doubleShear), ("singleShear", .singleShear), ("other", .other)]
def beltAttachments : List (String × BeltAttachment) :=
  [("boltToTab", .boltToTab), ("boltThroughInsert", .boltThroughInsert), ("clipToEye", .clipToEye),
   ("wrapAroundBar", .wrapAroundBar), ("wrapAroundTube", .wrapAroundTube), ("other", .other)]

def enumField (path : String) (kvs : List (String × Json)) (k : String) (pairs : List (String × α)) : M α :=
  field path kvs k (asEnum · k (enumOf pairs) (pairs.map (·.1)))
/-- A number, or none when the key is absent or null. -/
def optNum (path : String) (kvs : List (String × Json)) (k : String) : M (Option Rat) :=
  match kvs.lookup k with
  | none | some .null => pure none
  | some j => some <$> asRat s!"{path}.{k}" j
def positive (path : String) (kvs : List (String × Json)) (k : String) : M Rat := do
  let r ← field path kvs k asRat
  unless 0 < r do throw s!"{path}.{k}: must be positive"
  return r

def parseFastener (path : String) (j : Json) : M Fastener := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "use", "count", "diameterMm", "gradeStandard", "grade", "head", "locking"]
    ["countersunk", "lockingVisible", "maxTemperatureC", "threadsBeyondNut", "manufacturerDiameterMm", "lengthMm", "shear",
     "shouldered", "basis", "note"]
  return { id := ← field path kvs "id" asString, use := ← enumField path kvs "use" partUses,
           count := ← positive path kvs "count", diameterMm := ← positive path kvs "diameterMm",
           standard := ← enumField path kvs "gradeStandard" gradeStandards, grade := ← field path kvs "grade" asString,
           head := ← enumField path kvs "head" fastenerHeads, countersunk := ← optBool path kvs "countersunk",
           locking := ← enumField path kvs "locking" fastenerLockings, lockingVisible := ← optBool path kvs "lockingVisible",
           maxTemperatureC := ← optNum path kvs "maxTemperatureC", threadsBeyondNut := ← optNum path kvs "threadsBeyondNut",
           manufacturerDiameterMm := ← optNum path kvs "manufacturerDiameterMm" }

def parseBracket (path : String) (j : Json) : M Bracket := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "use", "shear", "platesPerBracket", "thicknessMm", "holeMm", "edgeDistanceMm", "widthMm", "baseMm", "attachment"]
    ["count", "beltsPerBracket", "yieldWeldedMPa", "ultimateWeldedMPa", "weldedBothSides", "boltCount", "armMm", "material",
     "requiredLoadN", "edgesRadiused", "alignedWithBelt", "at", "onMember", "basis", "note"]
  return { id := ← field path kvs "id" asString, use := ← enumField path kvs "use" partUses,
           belts := ← optNum path kvs "beltsPerBracket", shear := ← enumField path kvs "shear" shearKinds,
           plates := ← positive path kvs "platesPerBracket", thicknessMm := ← positive path kvs "thicknessMm",
           holeMm := ← positive path kvs "holeMm", edgeDistanceMm := ← positive path kvs "edgeDistanceMm",
           widthMm := ← positive path kvs "widthMm", baseMm := ← positive path kvs "baseMm",
           yieldMPa := ← optNum path kvs "yieldWeldedMPa", ultimateMPa := ← optNum path kvs "ultimateWeldedMPa",
           attachment := ← enumField path kvs "attachment" bracketAttachments,
           weldedBothSides := ← optBool path kvs "weldedBothSides", boltCount := ← optNum path kvs "boltCount" }

def parseLinkEnd (path : String) (j : Json) : M LinkEnd := do
  let kvs ← fields path j
  expectKeys path kvs ["joint", "mounting"] ["threadMm", "staticLoadN", "jamNut", "captureOdMm", "housingIdMm", "note"]
  return { joint := ← enumField path kvs "joint" jointKinds, mounting := ← enumField path kvs "mounting" jointMountings,
           jamNut := ← optBool path kvs "jamNut", captureOdMm := ← optNum path kvs "captureOdMm",
           housingIdMm := ← optNum path kvs "housingIdMm" }

def parseLink (path : String) (j : Json) : M SystemLink := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "system", "from", "to", "ends"]
    ["odMm", "wallMm", "material", "compressionN", "tensionN", "bucklingN", "yieldN", "basis", "note"]
  return { id := ← field path kvs "id" asString, use := ← enumField path kvs "system" partUses,
           a := ← field path kvs "from" parseVec, b := ← field path kvs "to" parseVec,
           ends := ← mapIdx s!"{path}.ends" (← asArray s!"{path}.ends" (← get path kvs "ends")) parseLinkEnd }

def wheelNames : List (String × WheelPosition) := [("FL", .FL), ("FR", .FR), ("RL", .RL), ("RR", .RR)]
def brakeControls : List (String × BrakeControl) := [("singlePedal", .singlePedal), ("other", .other)]
def pedalMaterials : List (String × PedalMaterial) := [("steel", .steel), ("aluminum", .aluminum), ("titanium", .titanium), ("other", .other)]
def pedalConstructions : List (String × PedalConstruction) :=
  [("fabricated", .fabricated), ("machined", .machined), ("cast", .cast), ("other", .other)]
def lightColours : List (String × LightColour) := [("red", .red), ("black", .black), ("other", .other)]
def lightShapes : List (String × LightShape) :=
  [("rectangular", .rectangular), ("triangular", .triangular), ("round", .round), ("other", .other)]

def parseCircuitSpec (path : String) (j : Json) : M HydraulicCircuit := do
  let kvs ← fields path j
  expectKeys path kvs ["id", "wheels", "reservoir", "masterCylinder", "masterCylinderBoreMm", "balanceShare"] ["axle", "note"]
  let ws ← mapIdx s!"{path}.wheels" (← asArray s!"{path}.wheels" (← get path kvs "wheels"))
    fun p x => asEnum p "wheel" (enumOf wheelNames) (wheelNames.map (·.1)) x
  return { id := ← field path kvs "id" asString, wheels := ws, reservoir := ← field path kvs "reservoir" asString,
           masterCylinder := ← field path kvs "masterCylinder" asString, boreMm := ← positive path kvs "masterCylinderBoreMm",
           balanceShare := ← positive path kvs "balanceShare" }

def parsePedal (path : String) (j : Json) : M BrakePedal := do
  let kvs ← fields path j
  let r : BrakePedal := {
    material := ← enumField path kvs "material" pedalMaterials, construction := ← enumField path kvs "construction" pedalConstructions,
    padToPivotMm := ← positive path kvs "padToPivotMm", pushrodToPivotMm := ← positive path kvs "pushrodToPivotMm",
    driverForceN := ← positive path kvs "driverForceN", plates := ← positive path kvs "plates",
    plateThicknessMm := ← positive path kvs "plateThicknessMm", plateDepthMm := ← positive path kvs "plateDepthMm",
    yieldMPa := ← optNum path kvs "yieldMPa" }
  unless r.pushrodToPivotMm < r.padToPivotMm do throw s!"{path}: pushrodToPivotMm must be less than padToPivotMm"
  return r

def parseLight (path : String) (j : Json) : M BrakeLight := do
  let kvs ← fields path j
  return { colour := ← enumField path kvs "colour" lightColours, background := ← enumField path kvs "background" lightColours,
           shape := ← enumField path kvs "shape" lightShapes, shiningAreaCm2 := ← positive path kvs "shiningAreaCm2",
           widthMm := ← positive path kvs "widthMm", heightMm := ← positive path kvs "heightMm",
           ledSpacingMm := ← optNum path kvs "ledSpacingMm", diffuser := ← optBool path kvs "diffuser", ledRows := ← optNum path kvs "ledRows" }

def parseBrakes (path : String) (j : Json) : M BrakeSpec := do
  let kvs ← fields path j
  let sub (k : String) : M (String × List (String × Json)) := do return (s!"{path}.{k}", ← fields s!"{path}.{k}" (← get path kvs k))
  let circuits ← mapIdx s!"{path}.circuits" (← asArray s!"{path}.circuits" (← get path kvs "circuits")) parseCircuitSpec
  unless (circuits.map (·.id)).eraseDups.length == circuits.length do throw s!"{path}.circuits: ids must differ"
  unless (circuits.map (·.balanceShare)).foldl (· + ·) 0 ≤ 1 do throw s!"{path}.circuits: the balanceShare values add up to more than 1"
  let (cp, cal) ← sub "caliper"
  let (rp, rot) ← sub "rotor"
  let (tp, ty) ← sub "tyre"
  let (gp, car) ← sub "car"
  return { operatedBy := ← enumField path kvs "operatedBy" brakeControls, byWire := ← optBool path kvs "brakeByWire", circuits,
           pistonDiameterMm := ← positive cp cal "pistonDiameterMm", pistonsPerPad := ← positive cp cal "pistonsPerPad",
           padsPerCaliper := ← positive cp cal "padsPerCaliper", padFriction := ← positive cp cal "padFriction",
           effectiveRadiusMm := ← positive rp rot "effectiveRadiusMm", tyreRadiusMm := ← positive tp ty "radiusMm",
           tyreFriction := ← positive tp ty "frictionCoefficient", massKg := ← positive gp car "massKg",
           cgHeightMm := ← positive gp car "cgHeightMm", rearWeightFraction := ← positive gp car "rearWeightFraction",
           wheelbaseMm := ← positive gp car "wheelbaseMm", pedal := ← field path kvs "pedal" parsePedal,
           lineBurstMPa := ← positive path kvs "lineBurstMPa", hoseBurstMPa := ← positive path kvs "hoseBurstMPa",
           light := ← (match kvs.lookup "light" with
             | some l => some <$> parseLight s!"{path}.light" l
             | none => pure none) }

/-- The keys of an optional section. -/
def section? (kvs : List (String × Json)) (k : String) : M (List (String × Json)) :=
  match kvs.lookup k with
  | none => pure []
  | some j => fields k j

/-- Sections that are read. Any other section is named in the output, so that none is silently ignored. -/
def systemsSections : List String := ["lines", "fasteners", "brackets", "links", "brakes"]
/-- Sections of which only some keys are read. -/
def partSections : List (String × List String) :=
  [("harness", ["lapAttachment", "shoulderAttachment", "antiSubmarineAttachment"]), ("frameDetails", ["boltedPrimaryJoints"])]
def systemsHeader : List String := ["format", "formatVersion", "source", "units", "note"]

def parseSystemsJson (j : Json) : M (Systems × List String) := do
  let kvs ← fields "$" j
  unless (← field "$" kvs "format" asString) == "fsae-car-systems" do throw "$.format: expected \"fsae-car-systems\""
  unless (← field "$" kvs "formatVersion" (asRat ·)) == 1 do throw "$.formatVersion: expected 1"
  let lines ← listOf kvs "lines" parseLine
  if let some dup := (lines.map (·.id)).find? (fun i => ((lines.map (·.id)).filter (· == i)).length > 1) then
    throw s!"lines: id {quote dup} is used more than once"
  let harness ← section? kvs "harness"
  let details ← section? kvs "frameDetails"
  let unread := ((kvs.map (·.1)).filter fun k => !systemsSections.contains k && !systemsHeader.contains k).map fun k =>
    match partSections.lookup k with
    | some ks => s!"{k} (only {", ".intercalate ks} read)"
    | none => k
  return ({ lines, fasteners := ← listOf kvs "fasteners" parseFastener, brackets := ← listOf kvs "brackets" parseBracket,
            links := ← listOf kvs "links" parseLink,
            lapAttachment := ← optEnum "harness" harness "lapAttachment" "attachment" beltAttachments,
            shoulderAttachment := ← optEnum "harness" harness "shoulderAttachment" "attachment" beltAttachments,
            antiSubmarineAttachment := ← optEnum "harness" harness "antiSubmarineAttachment" "attachment" beltAttachments,
            boltedPrimaryJoints := ← optNum "frameDetails" details "boltedPrimaryJoints",
            brakes := ← (match kvs.lookup "brakes" with
              | some b => some <$> parseBrakes "brakes" b
              | none => pure none) }, unread)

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
  ("T.1.8.6.d", "drawn lines checked; the grommets' sealing and undrawn lines need evidence"),
  ("T.8.3.1", "visible, positive locking: needs evidence"), ("T.8.3.3", "condition and supply of lock nuts: needs evidence"),
  ("T.8.4", "jam nuts declared; the fitted nuts need evidence"),
  ("V.3.1.5", "listed links checked; other spherical joints, such as damper eyes, need evidence"),
  ("T.2.4.3.a", "tab strength computed; the weld, the tube wall and the direction of pull need evidence"),
  ("T.3.1.2.c", "calculated from declared mass and friction; the brake test needs evidence"),
  ("T.3.1.3", "circuits checked; that no single leak affects both needs evidence"),
  ("T.3.1.6", "brake by wire: needs evidence"),
  ("T.3.2.2", "pedal bending and line pressure calculated; pivot, balance bar, cylinders, pedal box and mounting need evidence"),
  ("T.3.2.3", "failure of parts that carry no load: needs evidence"), ("T.3.3.1", "over travel switch: needs evidence"),
  ("T.3.4.1", "visibility in sunlight: needs evidence"),
  ("T.2.4.3.c", "abrasion: needs evidence"), ("T.2.4.3.d", "alignment with the belt: needs evidence")]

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
    "components of the Fuel System, the engine oil, the liquid cooling systems, any lithium batteries"),
  ("T.3.1.1", "The vehicle must have a Brake System"),
  ("T.3.1.2.a", "The Brake System must: Act on all four wheels"),
  ("T.3.1.2.b", "The Brake System must: Be operated by a single control"),
  ("T.3.1.2.c", "The Brake System must: Be capable of locking all four wheels"),
  ("T.3.1.6", "“Brake by Wire” systems are prohibited"),
  ("T.3.2.1", "The Brake Pedal must be one of: Fabricated from steel or aluminum; Machined from steel, aluminum or titanium"),
  ("T.3.2.2", "The Brake Pedal and associated components design must withstand a minimum force of 2000 N without any failure " ++
    "of the Brake System, pedal box, chassis mounting, or pedal adjustment"),
  ("T.3.2.3", "Failure of non-loadbearing components in the Brake System or pedal box must not interfere with Brake Pedal " ++
    "operation or Brake System function"),
  ("T.3.3.1", "The vehicle must have a Brake Over Travel Switch (BOTS). Brake pedal travel more than the usual range will " ++
    "operate the switch."),
  ("T.3.4.1", "The vehicle must have a Brake Light that is clearly visible from the rear in very bright sunlight."),
  ("T.3.4.2.a", "The Brake Light must be: Red in color on a Black background"),
  ("T.3.4.2.b", "The Brake Light must be: Rectangular, triangular or near round shape with a minimum shining surface of 15 cm2"),
  ("T.3.4.3", "When LED lights are used without a diffuser, they must not be more than 20 mm apart."),
  ("T.3.4.4", "If a single line of LEDs is used, the minimum length is 150 mm."),
  ("T.8.2.1", "Any Critical Fastener must meet, at minimum, one of these: a. SAE Grade 5 b. Metric Class 8.8 c. AN/MS " ++
    "Specifications d. Equivalent to or better than above, as approved at Technical Inspection"),
  ("T.8.2.2", "All threaded Critical Fasteners must be one of the two: Hex head; Hexagonal recessed drive with cap head " ++
    "(Socket Head Cap Screws or Allen screws/bolts)"),
  ("T.8.2.3", "Critical Fasteners must not be countersunk types"),
  ("T.8.2.4", "All Critical Fasteners must be secured from unintentional loosening with Positive Locking Mechanisms see T.8.3"),
  ("T.8.2.5", "A minimum of two full threads must project from any lock nut"),
  ("T.8.3.1", "Positive Locking Mechanisms are defined as those which: a. Technical Inspectors / team members can see that " ++
    "the device/system is in place (visible) b. Do not rely on the clamping force to apply the locking or anti vibration feature"),
  ("T.8.3.3", "If the Positive Locking Mechanism is by prevailing torque lock nuts: a. Locking fasteners must be in as new " ++
    "condition b. A supply of replacement fasteners must be presented in Technical Inspection, including any attachment method"),
  ("T.8.4", "Adjustable tie rod ends must be constrained with a jam nut to prevent loosening"),
  ("V.3.1.4", "Fasteners in the Suspension system are Critical Fasteners, see T.8.2"),
  ("V.3.1.5", "All spherical rod ends and spherical bearings on the suspension and steering must be one of: Mounted in " ++
    "double shear; Captured by having a screw/bolt head or washer with an outside diameter that is larger than spherical " ++
    "bearing housing inside diameter."),
  ("V.3.2.8", "Fasteners in the steering system are Critical Fasteners, see T.8.2"),
  ("T.3.1.10", "Fasteners in the Brake System are Critical Fasteners, see T.8.2"),
  ("IC.6.1.2.d", "Threaded fasteners used to secure the fuel rail are Critical Fasteners, see T.8.2"),
  ("T.2.4.3.a", "Each tab, bracket or eye to which any part of the Harness is attached must: Support a minimum load in " ++
    "pullout and tearout before failure of: If one belt is attached 15 kN; If two belts are attached 30 kN. Bolt tabs are " ++
    "checked in double tearout"),
  ("T.2.4.3.b", "Each tab, bracket or eye to which any part of the Harness is attached must: Be 1.6 mm minimum thickness"),
  ("T.2.4.3.c", "Each tab, bracket or eye to which any part of the Harness is attached must: Not cause abrasion to the belt webbing"),
  ("T.2.4.3.d", "Each tab, bracket or eye to which any part of the Harness is attached must: Have the planes of the tab " ++
    "aligned to minimize the angle with the plane of the belt"),
  ("T.2.4.4.a", "Where brackets are fastened to the chassis, no less than two 6 mm or 1/4” minimum diameter Critical " ++
    "Fasteners, see T.8.2 or stronger must be used to attach the bracket to the chassis"),
  ("T.2.4.4.b", "Welded tabs or eyes must have a minimum base dimension of the outer diameter of the tab or eye"),
  ("T.2.4.4.c", "Where a single shear tab is welded to the chassis, the tab to tube welding must be on the two sides of the " ++
    "base of the tab"),
  ("T.2.5.8", "Any bolt used to attach a Lap Belt, directly to the chassis or to an intermediate bracket, is a Critical " ++
    "Fasteners, see T.8.2, with a minimum diameter that is the smaller of: The bolt diameter specified by the manufacturer; 10 mm or 3/8”"),
  ("T.2.6.4", "Any bolt used to attach a Shoulder Belt, directly to the chassis or to an intermediate bracket, is a Critical " ++
    "Fasteners, see T.8.2, with a minimum diameter that is the smaller of: The bolt diameter specified by the manufacturer; 10 mm or 3/8”"),
  ("T.2.7.5", "Any bolt used to attach an Anti-Submarine Belt, directly to the chassis or to an intermediate bracket, is a " ++
    "Critical Fasteners, see T.8.2, with a minimum diameter that is the smaller of: The bolt diameter specified by the " ++
    "manufacturer; 8 mm or 5/16”"),
  ("F.5.4.1", "Bolted connections in the Primary Structure must use a removable bolt and nut. Bonded fasteners and blind nuts " ++
    "and bolts do not meet this requirement"),
  ("F.5.4.2", "Threaded fasteners used in Primary Structure are Critical Fasteners, see T.8.2"),
  ("F.5.4.3", "Bolted connections in the Primary Structure using tabs or brackets must have an edge distance ratio “e/D” of " ++
    "1.5 or higher. “D” equals the hole diameter. “e” equals the distance from the edge of the hole to the nearest free edge. " ++
    "Tabs attaching the Suspension to the Primary Structure are NOT “in the Primary Structure”")]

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
