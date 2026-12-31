import Fsae.Layout
import Fsae.Rules.IdentificationSystems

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
def optPositive (path : String) (kvs : List (String × Json)) (k : String) : M (Option Rat) := do
  let r ← optNum path kvs k
  if let some x := r then unless 0 < x do throw s!"{path}.{k}: must be positive"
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

def harnessStandards : List (String × HarnessStandard) :=
  [("SFI 16.1", .sfi16_1), ("SFI 16.5", .sfi16_5), ("FIA 8853/2016", .fia8853_2016), ("other", .other)]
def beltAdjusters : List (String × BeltAdjuster) := [("tiltLock", .tiltLock), ("other", .other)]
def shoulderTypes : List (String × ShoulderType) :=
  [("separateStraps", .separateStraps), ("hType", .hType), ("yType", .yType), ("other", .other)]
def restraintFoams : List (String × RestraintFoam) :=
  [("SFI 45.2", .sfi45_2), ("CONFOR CF45", .conforCF45), ("CONFOR CF45M", .conforCF45M), ("other", .other)]
def steeringActuations : List (String × SteeringActuation) := [("mechanical", .mechanical), ("other", .other)]
def rimShapes : List (String × RimShape) := [("nearRound", .nearRound), ("nearOval", .nearOval), ("other", .other)]
def metals : List (String × Metal) :=
  [("steel", .steel), ("aluminum", .aluminum), ("aluminium", .aluminum), ("titanium", .titanium), ("other", .other)]
def axleNames : List (String × Bool) := [("front", true), ("rear", false)]

/-- The keys of a section inside a section. -/
def nested (path : String) (kvs : List (String × Json)) (k : String) : M (List (String × Json)) :=
  match kvs.lookup k with
  | none => pure []
  | some j => fields s!"{path}.{k}" j

def parseHarness (kvs : List (String × Json)) : M HarnessSpec := do
  let p := "harness"
  return { points := ← optNum p kvs "points", standard := ← optEnum p kvs "specification" "harness specification" harnessStandards,
           labelled := ← optBool p kvs "labelled", expiryYear := ← optNum p kvs "expiryYear", modified := ← optBool p kvs "modified",
           lapAdjuster := ← optEnum p kvs "lapAdjuster" "adjuster" beltAdjusters,
           antiSubmarineAdjuster := ← optEnum p kvs "antiSubmarineAdjuster" "adjuster" beltAdjusters,
           antiSubmarineSets := ← optNum p kvs "antiSubmarineSets",
           shoulderType := ← optEnum p kvs "shoulderType" "shoulder belt type" shoulderTypes,
           lapPivotsFreely := ← optBool p kvs "lapPivotsFreely",
           antiSubmarineTube := ← (match kvs.lookup "antiSubmarineTube" with
             | some j => some <$> asString s!"{p}.antiSubmarineTube" j
             | none => pure none),
           beltCanTouchGround := ← optBool p kvs "antiSubmarineBeltCanTouchGround",
           touchesSeatOrStructure := ← optBool p kvs "touchesSeatOrStructure", seatOpeningsRolled := ← optBool p kvs "seatOpeningsRolled" }

def parseHeadRestraint (kvs : List (String × Json)) : M HeadRestraintSpec := do
  let p := "headRestraint"
  let st ← nested p kvs "struts"
  return { foam := ← optEnum p kvs "foam" "head restraint foam" restraintFoams, nearVertical := ← optBool p kvs "nearVertical",
           itemsAttached := ← optBool p kvs "itemsAttached", eccentricityMm := ← optNum p kvs "lateralLoadEccentricityMm",
           strutMembers := ← (match st.lookup "members" with
             | some j => strList s!"{p}.struts.members" j
             | none => pure []) }

def parseSteering (kvs : List (String × Json)) : M SteeringSpec := do
  let p := "steering"
  let w ← nested p kvs "wheel"
  return { actuation := ← optEnum p kvs "actuation" "steering actuation" steeringActuations, electric := ← optBool p kvs "electricallyOperated",
           rigidLinkage := ← optBool p kvs "rigidLinkage", bondedJoints := ← optBool p kvs "bondedJoints",
           jointsVisible := ← optBool p kvs "jointsVisible", rearWheelSteering := ← optBool p kvs "rearWheelSteering",
           quickDisconnect := ← optBool s!"{p}.wheel" w "quickDisconnect", gloves := ← optBool s!"{p}.wheel" w "operableWithGloves",
           rimShape := ← optEnum s!"{p}.wheel" w "perimeter" "steering wheel shape" rimShapes,
           concave := ← optBool s!"{p}.wheel" w "concaveSections", continuous := ← optBool s!"{p}.wheel" w "continuousPerimeter" }

def parseSpring (path : String) (j : Json) : M AxleSpring := do
  let kvs ← fields path j
  let r : AxleSpring := {
    front := ← enumField path kvs "axle" axleNames, rateNPerMm := ← positive path kvs "springRateNPerMm",
    preloadMm := ← field path kvs "preloadMm" asRat, motionRatio := ← positive path kvs "motionRatio",
    axleMassKg := ← positive path kvs "axleMassWithDriverKg", unsprungPerCornerKg := ← positive path kvs "unsprungPerCornerKg",
    rollCentreMinMm := ← optNum path kvs "rollCentreMinMm", rollCentreMaxMm := ← optNum path kvs "rollCentreMaxMm",
    antiRollNPerMm := ← optNum path kvs "antiRollNPerMm" }
  if let (some a, some b) := (r.rollCentreMinMm, r.rollCentreMaxMm) then
    unless a ≤ b do throw s!"{path}.rollCentreMinMm: must be at most rollCentreMaxMm"
  unless 0 ≤ r.antiRollNPerMm.getD 0 do throw s!"{path}.antiRollNPerMm: must not be negative"
  unless 0 ≤ r.preloadMm do throw s!"{path}.preloadMm: must not be negative"
  return r

def parseWheelSpec (kvs : List (String × Json)) : M WheelSpec := do
  let p := "wheels"
  return { rimDiameterMm := ← optNum p kvs "rimDiameterMm", lugsPerWheel := ← optNum p kvs "lugsPerWheel",
           nutMaterial := ← optEnum p kvs "lugNutMaterial" "nut material" metals, customLugBolts := ← optBool p kvs "customLugBolts" }

def parseTyres (kvs : List (String × Json)) : M TyreSpec := do
  let p := "tyres"
  let dry ← nested p kvs "dry"
  let wet ← match kvs.lookup "wet" with
    | none => pure none
    | some .null => pure (some WetTyres.noSet)
    | some j => do
      let w ← fields s!"{p}.wet" j
      pure (some (WetTyres.set (← optNum s!"{p}.wet" w "treadDepthMm")))
  let r : TyreSpec := {
    wet := wet, modified := ← optBool s!"{p}.dry" dry "modified", warmers := ← optBool p kvs "warmers",
    enhancers := ← optBool p kvs "tractionEnhancers", pressureKPa := ← optNum p kvs "pressureKPa",
    pressureMinKPa := ← optNum p kvs "pressureMinKPa", pressureMaxKPa := ← optNum p kvs "pressureMaxKPa",
    verticalNPerMm := ← optPositive p kvs "verticalStiffnessNPerMm", lateralNPerMm := ← optPositive p kvs "lateralStiffnessNPerMm",
    loadShiftMinMm := ← optNum p kvs "loadShiftMinMm", loadShiftMaxMm := ← optNum p kvs "loadShiftMaxMm" }
  if r.loadShiftMinMm.isSome != r.loadShiftMaxMm.isSome then throw s!"{p}: give both loadShiftMinMm and loadShiftMaxMm, or neither"
  if let (some a, some b) := (r.loadShiftMinMm, r.loadShiftMaxMm) then
    unless a ≤ b do throw s!"{p}.loadShiftMinMm: must be at most loadShiftMaxMm"
  return r

def parseGround (kvs : List (String × Json)) : M GroundSpec := do
  let p := "groundClearance"
  let r : GroundSpec := { tyreFlattenMm := ← optNum p kvs "tyreFlattenMm", flexMm := ← optNum p kvs "flexMm",
                          touchingDevices := ← optBool p kvs "touchingDevices" }
  for (k, x) in [("tyreFlattenMm", r.tyreFlattenMm), ("flexMm", r.flexMm)] do
    if let some x := x then unless 0 ≤ x do throw s!"{p}.{k}: must not be negative"
  return r

def parseCockpit (kvs : List (String × Json)) : M CockpitSpec := do
  let p := "cockpit"
  let a ← nested p kvs "accelerator"
  let s ← nested p kvs "movingPartsShielded"
  return { pedalReturns := ← optBool s!"{p}.accelerator" a "returnsToZero", pedalStop := ← optBool s!"{p}.accelerator" a "positiveStop",
           mechanismCovered := ← optBool s!"{p}.accelerator" a "jammableMechanismCovered",
           shieldsRemovable := ← optBool s!"{p}.movingPartsShielded" s "shieldsRemovable" }

def fixings : List (String × Fixing) :=
  [("boltedBracket", .boltedBracket), ("boltedBracketToHead", .boltedBracket), ("welded", .welded), ("hoseClamp", .hoseClamp), ("plasticTie", .tie),
   ("tieWrap", .tie), ("tape", .tape), ("safetyWire", .safetyWire), ("other", .other)]
def supports : List (String × Support) := [("rigid", .rigid), ("isolated", .isolated), ("none", .none), ("other", .other)]
def throttleBodies : List (String × ThrottleBody) :=
  [("single butterfly", .butterfly), ("butterfly", .butterfly), ("barrel", .barrel), ("other", .other)]
def aspirations : List (String × Aspiration) := [("natural", .natural), ("turbocharged", .forced), ("supercharged", .forced)]
def railKinds : List (String × RailKind) :=
  [("unmodified OEM", .unmodifiedOem), ("metal", .metal), ("plastic", .plastic), ("carbonFiber", .carbonFiber),
   ("rapidPrototyped", .rapidPrototyped), ("other", .other)]
def coolants : List (String × Coolant) := [("plainWater", .plainWater), ("other", .other)]
def chemistries : List (String × Chemistry) := [("leadAcid", .leadAcid), ("lithium", .lithium), ("other", .other)]
def masterTypes : List (String × MasterType) := [("rotary", .rotary), ("other", .other)]
def keyAxes : List (String × KeyAxis) := [("lateral", .lateral), ("longitudinal", .longitudinal), ("vertical", .vertical), ("other", .other)]
def systemAttenuators : List (String × AttenuatorKind) :=
  [("standardHoneycomb", .standardHoneycomb), ("standardFoam", .standardFoam), ("custom", .custom)]
def plateFixings : List (String × PlateFixing) :=
  [("welded", .welded), ("bolted", .bolted), ("bonded", .bonded), ("laminated", .laminated), ("other", .other)]

def optText (path : String) (kvs : List (String × Json)) (k : String) : M (Option String) :=
  match kvs.lookup k with
  | none | some .null => pure none
  | some j => some <$> asString s!"{path}.{k}" j
def optTexts (path : String) (kvs : List (String × Json)) (k : String) : M (Option (List String)) :=
  match kvs.lookup k with
  | none => pure none
  | some j => some <$> strList s!"{path}.{k}" j

def parseMassItem (path : String) (j : Json) : M MassItem := do
  let kvs ← fields path j
  expectKeys path kvs ["name", "kg", "at"] ["basis", "note"]
  return { name := ← field path kvs "name" asString, kg := ← positive path kvs "kg", at_ := ← field path kvs "at" parseVec }

def parseMass (kvs : List (String × Json)) : M MassSpec := do
  let p := "massProperties"
  return { driverAboard := ← optText p kvs "driverAboard", fuelFull := ← optBool p kvs "fuelFull",
           items := ← listOf kvs "items" fun q j => parseMassItem s!"{p}.{q}" j }

def parseIntake (t i : List (String × Json)) : M IntakeSpec := do
  return { returnSprings := ← optNum "throttle" t "returnSpringsAtBody", tpsAsSpring := ← optBool "throttle" t "tpsUsedAsSpring",
           failsClosed := ← optBool "throttle" t "failsClosed", body := ← optEnum "throttle" t "body" "throttle body" throttleBodies,
           aspiration := ← optEnum "intake" i "aspiration" "aspiration" aspirations,
           manifold := ← optEnum "intake" i "manifoldAttachment" "attachment" fixings,
           engineSupport := ← optEnum "intake" i "supportToEngine" "support" supports,
           chassisSupport := ← optEnum "intake" i "supportToChassis" "support" supports,
           restrictorFixed := ← optBool "intake" i "restrictorFixed", restrictorInBarrel := ← optBool "intake" i "restrictorInBarrelThrottle",
           breatherToIntake := ← optBool "intake" i "breatherRoutedToIntake" }

def parseFuel (kvs : List (String × Json)) : M FuelSpec := do
  let t ← nested "fuel" kvs "tank"
  let f ← nested "fuel" kvs "filler"
  let i ← nested "fuel" kvs "injection"
  return { tankRigid := ← optBool "fuel.tank" t "rigid", variableCapacity := ← optBool "fuel.tank" t "variableCapacity",
           carriesLoad := ← optBool "fuel.tank" t "carriesStructuralLoad", fillable := ← optBool "fuel.tank" t "fillableWithoutMoving",
           beadedEnds := ← optBool "fuel.filler" f "beadedEnds", levelLineMm := ← optNum "fuel.filler" f "levelLineBelowTopMm",
           levelLinePermanent := ← optBool "fuel.filler" f "levelLinePermanent",
           levelVisible := ← optBool "fuel.filler" f "visibleWithoutRemovingParts", canAccess := ← optBool "fuel.filler" f "directCanAccess",
           pressureBar := ← optNum "fuel.injection" i "pressureBar", rail := ← optEnum "fuel.injection" i "rail" "fuel rail" railKinds,
           railFixing := ← optEnum "fuel.injection" i "railAttachment" "attachment" fixings }

def parseCooling (kvs : List (String × Json)) : M CoolingSpec := do
  let p := "cooling"
  return { coolant := ← optEnum p kvs "coolant" "coolant" coolants, additives := ← optBool p kvs "additives", sealed_ := ← optBool p kvs "sealed",
           canMaterial := ← optEnum p kvs "catchCanMaterial" "material" metals, canFixing := ← optEnum p kvs "catchCanRetention" "attachment" fixings }

def parseExhaustSpec (kvs : List (String × Json)) : M ExhaustSpec := do
  let p := "exhaust"
  return { wrapped := ← optBool p kvs "wrapped", adjustable := ← optBool p kvs "adjustable", breather := ← optBool p kvs "breatherConnected",
           vacuum := ← optBool p kvs "vacuumDeviceConnected" }

def parseShield (kvs : List (String × Json)) : M ShieldSpec := do
  let p := "chainGuard"
  return { material := ← optEnum p kvs "material" "material" metals, thicknessMm := ← optNum p kvs "thicknessMm", gapMm := ← optNum p kvs "maxGapMm",
           meshMm := ← optNum p kvs "fingerGuardMeshOpeningMm" }

def parseElectrical (kvs : List (String × Json)) : M ElectricalSpec := do
  let p := "electrical"
  let b ← nested p kvs "battery"
  let m ← nested p kvs "masterSwitch"
  let c ← nested p kvs "cockpitSwitch"
  let i ← nested p kvs "inertiaSwitch"
  let trigger ← match i.lookup "triggerG" with
    | none => pure none
    | some j => do
      match ← mapIdx s!"{p}.inertiaSwitch.triggerG" (← asArray s!"{p}.inertiaSwitch.triggerG" j) asRat with
      | [a, b] => pure (some (a, b))
      | _ => throw s!"{p}.inertiaSwitch.triggerG: expected [from, to]"
  return { maximumV := ← optNum p kvs "maximumVoltageV", starter := ← optBool p kvs "onboardStarter",
           chemistry := ← optEnum s!"{p}.battery" b "chemistry" "battery chemistry" chemistries, wetCell := ← optBool s!"{p}.battery" b "wetCell",
           terminalInsulated := ← optBool s!"{p}.battery" b "positiveTerminalInsulated",
           dischargeA := ← optNum s!"{p}.battery" b "maximumDischargeA", tripA := ← optNum s!"{p}.battery" b "overcurrentTripA",
           inCompartment := ← optBool s!"{p}.battery" b "inDriverCompartment",
           masterType := ← optEnum s!"{p}.masterSwitch" m "type" "master switch type" masterTypes,
           masterRigid := ← optBool s!"{p}.masterSwitch" m "rigidlyMounted", masterAxis := ← optEnum s!"{p}.masterSwitch" m "axis" "axis" keyAxes,
           onHorizontal := ← optBool s!"{p}.masterSwitch" m "onHorizontal", onMarked := ← optBool s!"{p}.masterSwitch" m "onMarked",
           offMarked := ← optBool s!"{p}.masterSwitch" m "offMarked", masterSymbol := ← optBool s!"{p}.masterSwitch" m "symbolAdjacent",
           cockpitSymbol := ← optBool s!"{p}.cockpitSwitch" c "symbolAdjacent", cockpitUnobstructed := ← optBool s!"{p}.cockpitSwitch" c "unobstructed",
           inertiaResettable := ← optBool s!"{p}.inertiaSwitch" i "resettable", inertiaRigid := ← optBool s!"{p}.inertiaSwitch" i "rigidlyAttached",
           inertiaRemovable := ← optBool s!"{p}.inertiaSwitch" i "removableForTest", triggerG := trigger }

def parseFirewall (kvs : List (String × Json)) : M FirewallSpec := do
  let p := "firewall"
  return { rigid := ← optBool p kvs "rigid", nonflammable := ← optBool p kvs "nonflammable", permeable := ← optBool p kvs "permeable",
           jointsSealed := ← optBool p kvs "jointsSealed", overlapMm := ← optNum p kvs "panelOverlapMm", sealStressed := ← optBool p kvs "sealStressed" }

def parseAttenuator (kvs : List (String × Json)) : M AttenuatorSpec := do
  let p := "attenuator"
  return { kind := ← optEnum p kvs "type" "attenuator type" systemAttenuators, fixing := ← optEnum p kvs "attachment" "attachment" plateFixings,
           bondAreaMm2 := ← optNum p kvs "bondAreaMm2", adhesiveMPa := ← optNum p kvs "adhesiveReferenceMPa",
           plateFixing := ← optEnum p kvs "plateAttachment" "attachment" plateFixings, weldLengthMm := ← optNum p kvs "plateWeldLengthMm",
           weldGapMm := ← optNum p kvs "plateWeldGapMm", objectsForward := ← optTexts p kvs "objectsForwardOfPlate" }

def parseIdentity (kvs jack : List (String × Json)) : M IdentitySpec := do
  let p := "identification"
  let n ← nested p kvs "number"
  let q := "identification.number"
  let s ← nested p kvs "inspectionStickerArea"
  return { places := ← optTexts q n "places", heightMm := ← optNum q n "heightMm", strokeMm := ← optNum q n "strokeMm", spacingMm := ← optNum q n "spacingMm",
           font := ← optText q n "font", colour := ← optText q n "numberColour", background := ← optText q n "backgroundColour",
           shape := ← optText q n "backgroundShape", marginMm := ← optNum q n "marginMm", extraCharacters := ← optBool q n "extraCharacters",
           obscured := ← optBool q n "obscured", nameHeightMm := ← optNum p kvs "schoolNameHeightMm", nameSides := ← optTexts p kvs "schoolNameSides",
           nameContrast := ← optBool p kvs "schoolNameHighContrast", logo := ← optTexts p kvs "saeLogo",
           stickerWidthMm := ← optNum s!"{p}.inspectionStickerArea" s "widthMm", stickerHeightMm := ← optNum s!"{p}.inspectionStickerArea" s "heightMm",
           jackColour := ← optText "jackingPoint" jack "colour" }

def parseEquipment (kvs : List (String × Json)) : M EquipmentSpec := do
  let b ← section? kvs "pushBar"
  let x ← section? kvs "extinguishers"
  let c ← section? kvs "camera"
  let d ← section? kvs "driverEquipment"
  let r ← section? kvs "rollBarPadding"
  let h ← nested "driverEquipment" d "helmet"
  let s ← nested "driverEquipment" d "suit"
  let g ← nested "driverEquipment" d "gloves"
  return { pushRemovable := ← optBool "pushBar" b "removable", pushPeople := ← optNum "pushBar" b "people", pushPulls := ← optBool "pushBar" b "canPull",
           pushStops := ← optBool "pushBar" b "canStop", extinguishers := ← optNum "extinguishers" x "count",
           withPushBar := ← optNum "extinguishers" x "withPushBar", inPaddock := ← optNum "extinguishers" x "inPaddock",
           onVehicle := ← optBool "extinguishers" x "mountedOnVehicle", capacityKg := ← optNum "extinguishers" x "capacityKg",
           medium := ← optText "extinguishers" x "medium", rating := ← optText "extinguishers" x "rating", gauge := ← optBool "extinguishers" x "gauge",
           cameraMounts := ← optNum "camera" c "mounts", helmetCamera := ← optBool "camera" c "helmetMounted",
           helmet := ← optText "driverEquipment.helmet" h "standard", helmetClosed := ← optBool "driverEquipment.helmet" h "closedFace",
           helmetVisor := ← optBool "driverEquipment.helmet" h "integralVisor", suit := ← optText "driverEquipment.suit" s "standard",
           suitPieces := ← optNum "driverEquipment.suit" s "pieces", suitLayers := ← optNum "driverEquipment.suit" s "layers",
           balaclava := ← optText "driverEquipment" d "balaclava", socks := ← optText "driverEquipment" d "socks", shoes := ← optText "driverEquipment" d "shoes",
           leatherGloves := ← optBool "driverEquipment.gloves" g "allLeather", armRestraints := ← optText "driverEquipment" d "armRestraints",
           synthetics := ← optBool "driverEquipment" d "syntheticUndergarments", padding := ← optText "rollBarPadding" r "specification",
           paddingMm := ← optNum "rollBarPadding" r "thicknessMm" }

/-- Sections that are read. Any other section is named in the output, so that none is silently ignored. -/
def systemsSections : List String := ["lines", "fasteners", "brackets", "links", "brakes", "harness", "headRestraint", "steering", "wheels",
  "tyres", "throttle", "intake", "fuel", "cooling", "exhaust", "chainGuard", "electrical", "firewall", "attenuator", "identification", "pushBar",
  "extinguishers", "camera", "driverEquipment", "rollBarPadding", "groundClearance"]
/-- Sections of which only some keys are read. -/
def partSections : List (String × List String) :=
  [("frameDetails", ["boltedPrimaryJoints", "openTubeEndsCapped", "holesAtLeast4mm", "externalItemsOnMainHoopBraces"]),
   ("jackingPoint", ["colour"]), ("cockpit", ["accelerator", "movingPartsShielded.shieldsRemovable"]),
   ("suspension", ["springs", "mountingPointsVisible", "coversRemovable"]),
   ("massProperties", ["driverAboard", "fuelFull", "items"])]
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
  let susp ← section? kvs "suspension"
  let springs ← listOf susp "springs" fun p j => parseSpring s!"suspension.{p}" j
  unless ((springs.map (·.front)).eraseDups).length == springs.length do throw "suspension.springs: give one entry per axle"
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
              | none => pure none),
            harness := ← parseHarness harness, headRestraint := ← parseHeadRestraint (← section? kvs "headRestraint"),
            steering := ← parseSteering (← section? kvs "steering"), springs,
            mass := ← parseMass (← section? kvs "massProperties"),
            mountingPointsVisible := ← optBool "suspension" susp "mountingPointsVisible",
            coversRemovable := ← optBool "suspension" susp "coversRemovable",
            wheelSpec := ← parseWheelSpec (← section? kvs "wheels"), tyres := ← parseTyres (← section? kvs "tyres"),
            ground := ← parseGround (← section? kvs "groundClearance"),
            cockpit := ← parseCockpit (← section? kvs "cockpit"),
            intake := ← parseIntake (← section? kvs "throttle") (← section? kvs "intake"), fuel := ← parseFuel (← section? kvs "fuel"),
            cooling := ← parseCooling (← section? kvs "cooling"), exhaust := ← parseExhaustSpec (← section? kvs "exhaust"),
            shield := ← parseShield (← section? kvs "chainGuard"), electrical := ← parseElectrical (← section? kvs "electrical"),
            firewall := ← parseFirewall (← section? kvs "firewall"), attenuator := ← parseAttenuator (← section? kvs "attenuator"),
            frameDetails := { openEndsCapped := ← optBool "frameDetails" details "openTubeEndsCapped",
                              holes := ← optTexts "frameDetails" details "holesAtLeast4mm",
                              externalItems := ← optTexts "frameDetails" details "externalItemsOnMainHoopBraces" },
            identity := ← parseIdentity (← section? kvs "identification") (← section? kvs "jackingPoint"),
            equipment := ← parseEquipment kvs }, unread)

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
  ("T.1.8.2", "drawn parts and lines checked; parts that are not drawn, and openings in a panel, need evidence"),
  ("V.1.3.1", "calculated; the masses and the CG need evidence from weighing"),
  ("IN.11.2.2", "calculated; the masses and the CG need evidence from weighing"),
  ("F.8.2.2.a", "the plate's box checked; its real outline needs evidence"),
  ("F.9.2", "the tank's place checked; the shield's strength needs evidence"),
  ("V.2.2.a", "needs evidence"), ("V.2.2.b", "needs evidence"), ("V.2.2.c", "needs evidence"),
  ("T.1.8.6.d", "drawn lines checked; the grommets' sealing and undrawn lines need evidence"),
  ("T.8.3.1", "visible, positive locking: needs evidence"), ("T.8.3.3", "condition and supply of lock nuts: needs evidence"),
  ("T.8.4", "jam nuts declared; the fitted nuts need evidence"),
  ("V.3.1.5", "listed links checked; other spherical joints, such as damper eyes, need evidence"),
  ("T.2.4.3.a", "tab strength computed; the weld, the tube wall and the direction of pull need evidence"),
  ("T.1.3.1", "containment of the hips: needs evidence"), ("T.1.3.2", "containment of the feet and legs: needs evidence"),
  ("T.1.3.3", "shields: needs evidence"), ("T.1.3.4", "removable covers: needs evidence"),
  ("T.1.4.1", "accelerator pedal return and stop: needs evidence"), ("T.1.4.2", "covered mechanism: needs evidence"),
  ("T.1.4.3", "driver's arms inside the Side Impact Structure: needs evidence"),
  ("T.2.2.2", "belt labels: needs evidence"), ("T.2.2.4", "condition of the harness: needs evidence"),
  ("T.2.2.5", "installation of the harness hardware: needs evidence"), ("T.2.2.6", "unmodified hardware: needs evidence"),
  ("T.2.4.2", "belt guides: needs evidence"), ("T.2.5.1", "lap belt on the pelvis: needs evidence"),
  ("T.2.5.2", "straight, clear lap belts: needs evidence"), ("T.2.5.3", "rolled or grommeted openings: needs evidence"),
  ("T.2.5.7", "free pivoting: needs evidence"), ("T.2.7.3", "straight, clear anti-submarine belts: needs evidence"),
  ("T.2.7.4", "attachment checked; that a wrapped belt cannot touch the ground needs evidence"),
  ("T.2.8.2", "near vertical: needs evidence"), ("T.2.8.3", "padding box checked; its mounting needs evidence"),
  ("T.2.8.4", "drawn boxes checked; lines and undrawn items need evidence"),
  ("T.2.8.5", "strut bending calculated; the plate, its fasteners and the strut welds need evidence"),
  ("T.2.8.7.e", "cover and inspection hole: needs evidence"),
  ("V.3.1.1", "calculated from declared masses, rates and travel; the dampers and the car itself need evidence"),
  ("V.3.1.3", "visible mounting points: needs evidence"), ("V.3.2.1", "mechanical connection: needs evidence"),
  ("V.3.2.2", "no electric steering: needs evidence"), ("V.3.2.3", "rigid linkage: needs evidence"),
  ("V.3.2.6", "steering rack attachment: needs evidence"), ("V.3.2.7", "mechanical, visible joints: needs evidence"),
  ("V.3.2.9", "listed links checked; other steering joints need evidence"),
  ("V.3.3.2", "quick disconnect: needs evidence"), ("V.3.3.3", "use with gloves: needs evidence"),
  ("V.3.3.4", "steering wheel perimeter: needs evidence"), ("V.4.3.5", "tyres as supplied: needs evidence"),
  ("IC.2.4.4", "needs evidence"),
  ("IC.2.4.5", "needs evidence"),
  ("IC.3.3.3", "needs evidence"),
  ("IC.5.2.1.a", "needs evidence"),
  ("IC.5.2.1.b", "needs evidence"),
  ("IC.5.2.1.c", "needs evidence"),
  ("IC.5.3.1.b", "needs evidence"),
  ("IC.5.3.4", "needs evidence"),
  ("IC.5.3.5", "needs evidence"),
  ("IC.5.4.4.a", "needs evidence"),
  ("IC.5.4.4.b", "needs evidence"),
  ("IC.5.4.4.c", "needs evidence"),
  ("IC.5.4.5", "distance checked; the permanent line on the car needs evidence"),
  ("IC.5.4.6", "needs evidence"),
  ("IC.5.4.7", "needs evidence"),
  ("IC.5.4.8", "needs evidence"),
  ("IC.7.2.4", "needs evidence"),
  ("IC.7.4", "needs evidence"),
  ("IC.7.5.1", "needs evidence"),
  ("T.5.4.1", "needs evidence"),
  ("T.5.5.1", "needs evidence"),
  ("IC.8.1", "needs evidence"),
  ("IC.9.1.3", "needs evidence"),
  ("IC.9.4.2", "needs evidence"),
  ("T.9.2.3", "needs evidence"),
  ("T.9.3.1.d", "needs evidence"),
  ("T.9.3.2.b", "needs evidence"),
  ("T.9.3.2.d", "needs evidence"),
  ("T.9.3.2.e", "needs evidence"),
  ("T.9.4.2", "needs evidence"),
  ("T.1.8.3.a", "needs evidence"),
  ("T.1.8.6.b", "needs evidence"),
  ("T.1.8.6.c", "needs evidence"),
  ("F.8.2.3", "weld lengths checked; the SES needs evidence"),
  ("F.8.4.3.a", "needs evidence"),
  ("F.8.5.3.a", "needs evidence"),
  ("F.8.5.3.b", "bond strength calculated; the adhesive's value and preparation need evidence"),
  ("F.8.5.3.d", "needs evidence"),
  ("F.8.7.1", "items ahead of the plate checked; that the nose is light needs evidence"),
  ("F.5.3.3", "needs evidence"),
  ("F.5.5.1", "needs evidence"),
  ("F.5.5.2", "needs evidence"),
  ("F.5.11.4", "needs evidence"),
  ("F.5.11.6", "needs evidence"),
  ("VE.1.1.1.h", "needs evidence"),
  ("VE.1.1.2", "needs evidence"),
  ("VE.1.2.a", "needs evidence"),
  ("VE.1.2.c", "needs evidence"),
  ("VE.1.3", "places checked; that they are prominent needs evidence"),
  ("VE.1.4", "size checked; its place on the nose needs evidence"),
  ("VE.1.5.1", "needs evidence"),
  ("VE.2.1.2.a", "needs evidence"),
  ("VE.2.1.2.b", "needs evidence"),
  ("VE.2.2.a", "needs evidence"),
  ("VE.2.2.b", "needs evidence"),
  ("VE.2.3.2", "needs evidence"),
  ("VE.2.3.3.c", "needs evidence"),
  ("VE.2.5.3", "needs evidence"),
  ("T.2.9", "padding checked; where the helmet can touch needs evidence"),
  ("VE.3.1.1", "needs evidence"),
  ("VE.3.1.3", "needs evidence"),
  ("VE.3.2.1", "needs evidence"),
  ("VE.3.3.6", "needs evidence"),
  ("VE.3.3.7.a", "needs evidence"),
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
  ("T.1.3.1", "The driver’s hips must be completely contained in the Major Structure of the Chassis"),
  ("T.1.3.2", "While the driver’s feet are touching the pedals, in side and front views, any part of the driver’s feet and legs ahead of the Front Hoop must not extend above or outside Structural Tubing or Equivalent"),
  ("T.1.3.3", "All moving suspension and steering components and other sharp edges in the cockpit between the Front Hoop and a vertical plane 100 mm rearward of the pedals must be covered by a shield made of a solid material Moving components include, but are not limited to springs, shock absorbers, rocker arms, anti- roll/sway bars, steering racks and steering column CV joints."),
  ("T.1.3.4", "Covers over suspension and steering components must be removable to inspect the mounting points"),
  ("T.1.4.1", "Accelerator Pedal a. An Accelerator Pedal must control the Powertrain output b. Pedal Travel is the percent of travel from a fully released position to a fully applied position. 0% is fully released and 100% is fully applied. c. The Accelerator Pedal must: * Go back to 0% Pedal Travel when not pushed * Have a positive stop to prevent any cable, actuation system or sensor from damage or overstress"),
  ("T.1.4.2", "Any mechanism in the throttle system that could become jammed must be covered. This is to prevent debris or interference and includes but is not limited to a gear mechanism"),
  ("T.1.4.3", "All Vehicle Controls (steering, gear change, Cockpit Main Switch / Cockpit Shutdown Button) must be operated without any part of the driver, including hands, arms or elbows, being outside of: a. The Side Impact Structure defined in F.6.4 / F.7.5 b. Two longitudinal vertical planes parallel to the centerline of the chassis touching the uppermost member of the Side Impact Structure"),
  ("T.2.2.1", "The vehicle must use a 5, 6 or 7 Point Harness meeting one or more of the three: a. SFI Specification 16.1 b. SFI Specification 16.5 c. FIA specification 8853/2016"),
  ("T.2.2.2", "The belts must have the original manufacturers labels showing the specification and expiration date"),
  ("T.2.2.3", "The Harness must be in or before the year of expiration shown on the labels. Harnesses expiring on or before Dec 31 of the calendar year of the competition are permitted."),
  ("T.2.2.4", "The Harness must be in new or like new condition, with no signs of wear, cuts, chaffing or other issues"),
  ("T.2.2.5", "All Harness hardware must be installed and threaded in accordance with manufacturer’s instructions"),
  ("T.2.2.6", "All Harness hardware must be used as received from the manufacturer. No modification (including drilling, cutting, grinding, etc) is permitted."),
  ("T.2.3.1", "Vehicles with a Reclined Driving Position must have: a. A 6 Point Harness or a 7 Point Harness b. One of the two: * Anti-Submarine Belts with tilt lock adjusters (“quick adjusters”) * Two sets of Anti-Submarine Belts installed"),
  ("T.2.3.2", "All Lap Belts must incorporate a tilt lock adjuster (“quick adjuster”) Lap Belts with “pull-up” adjusters are recommended over “pull-down” adjusters."),
  ("T.2.3.3", "The Shoulder Belts must be the over the shoulder type. Only separate shoulder straps are permitted. “Y” type shoulder straps are not permitted. The “H” type configuration is permitted."),
  ("T.2.4.2", "Any guide or support for the belts must be material meeting F.3.2.1.j"),
  ("T.2.4.5", "Eyebolts or Weld Eyes must: a. Be one piece. No eyenuts or swivels. b. Be harness manufacturer supplied Threads should be 7/16-20 or greater c. Be aligned to let the harness clip-on bracket pivot freely, and not touch other harness brackets (lap and anti sub) or other vehicle parts d. Have a positive locking feature on threads or by the belt itself T.2.4.6 below e. Have a shank inserted through a Welded Insert F.3.4.3"),
  ("T.2.4.6", "For the belt itself to be considered a positive locking feature, the eyebolt must: a. Have minimum 10 threads engaged in a threaded insert b. Be shimmed to fully tight c. Be properly aligned with the clip-on harness bracket (not twisted) to prevent the belt creating a torque on the eyebolt"),
  ("T.2.5.1", "The Lap Belts must pass around the pelvic area below the Anterior Superior Iliac Spines (the hip bones)"),
  ("T.2.5.2", "Installation of the Lap Belts must go in a straight line from the mounting point until they reach the driver's body without touching any hole in the seat or any other intermediate structure"),
  ("T.2.5.3", "The seat must be rolled or grommeted where the Belts or Harness pass through a hole in the seat"),
  ("T.2.5.6", "The Lap Belts must attach by one of the two: a. Bolt or eyebolt through a welded tube insert or tested monocoque attachment F.7.8.9 b. Bolt to a tab or bracket, or clip to an eye ( T.2.4.3 ) on a tube frame"),
  ("T.2.5.7", "In side view, the Lap Belt must be capable of pivoting freely by using a shouldered bolt or an eye bolt attachment"),
  ("T.2.6.3", "The Shoulder Belts must attach by one of the four: a. Wrap around the Shoulder Harness Mounting bar b. Bolt through a welded tube insert or tested monocoque attachment F.7.8.9 c. Bolt to a well gusseted tab behind the Shoulder Harness Mounting Bar or clip to an eye ( T.2.4.3 ) loaded in tension on the Shoulder Harness Mounting bar d. Wrap around physically tested hardware attached to a monocoque"),
  ("T.2.7.1", "The Anti-Submarine Belt of a 5 point harness must be mounted with the mounting point in line with or slightly forward of the driver’s Chest to Groin Line with an Anti-Submarine Belt Side View Angle no more than 20°"),
  ("T.2.7.3", "Installation of all Anti-Submarine Belts must go in a straight line from the Anti-Submarine Belt Mounting Point(s) without touching any hole in the seat or any other intermediate structure until they reach: a. The release buckle for the 5 Point Harness mounting per T.2.7.1 b. The first point where the belt touches the driver’s body for the 6 Point Harness mounting per T.2.7.2"),
  ("T.2.7.4", "The Anti Submarine Belts must attach by one of the three: a. Bolt or eyebolt through a welded tube insert or tested monocoque attachment F.7.8.9 b. Bolt to a tab or bracket, or clip to an eye ( T.2.4.3 ) on a tube frame c. Wrap around a tube meeting F.3.2.1.j that connects the Lower Side Impact tubes F.6.4.5. The belt must not be able to touch the ground."),
  ("T.2.8.1", "A Head Restraint must be provided to limit the rearward motion of the driver’s head"),
  ("T.2.8.2", "The Head Restraint must be vertical or near vertical in side view"),
  ("T.2.8.3", "All material and structure of the Head Restraint must be in one or the two of: a. Rollover Protection Envelope F.1.13 b. Head Restraint Protection (if used) F.5.10"),
  ("T.2.8.4", "Items must not: a. Attach to the material or structure of the Head Restraint b. Be 25 mm or less to the Head Restraint"),
  ("T.2.8.5", "The Head Restraint must attach to the chassis near the top and near the bottom of the Head Restraint. The attachment and mounting must withstand a force applied at any location greater than: a. 900 N applied in a rearward direction b. 300 N applied in a lateral or vertical direction"),
  ("T.2.8.7.a", "The Head Restraint padding must: Be an energy absorbing material that is one of the two: * Meets SFI Spec 45.2 * CONFOR CF45 (Blue) or CONFOR CF45M (Blue) FIA Technical List No 17"),
  ("T.2.8.7.e", "The Head Restraint padding must: Be covered with a thin, flexible material that contains a ~20 mm diameter inspection hole in a surface other than the front surface"),
  ("V.3.1.1", "The vehicle must have a fully operational suspension system with shock absorbers, front and rear, with usable minimum wheel travel of 50 mm, with a driver seated"),
  ("V.3.1.3", "All suspension mounting points must be visible at Technical Inspection by direct view or by removing any covers"),
  ("V.3.2.1", "The Steering Wheel must be mechanically connected to the front wheels"),
  ("V.3.2.2", "Electrically operated steering of the front wheels is prohibited"),
  ("V.3.2.3", "Steering systems must use a rigid mechanical linkage capable of tension and compression loads for operation"),
  ("V.3.2.6", "The steering rack must be mechanically attached to the Chassis F.5.14"),
  ("V.3.2.7", "Joints between all components attaching the Steering Wheel to the steering rack must be mechanical and be visible at Technical Inspection. Bonded joints without a mechanical backup are not permitted."),
  ("V.3.2.10", "Rear wheel steering may be used. a. Rear wheel steering must incorporate mechanical stops to limit the range of angular movement of the rear wheels to a maximum of six degrees (6°) b. The team must provide the ability for the steering angle range to be verified at Technical Inspection with a driver in the vehicle c. Rear wheel steering may be electrically operated"),
  ("V.3.3.2", "The Steering Wheel must be attached to the column with a quick disconnect"),
  ("V.3.3.3", "The driver must be able to operate the quick disconnect while in their driving position with gloves on"),
  ("V.3.3.4", "The Steering Wheel must have a continuous perimeter that is near circular or near oval The outer perimeter profile may have some straight sections, but no concave sections. “H”, “Figure 8”, or cutout wheels are not permitted."),
  ("V.4.1", "Wheel Size Wheels must be 203.2 mm (8.0 inches) or more in diameter."),
  ("V.4.2.1", "Any wheel mounting system that uses a single retaining nut must incorporate a device to retain the nut and the wheel if the nut loosens. A second nut (jam nut) does not meet this requirement"),
  ("V.4.2.2", "Teams using modified lug bolts or custom designs must provide proof that Good Engineering Practices have been followed in their design."),
  ("V.4.2.3", "If used, aluminum wheel nuts must be hard anodized and in pristine condition."),
  ("V.4.3.2", "Wet Tires Any size or type of treaded or grooved tire where: * The tread pattern or grooves were molded in by the tire manufacturer, or were cut by the tire manufacturer or appointed agent. Any grooves that have been cut must have documented proof that this rule was met * There is a minimum tread depth of 2.4 mm"),
  ("V.4.3.4", "Tire Pressure a. Tire Pressure must be in the range permitted by the manufacturer at all times b. Tire Pressure may be inspected at any time"),
  ("V.4.3.5", "Requirements for All Tires a. Teams must not do any hand cutting, grooving or modification of the tires b. Tire warmers are not permitted c. No traction enhancers may be applied to the tires at any time onsite at the competition"),
  ("V.3.2.9", "Spherical rod ends and spherical bearings in the steering must meet V.3.1.5 above"),
  ("IC.2.3.1", "The intake manifold must be securely attached to the engine block or cylinder head with brackets and mechanical fasteners. * Hose clamps, plastic ties, or safety wires do not meet this requirement. * The use of rubber bushings or hose is acceptable for creating and sealing air passages, but is not a structural attachment."),
  ("IC.2.3.3.a", "Intake systems with significant mass or cantilever from the cylinder head must be supported to prevent stress to the intake system. Supports to the engine must be rigid"),
  ("IC.2.3.3.b", "Intake systems with significant mass or cantilever from the cylinder head must be supported to prevent stress to the intake system. Supports to the Chassis must incorporate some isolation for engine movement and chassis flex"),
  ("IC.2.4.4", "The restrictor must be located to facilitate measurement during Technical Inspection"),
  ("IC.2.4.5", "The circular restricting cross section must NOT be movable or flexible in any way"),
  ("IC.2.4.6", "The restrictor must not be part of the movable portion of a barrel throttle body."),
  ("IC.2.5.1", "The intake air may be cooled with an intercooler (a charge air cooler). a. It must be located downstream of the throttle body b. Only ambient air may be used to remove heat from the intercooler system c. Air to air and water to air intercoolers are permitted d. The coolant of a water to air intercooler system must meet T.5.4.1"),
  ("IC.2.5.2", "If pop-off valves, recirculation valves, or heat exchangers (intercoolers) are used, they must be positioned in the intake system as shown in IC.2.4.2.b"),
  ("IC.2.5.3", "Plenums must not be located anywhere upstream of the throttle body For the purpose of definition, a plenum is any tank or volume that is a significant enlargement of the intake runner system"),
  ("IC.2.5.4", "The maximum permitted area of the inner diameter of the intake runner system between the restrictor and throttle body is 2825 mm2"),
  ("IC.2.6", "Connections to Intake Any crankcase or engine lubrication vent lines routed to the intake system must be connected upstream of the intake system restrictor."),
  ("IC.3.3.2", "The throttle actuation system must use two or more return springs located at the throttle body. Throttle Position Sensors (TPS) are NOT acceptable as return springs"),
  ("IC.3.3.3", "Failure of any component of the throttle system must not prevent the throttle returning to the closed position."),
  ("IC.5.2.1.a", "The Fuel System must meet these design criteria: The Fuel Tank is capable of being filled to capacity without manipulating the tank or the vehicle in any manner."),
  ("IC.5.2.1.b", "The Fuel System must meet these design criteria: During refueling on a level surface, the formation of air cavities or other effects that cause the fuel level observed at the sight tube to drop after movement or operation of the vehicle (other than due to consumption) are prevented."),
  ("IC.5.2.1.c", "The Fuel System must meet these design criteria: Spillage during refueling cannot contact the driver position, exhaust system, hot engine parts, or the ignition system."),
  ("IC.5.3.1.b", "Fuel Tanks made of a rigid material must: Not carry any structural loads; from Roll Hoops, suspension, engine or gearbox mounts"),
  ("IC.5.3.2", "Any Fuel Tank that is made from a flexible material, for example a bladder fuel cell or a bag tank: a. Must be enclosed in a rigid fuel tank container which is securely attached to the vehicle structure b. The Fuel Tank container may be load carrying"),
  ("IC.5.3.4", "The Fuel Tank, by design, must not have a variable capacity."),
  ("IC.5.3.5", "The Fuel System must have a provision for emptying the Fuel Tank if required."),
  ("IC.5.4.4.a", "A clear Fuel Filler Neck tube may be used as a sight tube. The clear tube must: Be compatible for long term contact with gasoline and ethanol"),
  ("IC.5.4.4.b", "A clear Fuel Filler Neck tube may be used as a sight tube. The clear tube must: Be protected from heat sources >60 deg C"),
  ("IC.5.4.4.c", "A clear Fuel Filler Neck tube may be used as a sight tube. The clear tube must: Have connections with beads or ridges for retention"),
  ("IC.5.4.5", "Fuel Level Line - A permanent, non movable fuel level line must be located between 12 mm and 25 mm below the top of the visible portion of the sight tube. This line will be used as the fill line for the Tilt Test, and before and after Endurance to measure the amount of fuel used during the Endurance Event."),
  ("IC.5.4.6", "The sight tube and fuel level line must be clearly visible to two individuals (one to fill the tank, the other to visually verify fill) without the need of assistance (artificial lighting, magnifiers, etc) or the need to remove any parts (body panels, etc)."),
  ("IC.5.4.7", "The individual filling the tank must have complete direct access to the filler neck opening with a standard two gallon gas can assembly. The gas can is minimum 25 cm wide x 25 cm deep x 35 cm high, with a 25 cm spout at the top"),
  ("IC.5.4.8", "The filler neck must have a fuel cap that can withstand severe vibrations or high pressures such as could occur during a vehicle rollover event"),
  ("IC.6.1", "Low Pressure Injection (LPI) Low Pressure fuel injection systems are those functioning at a pressure below 10 Bar. Most Port Fuel Injected (PFI) fuel systems are low pressure."),
  ("IC.6.1.2.b", "Fuel rail and mounting requirements: Non OEM fuel rails made from plastic, carbon fiber or rapid prototyping flammable materials are prohibited."),
  ("IC.6.1.2.c", "Fuel rail and mounting requirements: The fuel rail must be securely attached to the manifold, engine block or cylinder head with brackets and mechanical fasteners. Hose clamps, plastic ties, or safety wires do not meet this requirement."),
  ("IC.7.2.4", "Fibrous/absorbent material, (such as header wrap), must not be used on the outside of an exhaust manifold or exhaust system."),
  ("IC.7.3.2", "Manually adjustable tuning devices must require tools to change"),
  ("IC.7.4", "Connections to Exhaust Crankcase breathers that pass through the oil catch tank(s) to exhaust systems, or vacuum devices that connect directly to the exhaust system, are prohibited."),
  ("IC.7.5.1", "The vehicle must stay below the permitted sound level at all times IN.12.5"),
  ("T.5.4.1", "Water cooled engines must use only plain water with no additives of any kind"),
  ("T.5.5.1", "Any cooling or lubrication system must be sealed to prevent leakage"),
  ("T.5.6.2.a", "Catch cans must be: Able to hold boiling water without deformation"),
  ("T.5.6.2.c", "Catch cans must be: Positively retained, using no tie wraps or tape"),
  ("T.5.2.5", "Scatter shields may have multiple pieces. Any gaps must be small (< 3 mm)"),
  ("T.5.2.7.a", "Chain Drive - Scatter shields for chains must: Be made of 2.66 mm (0.105 inch) minimum thickness steel (no alternatives are permitted)"),
  ("T.5.2.10.c", "Finger Guards Mesh or perforated material may be used but must prevent the passage of a 12 mm diameter object through the guard."),
  ("IC.8.1", "Starter Each vehicle must start the engine using an onboard starter at all times"),
  ("IC.8.3.1", "Voltage between any two electrical connections must be Low Voltage T.9.1.2"),
  ("IC.9.1.3", "The international electrical symbol (a red spark on a white edged blue triangle) must be near the Primary Master Switch and the Cockpit Main Switch."),
  ("IC.9.4.2", "Location – The Cockpit Main Switch must be: a. In easy reach of the driver when in driving position wearing Harness b. Adjacent to the Steering Wheel c. Unobstructed by the Steering Wheel or any other part of the vehicle"),
  ("T.9.2.2", "All Low Voltage batteries must have Overcurrent Protection that trips at or below the maximum specified discharge current of the cells"),
  ("T.9.2.3", "The hot (ungrounded) terminal must be insulated"),
  ("T.9.2.4", "Any wet cell battery located in the driver compartment must be enclosed in a nonconductive marine type container or equivalent"),
  ("T.9.2.5", "Batteries or battery packs based on lithium chemistry must meet one of the two: a. Have a rigid, sturdy casing made from Nonflammable Material b. A commercially available battery designed as an OEM style replacement"),
  ("T.9.2.6", "All batteries using chemistries other than lead acid must be presented at Technical Inspection with markings identifying it for comparison to a datasheet or other documentation proving the pack and supporting electronics meet all rules requirements"),
  ("T.9.3.1.d", "Location Able to be easily operated from outside the vehicle"),
  ("T.9.3.2.a", "Characteristics Be of the rotary mechanical type"),
  ("T.9.3.2.b", "Characteristics Be rigidly mounted to the vehicle and must not be removed during maintenance"),
  ("T.9.3.2.c", "Characteristics Mounted where the rotary axis of the key is near horizontal and across the vehicle"),
  ("T.9.3.2.d", "Characteristics The ON position must be in the horizontal position and must be marked accordingly"),
  ("T.9.3.2.e", "Characteristics The OFF position must be clearly marked"),
  ("T.9.4.2", "The Inertia Switch must be: a. A resettable automotive crash sensor b. Mechanically and rigidly attached to the vehicle c. Removable to test functionality"),
  ("T.9.4.3.a", "Inertia Switch operation: Must trigger due to a longitudinal impact load which decelerates the vehicle at between 8 g and 11 g depending on the duration of the deceleration"),
  ("V.1.3.1", "The track and center of gravity must combine to provide sufficient rollover stability. See IN.11.2"),
  ("IN.11.2.2", "Vehicle does not roll when tilted at an angle of 60° to the horizontal, corresponding to 1.7 g"),
  ("F.8.2.2.a", "The outside profile requirement of the Anti Intrusion Plate depends on the method of attachment to the Front Bulkhead: " ++
    "Welded joints: the profile must align with or be more than the centerline of the Front Bulkhead tubes on all sides"),
  ("F.9.2", "All Fuel Tanks must be shielded from side or rear impact"),
  ("V.2.2.a", "The driver must have sufficient visibility to the front and sides of the vehicle"),
  ("V.2.2.b", "When seated in driving position, the driver must have a minimum field of vision of 100° to the left and the right sides"),
  ("V.2.2.c", "If mirrors are required for this rule, they must remain in position and adjusted to enable the required visibility " ++
    "throughout all Dynamic Events"),
  ("T.1.8.2", "The Firewall must extend sufficiently far upwards and/or rearwards and/or sideways where any point on the " ++
    "drivers body less than 100 mm above the bottom of the helmet of the tallest driver must not be in direct line of sight " ++
    "with any part given in T.1.8.1 above"),
  ("T.1.8.3.a", "Any Firewall must: Be a non permeable surface made from a rigid, Nonflammable Material"),
  ("T.1.8.4.a", "For EV or if batteries or battery packs with lithium chemistry are used: The Firewall or the part of the Firewall on the side towards the battery and/or Tractive System must be: Made of aluminum. The Firewall layer itself must not be aluminum tape."),
  ("T.1.8.4.b", "For EV or if batteries or battery packs with lithium chemistry are used: The Firewall or the part of the Firewall on the side towards the battery and/or Tractive System must be: Grounded, refer to EV.7.7 Grounding"),
  ("T.1.8.6.b", "Sealing Firewalls that have multiple panels must overlap and be sealed at the joints"),
  ("T.1.8.6.c", "Sealing Sealing between Firewalls must not be a stressed part of the Firewall"),
  ("VE.1.1.1.a", "The assigned vehicle number must appear on the vehicle as follows: Locations: in three places, on the front of the chassis and the left and right sides"),
  ("VE.1.1.1.b", "The assigned vehicle number must appear on the vehicle as follows: Height: 150 mm minimum"),
  ("VE.1.1.1.c", "The assigned vehicle number must appear on the vehicle as follows: Font: Block numbers (sans serif characters without italic, outline, shadow, or cursive numbers)"),
  ("VE.1.1.1.d", "The assigned vehicle number must appear on the vehicle as follows: Stroke Width and Spacing between numbers: 18 mm minimum"),
  ("VE.1.1.1.e", "The assigned vehicle number must appear on the vehicle as follows: Color: White numbers on a black background OR black numbers on a white background"),
  ("VE.1.1.1.f", "The assigned vehicle number must appear on the vehicle as follows: Background: round, oval, square or rectangular"),
  ("VE.1.1.1.g", "The assigned vehicle number must appear on the vehicle as follows: Spacing: 25 mm minimum between the edge of the numbers and the edge of the background"),
  ("VE.1.1.1.h", "The assigned vehicle number must appear on the vehicle as follows: The numbers must not be obscured by parts of the vehicle"),
  ("VE.1.1.2", "Additional letters or numerals must not show before or after the vehicle number"),
  ("VE.1.2.a", "School Name Each vehicle must clearly display the school name. Abbreviations are permitted if unique and generally recognized"),
  ("VE.1.2.b", "School Name Each vehicle must clearly display the school name. The name must be in Roman characters minimum 50 mm high on the left and right sides of the vehicle."),
  ("VE.1.2.c", "School Name Each vehicle must clearly display the school name. The characters must be put on a high contrast background in an easily visible location"),
  ("VE.1.3", "SAE Logo The SAE International Logo must be displayed on the front and/or the left and right sides of the vehicle in a prominent location"),
  ("VE.1.4", "Inspection Sticker The vehicle must have space for the Inspection Sticker(s) IN.15.2 that is: * A clear and unobstructed area, minimum 25 cm wide x 20 cm high * Located on the upper front surface of the nose along the vehicle centerline"),
  ("VE.1.5.1", "Each vehicle must have a functional, properly mounted transponder and/or RFID tag of the specified type(s)"),
  ("VE.2.1.1", "A Jacking Point must be provided at the rear of the vehicle"),
  ("VE.2.1.2.a", "The Jacking Point must be: Capable of supporting the vehicle weight and of engaging the Quick Jacks shown on the Event Website"),
  ("VE.2.1.2.b", "The Jacking Point must be: Visible to a person standing 1 m behind the vehicle"),
  ("VE.2.1.2.c", "The Jacking Point must be: Color: Orange"),
  ("VE.2.2.a", "Push Bar Each vehicle must have a removable device which attaches to the rear of the vehicle that: Lets two people, standing erect behind the vehicle, to push the vehicle around the competition site"),
  ("VE.2.2.b", "Push Bar Each vehicle must have a removable device which attaches to the rear of the vehicle that: Is capable of slowing and stopping the forward motion of the vehicle and pulling it rearwards"),
  ("VE.2.3.1", "Each team must have two or more fire extinguishers. a. One extinguisher must readily be available in the team’s paddock area b. One extinguisher must accompany the vehicle when moved using the Push Bar A commercially available on board fire system may be used instead of the fire extinguisher that accompanies the vehicle"),
  ("VE.2.3.2", "Hand held fire extinguishers must NOT be mounted on or in the vehicle"),
  ("VE.2.3.3.a", "Each fire extinguisher must meet these: Capacity: 0.9 kg (2 lbs)"),
  ("VE.2.3.3.b", "Each fire extinguisher must meet these: Working Medium: Dry chemical/dry powder. Aqueous Film Forming Foam (AFFF) and Halon extinguishers and systems are prohibited."),
  ("VE.2.3.3.c", "Each fire extinguisher must meet these: Equipped with a manufacturer installed pressure/charge gauge."),
  ("VE.2.3.3.d", "Each fire extinguisher must meet these: Minimum acceptable ratings: * USA, Canada & Brazil: 10BC or 1A 10BC * Europe: 34B or 5A 34B * Australia: 20BE or 1A 10BE"),
  ("VE.2.5.1", "The mounts for video/photographic cameras must be of a safe and secure design."),
  ("VE.2.5.2", "All camera installations must be approved at Technical Inspection."),
  ("VE.2.5.3", "Helmet mounted cameras and helmet camera mounts are prohibited."),
  ("VE.2.5.4", "The body of a camera or recording unit that weighs more than 0.25 kg must be secured at a minimum of two points on different sides of the camera body."),
  ("VE.2.5.5", "If a tether is used to restrain the camera, the tether length must be limited to prevent contact with the driver."),
  ("T.2.9", "Roll Bar Padding Any portion of the roll bar, roll bar bracing or Chassis which might be contacted by the driver’s helmet must be covered with a minimum thickness of 12 mm of padding which meets SFI Spec 45.1 or FIA 8857-2001."),
  ("VE.3.1.1", "Any Driver Equipment: a. Must be in good condition with no tears, rips, open seams, areas of significant wear, abrasions or stains which might compromise performance. b. Must fit properly c. May be inspected at any time"),
  ("VE.3.1.3", "Synthetic Material – Prohibited Shirts, socks or other undergarments (not to be confused with flame resistant underwear) made from nylon or any other synthetic material which could melt when exposed to high heat are prohibited."),
  ("VE.3.2.1", "The driver must wear a helmet which: a. Is closed face with an integral, immovable chin guard b. Contains an integrated visor/face shield supplied with the helmet c. Meets an approved standard d. Is properly labeled for that standard"),
  ("VE.3.2.2", "Acceptable helmet standards are listed below. Any additional approved standards are shown on the Technical Inspection Form or the FAQ on the Event Website a. Snell K2015, K2020, M2015, M2020D, M2020R, M2025D, M2025R, SA2015, SA2020, SA2025 b. SFI Specs 31.1/2015, 41.1/2015 c. FIA Standards FIA 8860-2010 (or newer), FIA 8859-2015 (or newer)"),
  ("VE.3.3.1", "Driver Suit A one piece suit, made from a minimum of two layers of Flame Resistant Material that covers the body from the neck to the ankles and the wrists. Each suit must meet one or more of these standards and be labeled as such: * SFI 3.2A/5 (or higher ex: /10, /15, /20) * SFI 3.4/5 (or higher ex: /10, /15, /20) * FIA Standard 1986 * FIA Standard 8856-2000 * FIA Standard 8856-2018"),
  ("VE.3.3.3", "Balaclava A Balaclava (head sock) which covers the driver’s head, hair and neck, made from Flame Resistant Material"),
  ("VE.3.3.4", "Socks Socks made from Flame Resistant Material that cover the bare skin between the driver’s suit and the Shoes."),
  ("VE.3.3.5", "Shoes Shoes or boots made from Flame Resistant Material that meet an approved standard and labeled as such: * SFI Spec 3.3 * FIA Standard 8856-2000 * FIA Standard 8856-2018"),
  ("VE.3.3.6", "Gloves Gloves made from Flame Resistant Material. Gloves of all leather construction or fire retardant gloves constructed using leather palms with no insulating Flame Resistant Material underneath are not acceptable."),
  ("VE.3.3.7.a", "Arm Restraints Arm restraints must be worn in a way that the driver can release them and exit the vehicle unassisted regardless of the vehicle’s position."),
  ("VE.3.3.7.b", "Arm Restraints Arm restraints must be commercially manufactured. Arm restraints certified to SFI Spec 3.3 and labeled as such meet this requirement."),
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

def evaluateSystemsRule (d : Design) (id : String) (look : Look := lookPlain) : RuleResult :=
  let rs := (systemsChecks.filter (·.id == id)).map (readingWith look d)
  let text := (systemsTexts.lookup id).getD (layoutText id)
  match systemsNotes.lookup id with
  | some note =>
    if rs.any (·.verdict == .no) then { id, text, status := combine rs, note := "", readings := rs }
    else { id, text, status := .needsEvidence, note, readings := rs }
  | none => { id, text, status := combine rs, note := "", readings := rs }

def evaluateSystems (d : Design) (strict : Bool) (look : Look := lookPlain) : Run :=
  evaluateWith (fun x => ((systemsChecks.map (·.id)).eraseDups).map (evaluateSystemsRule x · look)) "the car systems" d strict

end Fsae
