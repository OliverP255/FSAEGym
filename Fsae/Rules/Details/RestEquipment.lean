import Fsae.Rules.Details.RestTechnical
import Fsae.Rules.Details.Powertrain

/-! # The parts of VE and IC that no other check decides (see `RestFrame.lean`) -/

namespace Fsae.Detail

/-! ## VE.1 and VE.2 -/

def places (s : String) (ps : List String) (c : Cond) : Cond := ps.foldr (fun p acc => .any s (among "place" [p] ps) &. acc) (.all s c)
def VE_1_1_1 : DetailRule := ⟨"VE.1.1.1", "h: no part of the vehicle hides any of the number on the front, left or right. The rest is decided by systems-check", places "vehicleNumbers" ["front", "left", "right"] (eq "hiddenAreaMm2" 0), "", false⟩
def VE_1_1_2 : DetailRule := ⟨"VE.1.1.2", "no letter or numeral stands before or after any vehicle number on the same background", some_ "vehicleNumbers" (eq "otherCharactersBeside" 0), "", false⟩
def VE_1_2 : DetailRule := ⟨"VE.1.2", "the school's name, or an abbreviation that no other registered school uses, is on the left and right sides with nothing hiding it, in Roman characters 50 mm high or more, above any other script, with a contrast of 3 to 1 or more to its background (the least that the web accessibility guidelines set for large text; the rule gives no number)",
  places "schoolNames" ["left", "right"] (w "name" ["full", "uniqueAbbreviation"] ["sharedAbbreviation", "nickname"] &. eq "hiddenAreaMm2" 0 &. w "script" ["romanOnly", "romanUppermost"] ["otherUppermost", "noRoman"] &. 50 ≤. "heightMm" &. 3 ≤. "contrastRatio"), "whether an abbreviation is generally recognized, which the organizers judge", false⟩
def VE_1_3 : DetailRule := ⟨"VE.1.3", "the SAE International Logo is on the front, left or right of the vehicle, with nothing hiding it, and 50 mm high or more. The rule says prominent and gives no number; 50 mm is what VE.1.2 asks of the school's name",
  some_ "saeLogos" (w "place" ["front", "left", "right"] ["rear", "top", "underside", "cockpit"] &. eq "hiddenAreaMm2" 0 &. 50 ≤. "heightMm"), "", false⟩
def VE_1_4 : DetailRule := ⟨"VE.1.4", "the area for the Inspection Sticker is 250 x 200 mm or more, clear, on the upper front of the nose, and the vehicle centerline goes through it",
  one "stickerArea" (250 ≤. "widthMm" &. 200 ≤. "heightMm" &. eq "obstructedAreaMm2" 0 &. w "place" ["upperFrontOfNose"] ["sideOfNose", "cockpitFront", "sidePod"] &. 2 * .f "middleFromCenterlineMm" ≤. "widthMm"), "", false⟩
def jack (c : Cond) : Cond := some_ "jackingPoints" c
def VE_2_1_1 : DetailRule := ⟨"VE.2.1.1", "there is a Jacking Point, and it is behind the rear axle or at it", jack (0 ≤. "behindRearAxleMm"), "", false⟩
def VE_2_1_2 : DetailRule := ⟨"VE.2.1.2", "a: the Jacking Point holds the vehicle's weight and the Quick Jack's hooks fit round it and between what is beside it. b: nothing hides it from a person 1 m behind. f: its lower 180° are bare over 280 mm or more. g: 300 mm or more of it is open to the rear. The rest is decided by layout-check and systems-check",
  jack (.f "vehicleWeightN" ≤. "strengthN" &. .f "quickJackWidthMm" ≤. "clearWidthMm" &. .f "odMm" ≤. "quickJackHookMm" &. eq "hiddenFromBehindMm" 0 &. 180 ≤. "bareArcDeg" &. 280 ≤. "bareLengthMm" &. 300 ≤. "openToRearMm"), "", false⟩
def VE_2_2 : DetailRule := ⟨"VE.2.2", "the push bar comes off the rear of the vehicle; two people fit at it side by side (600 mm each) and stand erect, with its grip 800 to 1200 mm above the ground; and it takes the load of stopping the vehicle and of pulling it back. The rule gives no numbers; these are this check's readings",
  one "pushBar" (w "fitsTo" ["rear"] ["front", "side"] &. w "attachment" ["quickRelease", "hooks", "pins"] ["welded", "permanentBolts"] &. 1200 ≤. "gripWidthMm" &. within 800 "gripHeightMm" 1200 &. .f "stoppingLoadN" ≤. "pushStrengthN" &. .f "stoppingLoadN" ≤. "pullStrengthN" &. 0 <. "stoppingLoadN"), "", false⟩
def atPlace (p : String) : Cond := among "place" [p] ["paddock", "pushBar", "onVehicle"]
def VE_2_3_1 : DetailRule := ⟨"VE.2.3.1", "the team has two or more extinguishers, one in the paddock and one that goes with the vehicle on the push bar; or one in the paddock and a commercial on board fire system",
  .any "fireExtinguishers" (atPlace "paddock") &. ((2 ≤. .count "fireExtinguishers" &. .any "fireExtinguishers" (atPlace "pushBar")) |. some_ "onboardFireSystems" (w "madeBy" ["commercial"] ["team"])), "", false⟩
def VE_2_3_2 : DetailRule := ⟨"VE.2.3.2", "every hand held extinguisher is kept in the paddock or on the push bar, not on or in the vehicle", some_ "fireExtinguishers" (among "place" ["paddock", "pushBar"] ["paddock", "pushBar", "onVehicle"]), "", false⟩
def ratingIn (s : String) : Cond := among "ratingSystem" [s] ["UL", "EN3", "AS1850"]
def VE_2_3_3 : DetailRule := ⟨"VE.2.3.3", "every extinguisher holds 0.9 kg or more of dry chemical or powder, has its maker's pressure gauge, and is rated 10 B:C or more (UL), 34 B (EN 3), or 20 B:E or 1A 10 B:E (AS/NZS 1850)",
  some_ "fireExtinguishers" (.q (9/10) ≤. "capacityKg" &. w "medium" ["dryChemical"] ["AFFF", "halon", "carbonDioxide", "water"] &. w "gauge" ["makers"] ["none", "added"] &.
    ((ratingIn "UL" &. 10 ≤. "ratingB") |. (ratingIn "EN3" &. 34 ≤. "ratingB") |. (ratingIn "AS1850" &. (20 ≤. "ratingB" |. (1 ≤. "ratingA" &. 10 ≤. "ratingB"))))), "", false⟩
def camera (c : Cond) : Cond := .all "cameraMounts" c
def VE_2_5_1 : DetailRule := ⟨"VE.2.5.1", "every camera mount is held by bolts, screws or a metal clamp, has no sharp edge towards a person, and holds 20 times the camera's weight. The rule says safe and secure and gives no number; 20 is this check's reading. An empty list means there is none",
  camera (w "heldBy" ["bolts", "screws", "metalClamp"] ["suctionCup", "tape", "adhesive", "tieWraps"] &. eq "sharpEdges" 0 &. .q (20 * 981 / 100) * "cameraKg" ≤. "strengthN"), "the officials' approval", false⟩
def VE_2_5_3 : DetailRule := ⟨"VE.2.5.3", "no camera or camera mount is on a helmet. An empty list means there is none", camera (w "mountedOn" ["frame", "rollHoop", "bodywork"] ["helmet", "driver"]), "", false⟩
def VE_2_5_4 : DetailRule := ⟨"VE.2.5.4", "every camera of more than 0.25 kg is held at two or more points, on two or more sides of its body. An empty list means there is none",
  camera (.f "cameraKg" ≤. .q (1/4) |. (2 ≤. "securingPoints" &. 2 ≤. "sidesSecured")), "", false⟩
def VE_2_5_5 : DetailRule := ⟨"VE.2.5.5", "the camera's tether, if it has one, is too short to let it reach the driver. An empty list means there is no camera", camera (w "tether" ["none"] ["fitted"] |. .f "tetherMm" <. "tetherPointToDriverMm"), "", false⟩

/-! ## VE.3: what the team's drivers wear -/

def flameResistant : Cond := w "material" ["nomex", "carbonX", "indura", "PBI", "proban"] ["cotton", "polyester", "nylon", "leather"]
def VE_3_1_3 : DetailRule := ⟨"VE.3.1.3", "no shirt, sock or undergarment has any fiber that melts. An empty list means the drivers wear none but flame resistant ones",
  .all "undergarments" (w "fiber" ["cotton", "wool", "silk", "aramid", "modacrylic"] ["nylon", "polyester", "polypropylene", "elastane", "acrylic"] &. eq "meltingFiberPercent" 0), "", false⟩
def helmet (c : Cond) : Cond := some_ "helmets" c
def helmetStandards : List String := ["K2015", "K2020", "M2015", "M2020D", "M2020R", "M2025D", "M2025R", "SA2015", "SA2020", "SA2025", "SFI31.1/2015", "SFI41.1/2015"]
def oldHelmets : List String := ["DOT", "ECE22.05", "K2010", "M2010", "SA2010", "none"]
def goodHelmet : Cond := w "standard" helmetStandards (["FIA8860", "FIA8859"] ++ oldHelmets) |. (w "standard" ["FIA8860"] (["FIA8859"] ++ helmetStandards ++ oldHelmets) &. 2010 ≤. "standardYear") |.
  (w "standard" ["FIA8859"] (["FIA8860"] ++ helmetStandards ++ oldHelmets) &. 2015 ≤. "standardYear")
def VE_3_2_1 : DetailRule := ⟨"VE.3.2.1", "every helmet is closed face with a chin guard in one piece with it, has its maker's own visor, meets a standard of VE.3.2.2, and carries the label of that standard",
  helmet (w "chinGuard" ["onePiece"] ["hinged", "none"] &. w "visor" ["makers"] ["none", "aftermarket", "goggles"] &. goodHelmet &. w "label" ["thatStandard"] ["none", "otherStandard"]), "", false⟩
def VE_3_2_2 : DetailRule := ⟨"VE.3.2.2", "every helmet meets one of the Snell or SFI standards named, or FIA 8860 of 2010 or later, or FIA 8859 of 2015 or later", helmet goodHelmet, "standards that the FAQ or the Technical Inspection Form adds", false⟩
def VE_3_3_1 : DetailRule := ⟨"VE.3.3.1", "every suit is one piece of two or more layers of flame resistant material, leaves no skin bare from neck to ankles and wrists, and is labeled SFI 3.2A or 3.4 of level 5 or more, FIA 1986 or FIA 8856-2000 or -2018",
  some_ "driverSuits" (eq "pieces" 1 &. 2 ≤. "layers" &. flameResistant &. eq "bareNeckToAnklesAndWristsMm" 0 &. ((w "label" ["SFI3.2A", "SFI3.4"] ["FIA1986", "FIA8856-2000", "FIA8856-2018", "none"] &. 5 ≤. "SFILevel") |.
    w "label" ["FIA1986", "FIA8856-2000", "FIA8856-2018"] ["SFI3.2A", "SFI3.4", "none"])), "", false⟩
def VE_3_3_3 : DetailRule := ⟨"VE.3.3.3", "every balaclava is of flame resistant material, and covers head, hair and neck", some_ "balaclavas" (flameResistant &. w "covers" ["headHairAndNeck"] ["headOnly", "faceOnly"]), "", false⟩
def VE_3_3_4 : DetailRule := ⟨"VE.3.3.4", "the socks are of flame resistant material, and leave no skin bare between suit and shoes", some_ "driverSocks" (flameResistant &. eq "bareSuitToShoesMm" 0), "", false⟩
def VE_3_3_5 : DetailRule := ⟨"VE.3.3.5", "the shoes are of flame resistant material, and are labeled SFI 3.3 or FIA 8856-2000 or -2018", some_ "driverShoes" (flameResistant &. w "label" ["SFI3.3", "FIA8856-2000", "FIA8856-2018"] ["none"]), "", false⟩
def VE_3_3_6 : DetailRule := ⟨"VE.3.3.6", "the gloves are of flame resistant material, and any leather palm has flame resistant material under it", some_ "driverGloves" (flameResistant &. w "palm" ["flameResistant", "leatherOverFlameResistant"] ["leatherAlone"]), "", false⟩
def VE_3_3_7 : DetailRule := ⟨"VE.3.3.7", "the arm restraints come off with the harness buckle, or by the driver's own hand, with the vehicle upright, on either side or upside down; and were made commercially",
  some_ "armRestraints" (w "releasedBy" ["harnessBuckle", "driversHand"] ["helper", "tool"] &. eq "positionsWhereItSticks" 0 &. w "madeBy" ["commercial"] ["team"]), "how they are worn", false⟩

/-! ## IC.2 and IC.3 -/

def IC_2_2_2 : DetailRule := ⟨"IC.2.2.2", "every part of the intake less than 350 mm above the ground is wholly behind structure of Size B steel tube (F.6.4), or as stiff and strong (F.7.5), from the side and from the rear. An empty list means no part is so low",
  .all "lowIntakeParts" (eq "uncoveredFromSideMm" 0 &. eq "uncoveredFromRearMm" 0 &. sizeBOrEqual), "", false⟩
def restrictor (c : Cond) : Cond := one "restrictor" c
def IC_2_4_1 : DetailRule := ⟨"IC.2.4.1", "the one restrictor has a circular bore, and there is no other way for air into the engine behind it: no leak, no open vent, no second inlet", restrictor (w "bore" ["circular"] ["oval", "slot", "severalHoles"] &. eq "otherAirInletsMm2" 0), "", false⟩
def IC_2_4_5 : DetailRule := ⟨"IC.2.4.5", "the restrictor's bore is in one solid part of metal, rigid plastic or laminate, fixed so that it cannot move", restrictor (w "material" ["aluminum", "steel", "rigidPlastic", "laminate"] ["rubber", "silicone", "flexiblePlastic"] &. eq "movingParts" 0 &. eq "playInMountMm" 0), "", false⟩
def boosted (c : Cond) : Cond := .all "forcedInduction" c
def coolers : List String := ["none", "airToAir", "waterToAir"]
def IC_2_5_1 : DetailRule := ⟨"IC.2.5.1", "an intercooler is downstream of the throttle body, loses its heat to ambient air only, is air to air or water to air, and a water one holds plain water only (T.5.4.1). An empty list means the engine is naturally aspirated",
  boosted (among "intercooler" ["none"] coolers |. (among "intercooler" ["airToAir", "waterToAir"] coolers &. .f "throttleAlongIntakeMm" <. "intercoolerAlongIntakeMm" &. w "heatGoesTo" ["ambientAir"] ["ice", "sprayedWater", "refrigerant", "fuel"] &.
    (among "intercooler" ["airToAir"] coolers |. eq "coolantAdditivesPercent" 0))), "", false⟩
def IC_2_5_2 : DetailRule := ⟨"IC.2.5.2", "every pop-off valve, recirculation valve and intercooler is between the restrictor and the engine, where IC.2.4.2.b puts compressor and throttle, and lets in no air from behind the restrictor. An empty list means there is none",
  .all "boostValvesAndCoolers" (.f "restrictorAlongIntakeMm" <. "alongIntakeMm" &. .f "alongIntakeMm" <. "engineAlongIntakeMm" &. eq "airLetInMm2" 0), "", false⟩
def IC_2_5_4 : DetailRule := ⟨"IC.2.5.4", "between the restrictor and the throttle body of a boosted engine no inside area is more than 2825 mm². An empty list means the engine is naturally aspirated", boosted (.f "greatestAreaToThrottleMm2" ≤. 2825), "", false⟩
def IC_2_6 : DetailRule := ⟨"IC.2.6", "every crankcase or lubrication vent that goes to the intake joins it upstream of the restrictor. An empty list means none does", .all "ventsToIntake" (.f "joinsAlongIntakeMm" <. "restrictorAlongIntakeMm"), "", false⟩
def IC_3_3_1 : DetailRule := ⟨"IC.3.3.1", "the throttle cable or rod rubs with less force than the weakest return force; bends no tighter and pulls no further off its axis than its maker allows, so it cannot bind; is 50 mm or more from the exhaust and out of its stream; and is in a conduit, behind a guard or out of reach where the driver's feet go. A car with a mechanical throttle has one or more",
  (noEtc =>. 1 ≤. .count "throttleCables") &. .all "throttleCables" (.f "greatestFrictionN" <. "weakestReturnForceN" &. .f "makersLeastBendRadiusMm" ≤. "leastBendRadiusMm" &. .f "pullOffAxisDeg" ≤. "makersGreatestOffAxisDeg" &.
    50 ≤. "gapToExhaustMm" &. 0 <. "gapToExhaustStreamMm" &. w "atTheFeet" ["conduit", "guard", "outOfReach"] ["bare"]), "", false⟩
def IC_3_3_3 : DetailRule := ⟨"IC.3.3.3", "after the failure of any one part of the throttle system, each return spring and the cable among them, the torque that still closes the throttle is more than what holds it open",
  .any "throttleFailures" (w "part" ["returnSpring"] ["cable", "pedal", "linkage", "shaft"]) &. .any "throttleFailures" (w "part" ["cable", "linkage"] ["returnSpring", "pedal", "shaft"]) &.
    .all "throttleFailures" (.f "holdingOpenNmm" <. "stillClosingNmm"), "", false⟩

/-! ## IC.5 -/

def IC_5_2_1 : DetailRule := ⟨"IC.5.2.1", "on level ground the tank fills to the top through its neck, with no volume above where the fuel reaches; no pocket traps air that later moves and lowers the level in the sight tube; and fuel spilt at the neck runs to the ground outside, past nothing hot, no ignition part and not the driver",
  one "refuelling" (eq "volumeNotFilledMl" 0 &. eq "airPocketMl" 0 &. w "spillRunsTo" ["groundOutside", "drainedTray"] ["cockpit", "exhaust", "engine", "ignition"]), "", false⟩
def IC_5_2_2 : DetailRule := ⟨"IC.5.2.2", "F.9.1.1 and F.9.2 are met. F.9.1.2 and IC.1.2 are decided by layout-check", F_9_1_1.cond &. F_9_2.cond, "", false⟩
def IC_5_2_3 : DetailRule := ⟨"IC.5.2.3", "T.1.8.1 and T.1.8.2 are met, with the Fuel Tank among the parts they separate", T_1_8_1.cond &. T_1_8_2.cond, "", false⟩
def tank (c : Cond) : Cond := one "fuelTank" c
def rigidWall : Cond := w "wall" ["rigid"] ["flexible"]
def tankHeld : Cond := .f "greatestMountLoadN" ≤. "mountStrengthN" &. w "mountedTo" ["frame"] ["bodywork", "floorPanel", "engine"]
def IC_5_3_1 : DetailRule := ⟨"IC.5.3.1", "a rigid tank is held to the frame by mounts stronger than their greatest load, which pass no load into the tank when the chassis flexes, and carries no load of the hoops, suspension, engine or gearbox",
  tank (w "wall" ["flexible"] ["rigid"] |. (tankHeld &. eq "loadFromChassisFlexN" 0 &. eq "structuralLoadN" 0)), "", false⟩
def IC_5_3_2 : DetailRule := ⟨"IC.5.3.2", "the tank is rigid; or it is wholly inside a rigid container held to the frame by mounts stronger than their greatest load", tank (rigidWall |. (w "container" ["rigid"] ["none", "soft"] &. eq "tankOutsideContainerMm" 0 &. tankHeld)), "", false⟩
def IC_5_3_4 : DetailRule := ⟨"IC.5.3.4", "the tank holds the same volume in every state it can be put in: no insert, bag, baffle or valve changes it", tank (eq "leastCapacityL" "greatestCapacityL" &. 0 <. "leastCapacityL"), "", false⟩
def IC_5_4_3 : DetailRule := ⟨"IC.5.4.3", "a clear sight tube that fuel does not attack shows 125 mm or more of height, is 6 mm or more inside, and its visible part starts above the top of the tank",
  one "sightTube" (w "material" ["fluoropolymer", "fuelGradePolyurethane", "glass", "nylon"] ["vinyl", "acrylic", "polycarbonate"] &. 125 ≤. "visibleHeightMm" &. 6 ≤. "insideDiameterMm" &. 0 ≤. "bottomAboveTankMm"), "", false⟩
def IC_5_4_4 : DetailRule := ⟨"IC.5.4.4", "a clear filler neck used as a sight tube is of a material that gasoline and ethanol do not attack, has a heat shield between it and everything over 60 °C, and has beads or ridges at both ends. An empty list means the neck is not clear",
  .all "clearFillerNecks" (w "material" ["fluoropolymer", "fuelGradePolyurethane", "glass"] ["vinyl", "acrylic", "polycarbonate"] &. (.f "hottestNeighbourC" ≤. 60 |. w "shieldToHeat" ["metalShield", "insulation"] ["none"]) &. 2 ≤. "endsBeadedOrRidged"), "", false⟩
def IC_5_4_5 : DetailRule := ⟨"IC.5.4.5", "the fuel level line is 12 to 25 mm below the top of the visible part of the sight tube, and is made so that it cannot be moved or wiped off",
  one "fuelLevelLine" (within 12 "belowVisibleTopMm" 25 &. w "madeBy" ["engraved", "etched", "paintedUnderSeal", "fixedBand"] ["tape", "marker", "slidingRing", "tieWrap"]), "the use of the line at the event", false⟩
def IC_5_4_6 : DetailRule := ⟨"IC.5.4.6", "two people, one filling and one beside the car, each see the whole sight tube and the level line from where they stand, by daylight, with no part taken off",
  2 ≤. .count "sightTubeViewers" &. .all "sightTubeViewers" (eq "hiddenHeightMm" 0 &. eq "partsToTakeOff" 0 &. w "aid" ["none"] ["lamp", "mirror", "magnifier"]), "", false⟩
def IC_5_4_7 : DetailRule := ⟨"IC.5.4.7", "over the filler there is clear space for a gas can 250 mm wide, 250 mm deep and 350 mm high, near enough that its 250 mm spout reaches the opening, with no part taken off",
  one "fillerAccess" (250 ≤. "clearWidthMm" &. 250 ≤. "clearDepthMm" &. 350 ≤. "clearHeightMm" &. .f "canToOpeningMm" ≤. 250 &. eq "partsToTakeOff" 0), "", false⟩
def IC_5_6_2 : DetailRule := ⟨"IC.5.6.2", "every fuel vent line has a check valve that is shut by less than the head of fuel on it with the tank upside down, and holds that head",
  some_ "fuelVentLines" (w "checkValve" ["fitted"] ["none"] &. .f "valveShutsByKPa" ≤. "invertedHeadKPa" &. .f "invertedHeadKPa" ≤. "valveHoldsKPa"), "", false⟩
def IC_5_6_3 : DetailRule := ⟨"IC.5.6.3", "the open end of every fuel vent line is outside the bodywork, whichever way it goes out", some_ "fuelVentLines" (0 <. "endOutsideBodyworkMm"), "", false⟩

/-! ## IC.7 to IC.9 -/

def exhaustNear : List String := ["fuelSystem", "oilSystem", "brakeLine", "composite", "battery", "otherFlammable"]
def IC_7_1_1 : DetailRule := ⟨"IC.7.1.1", "between the exhaust and every part of the fuel and oil systems, brake lines, composites, batteries and flammable materials there is what T.1.6.3 asks: no contact or 8 mm of insulation, an air gap of 25 mm, and a solid metal shield of 0.4 mm, or reflective foil with the insulation",
  (["fuelSystem", "oilSystem", "brakeLine"].foldr (fun p acc => .any "exhaustNeighbours" (among "part" [p] exhaustNear) &. acc) (.all "exhaustNeighbours" heatApart)), "", false⟩
def IC_7_2_3 : DetailRule := ⟨"IC.7.2.3", "every part of the exhaust that sticks out of the side of the body ahead of the Main Hoop is behind a guard that leaves none of it in reach and is itself 60 °C or less outside (the limit of T.1.6.1). An empty list means none does",
  .all "exhaustOutsideBody" (w "guard" ["metalGuard", "laminateGuard"] ["none", "wrap"] &. eq "reachableAreaMm2" 0 &. .f "guardOutsideC" ≤. 60), "", false⟩
def IC_7_2_4 : DetailRule := ⟨"IC.7.2.4", "the outside of every part of the exhaust is bare or plated metal, a hard coating or a metal shield, with nothing fibrous or absorbent on it", some_ "exhaustOutsides" (w "outside" ["bareMetal", "ceramicCoating", "metalShield"] ["fiberWrap", "fabric", "blanket", "foam"]), "", false⟩
def IC_7_3_2 : DetailRule := ⟨"IC.7.3.2", "every tuning device of the exhaust that is set by hand needs one tool or more. An empty list means there is none", .all "exhaustTuningDevices" (w "setBy" ["engineController"] ["hand"] |. 1 ≤. "toolsNeeded"), "", false⟩
def IC_7_4 : DetailRule := ⟨"IC.7.4", "nothing joined to the exhaust comes from the crankcase, a catch tank or a vacuum device", .all "exhaustConnections" (w "from" ["cylinderHead", "oxygenSensor", "temperatureSensor"] ["crankcaseBreather", "oilCatchTank", "vacuumDevice"]), "", false⟩
def IC_8_1 : DetailRule := ⟨"IC.8.1", "the starter and the battery that feeds it are on the vehicle, and it has the torque to crank the engine", one "starter" (w "place" ["onVehicle"] ["onCart", "none"] &. w "fedBy" ["onboardBattery"] ["externalBattery", "hand", "pushStart"] &. .f "crankingTorqueNm" ≤. "starterTorqueNm"), "", false⟩
def IC_9_1_3 : DetailRule := ⟨"IC.9.1.3", "a red spark on a white edged blue triangle is within a hand's length (160 mm; the rule gives no number) of the Primary Master Switch, and another of the Cockpit Main Switch",
  (["primaryMasterSwitch", "cockpitMainSwitch"].foldr (fun p acc => .any "switchSymbols" (among "beside" [p] ["primaryMasterSwitch", "cockpitMainSwitch"]) &. acc)
    (.all "switchSymbols" (w "sign" ["redSparkOnWhiteEdgedBlueTriangle"] ["yellowTriangle", "text", "none"] &. .f "toSwitchMm" ≤. handLength))), "", false⟩
def IC_9_3_1 : DetailRule := ⟨"IC.9.3.1", "T.9.3.1 b and d and T.9.3.2 are met", T_9_3_1.cond &. T_9_3_2.cond, "", false⟩
def IC_9_4_2 : DetailRule := ⟨"IC.9.4.2", "for every driver, belted in, the Cockpit Main Switch is within reach; it is within a hand's length (160 mm; the rule says adjacent and gives no number) of the Steering Wheel's rim; and neither the wheel, at any angle, nor anything else is in the way of the hand",
  some_ "cockpitMainSwitchUse" (.f "fromShoulderMm" ≤. "armReachMm" &. .f "toSteeringWheelRimMm" ≤. handLength &. eq "thingsInTheWay" 0), "", false⟩

def restEquipmentRules : List DetailRule := [VE_1_1_1, VE_1_1_2, VE_1_2, VE_1_3, VE_1_4, VE_2_1_1, VE_2_1_2, VE_2_2, VE_2_3_1, VE_2_3_2, VE_2_3_3, VE_2_5_1, VE_2_5_3, VE_2_5_4, VE_2_5_5, VE_3_1_3, VE_3_2_1, VE_3_2_2, VE_3_3_1,
  VE_3_3_3, VE_3_3_4, VE_3_3_5, VE_3_3_6, VE_3_3_7, IC_2_2_2, IC_2_4_1, IC_2_4_5, IC_2_5_1, IC_2_5_2, IC_2_5_4, IC_2_6, IC_3_3_1, IC_3_3_3, IC_5_2_1, IC_5_2_2, IC_5_2_3, IC_5_3_1, IC_5_3_2, IC_5_3_4, IC_5_4_3, IC_5_4_4,
  IC_5_4_5, IC_5_4_6, IC_5_4_7, IC_5_6_2, IC_5_6_3, IC_7_1_1, IC_7_2_3, IC_7_2_4, IC_7_3_2, IC_7_4, IC_8_1, IC_9_1_3, IC_9_3_1, IC_9_4_2]

end Fsae.Detail
