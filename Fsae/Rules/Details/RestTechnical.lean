import Fsae.Rules.Details.RestFrame
import Fsae.Rules.Details.Cockpit

/-! # The parts of T that no other check decides (see `RestFrame.lean`) -/

namespace Fsae.Detail

/-! ## T.1 -/

def t11 : Cond := .any "cockpitObstacles" (among "kind" ["structure"] obstacleKinds) &. .any "cockpitObstacles" (among "kind" ["firewall"] obstacleKinds) &. t11Reached ≤. t11Needed
def T_1_1_1 : DetailRule := ⟨"T.1.1.1", "the T.1.1 template (400 mm wide in front, 550 at its widest, 350 behind, 600 long), held level on the centreline and lowered from above everything in the cockpit, gets down to the height of T.1.1.2 between the two Roll Hoops (it may go on under the top of the Front Hoop). Lean works out every place it can be between the listed obstacles, moving it only down and fore and aft, so it finds a way if there is one and says no if there is none",
  t11, "", false⟩
def T_1_1_2 : DetailRule := ⟨"T.1.1.2", "the template of T.1.1.1 gets to 25 mm below the lowest point of the top of the Side Impact Structure, and to 320 mm or less above the lowest point of the frame, both worked out from the frame", t11, "", false⟩
def T_1_1_3 : DetailRule := ⟨"T.1.1.3", "on its way down the template of T.1.1.1 may move fore and aft, as far as it is free to at each height", t11, "", false⟩
def T_1_1_4 : DetailRule := ⟨"T.1.1.4", "the steering wheel, steering column, seat and padding are out of the way of the template of T.1.1.1, and a shifter only if it comes out with the steering wheel. Firewalls, cables, wires, hoses, tubes and everything else listed are in its way", t11, "", false⟩
def t12 : Cond := .any "cockpitObstacles" (among "kind" ["structure"] obstacleKinds) &. .any "cockpitObstacles" (among "kind" ["seat"] obstacleKinds) &.
  one "cockpitTest" (.f "rearmostPedalFaceMm" - 100 ≤. t12Reached &. eq "pedalsFromForwardmostMm" 0)
def T_1_2_1 : DetailRule := ⟨"T.1.2.1", "the T.1.2 template (350 x 350 mm with 50 mm corners cut off, 7 mm thick), upright and across the car, gets through the cockpit as T.1.2.2 says, under the top of the Front Hoop. Lean works out every height it can be at between the listed obstacles, so it finds a way if there is one and says no if there is none", t12, "", false⟩
def T_1_2_2 : DetailRule := ⟨"T.1.2.2", "the template of T.1.2.1 is lowered in from above between the Main Hoop and the steering column, and moves forward to 100 mm behind the face of the rearmost pedal, up and down as far as it is free to", t12, "", false⟩
def T_1_2_3 : DetailRule := ⟨"T.1.2.3", "for the test of T.1.2.1 the pedals are fully forward. The steering wheel is out of the way, and padding that comes out by hand with the driver in the seat. The seat, steering column, cables, hoses and everything else listed are in the way, except within the middle 50 mm", t12, "", false⟩
def T_1_3_4 : DetailRule := ⟨"T.1.3.4", "every cover over a suspension or steering mounting point comes off. An empty list means there is no cover",
  .all "suspensionCovers" (w "heldBy" ["screws", "quarterTurns", "clips", "hookAndLoop"] ["adhesive", "welds", "rivets", "laminate"]), "", false⟩
def T_1_4_1 : DetailRule := ⟨"T.1.4.1", "the accelerator pedal works the engine's throttle; its return force is more than all that holds it back, so it goes back to 0%; and a solid stop, as strong as the driver's push, ends its travel before the cable, actuator or sensor reaches its own limit",
  one "acceleratorTravel" (w "controls" ["engineThrottle"] ["brakes", "clutch", "nothing"] &. eq "releasedPercent" 0 &. .f "greatestResistanceN" <. "returnForceN" &. w "stop" ["solidStop"] ["cable", "sensorEnd", "none"] &.
    .f "travelAtStopMm" <. "travelAtPartLimitMm" &. .f "driversPushN" ≤. "stopStrengthN"), "", false⟩
def T_1_4_2 : DetailRule := ⟨"T.1.4.2", "every mechanism of the throttle system that could jam, a gear or linkage for one, is behind a cover with no opening a stone could pass (3 mm, as T.1.7.4; the rule gives no number). An empty list means there is none",
  .all "throttleMechanisms" (w "cover" ["solidCover", "sealedHousing"] ["none", "fabric"] &. .f "largestOpeningMm" ≤. 3), "", false⟩
def T_1_5_1 : DetailRule := ⟨"T.1.5.1", "the seat's lowest point is no lower than the top of the lowest structural tube in side view; or a lengthways tube of Size B passes under that point",
  one "seatProtection" (.f "lowestTubeTopMm" ≤. "seatLowestMm" |. (w "tubeUnderLowestPoint" ["lengthways"] ["crossways", "none"] &. sizeB)), "", false⟩

/-- T.1.6.3 between a heat source and what it must not heat. -/
def heatApart : Cond := (w "contact" ["none"] ["direct"] |. 8 ≤. "insulationMm") &. 25 ≤. "airGapMm" &. (.q (4/10) ≤. "metalShieldMm" |. (on "reflectiveFoil" &. 8 ≤. "insulationMm"))
def T_1_6_3 : DetailRule := ⟨"T.1.6.3", "between every heat source and every place the driver can touch, seat and floor among them, there is no contact or 8 mm of insulation, an air gap of 25 mm, and a solid metal shield of 0.4 mm, or reflective foil with the insulation",
  some_ "heatPathsToDriver" heatApart, "", false⟩
def T_1_7_3 : DetailRule := ⟨"T.1.7.3", "every floor panel is a solid sheet of a material that bends before it breaks: metal, a fiber laminate or polycarbonate",
  some_ "floorPanels" (w "material" ["steel", "aluminum", "carbonLaminate", "glassLaminate", "aramidLaminate", "polycarbonate"] ["acrylic", "glass", "fabric", "mesh"] &. eq "perforatedAreaMm2" 0), "", false⟩
def T_1_7_4 : DetailRule := ⟨"T.1.7.4", "along the real edges of the floor panels no gap to the next panel is more than 3 mm", some_ "floorPanels" (.f "gapToNextPanelMm" ≤. 3), "", false⟩

def hazards : List String := ["fuelSystem", "engineOil", "coolant", "lithiumBattery"]
def T_1_8_1 : DetailRule := ⟨"T.1.8.1", "a firewall is between every part of the fuel system, engine oil, liquid cooling and lithium batteries and both the driver compartment and the harness",
  .any "hazardSeparation" (among "hazard" ["fuelSystem"] hazards) &. .any "hazardSeparation" (among "hazard" ["engineOil"] hazards) &.
    .all "hazardSeparation" (w "betweenItAndCockpit" ["firewall"] ["seat", "bodywork", "gap"] &. w "betweenItAndHarness" ["firewall"] ["seat", "bodywork", "gap"]), "b: electric cars", false⟩
def T_1_8_2 : DetailRule := ⟨"T.1.8.2", "from every part named in T.1.8.1 (with openings in the panels and the driver's real width counted), the firewall hides the tallest driver up to 100 mm above the bottom of the helmet",
  .any "hazardSeparation" (among "hazard" ["fuelSystem"] hazards) &. .all "hazardSeparation" (.f "tallestDriversHelmetBottomMm" + 100 ≤. "driverHiddenUpToMm" &. eq "openingsInViewMm2" 0), "", false⟩
def panel (c : Cond) : Cond := some_ "firewallPanels" c
def T_1_8_3 : DetailRule := ⟨"T.1.8.3", "every firewall panel is a rigid sheet with no hole, of metal or a material rated UL94-V0 or FAR 25, and has no play in its mounts",
  panel ((w "material" ["steel", "aluminum"] ["laminate", "plastic", "wood", "fabric"] |. w "flameRating" ["UL94V0", "FAR25"] ["none"]) &. w "form" ["rigidSheet"] ["foil", "blanket", "tape", "film"] &. eq "openHolesMm2" 0 &. eq "playInMountsMm" 0), "", false⟩
def T_1_8_4 : DetailRule := ⟨"T.1.8.4", "if there is a lithium battery, the firewall, or its layer towards the battery, is aluminum and not tape, and is grounded with 300 mOhm or less (EV.7.7.2). An empty list means there is no lithium battery",
  .all "lithiumFirewalls" (w "layerTowardsBattery" ["aluminumSheet"] ["aluminumTape", "steel", "laminate"] &. .f "resistanceToGroundMilliohm" ≤. 300), "", false⟩
def joints : List String := ["panelToPanel", "edge", "passThrough", "floorCloseout"]
def T_1_8_6 : DetailRule := ⟨"T.1.8.6", "every joint, edge and pass through of the firewall, and its joint to the floor, is sealed with no gap; panels overlap; no seal carries load; wiring, cables and lines pass through a grommet or a bulkhead fitting; and every seal is rated for the heat and the fluids there",
  some_ "firewallJoints" (w "seal" ["sealant", "gasket", "grommet", "bulkheadFitting"] ["none", "tape"] &. eq "gapMm" 0 &. (among "place" ["panelToPanel"] joints =>. 0 <. "overlapMm") &.
    (among "place" ["passThrough"] joints =>. w "seal" ["grommet", "bulkheadFitting"] ["sealant", "gasket", "none", "tape"]) &. eq "loadCarriedN" 0 &. .f "greatestC" ≤. "sealRatedC" &. on "ratedForFluidsThere"), "", false⟩

/-! ## T.2 -/

def T_2_2_2 : DetailRule := ⟨"T.2.2.2", "every belt has its maker's own label on it, with the specification and the expiry date",
  some_ "belts" (w "label" ["makersOwn"] ["none", "copy"] &. on "labelShowsSpecification" &. on "labelShowsExpiry"), "", false⟩
def T_2_2_6 : DetailRule := ⟨"T.2.2.6", "no piece of harness hardware has a hole, cut, ground face or weld that its maker did not make", some_ "harnessHardware" (eq "changesSinceMaker" 0), "", false⟩
def belts : List String := ["lap", "shoulder", "antiSubmarine"]
def isBelt (b : String) : Cond := among "belt" [b] belts
def T_2_3_2 : DetailRule := ⟨"T.2.3.2", "every Lap Belt has a tilt lock adjuster", .any "belts" (isBelt "lap") &. .all "belts" (isBelt "lap" =>. w "adjuster" ["tiltLock"] ["threeBar", "ratchet", "none"]), "", false⟩
def T_2_3_2s : DetailRule := ⟨"T.2.3.2.should", "every Lap Belt is pulled up to tighten it", .all "belts" (isBelt "lap" =>. w "tightensBy" ["pullingUp"] ["pullingDown"]), "", true⟩
def T_2_4_1 : DetailRule := ⟨"T.2.4.1", "every belt mount, tab and bracket among them, is inside the Primary Structure Envelope, is on the frame or a monocoque insert, and is stronger than the load of its belts",
  some_ "harnessTabs" (eq "outsideEnvelopeMm" 0 &. w "fixedTo" ["frameTube", "monocoqueInsert"] ["seat", "floor", "bodywork", "nonStructuralTube"] &. 15000 * "belts" ≤. "pulloutN"), "", false⟩
def tab (c : Cond) : Cond := some_ "harnessTabs" c
def T_2_4_3 : DetailRule := ⟨"T.2.4.3", "every harness tab, bracket and eye, its weld and the tube it is on among them, holds 15 kN in pullout and in tearout, or 30 kN with two belts; is 1.6 mm thick or more; has no sharp edge that the webbing touches; and its plane is within 5° of the belt's. The rule says the least angle and gives no number",
  tab (((.f "belts" ≤. 1 &. 15000 ≤. "pulloutN" &. 15000 ≤. "tearoutN") |. (30000 ≤. "pulloutN" &. 30000 ≤. "tearoutN")) &. .q (8/5) ≤. "thicknessMm" &. w "webbingTouches" ["nothing", "roundedEdge"] ["sharpEdge", "thread"] &. .f "planeToBeltDeg" ≤. 5), "", false⟩
def heldOn (m : String) : Cond := among "heldBy" [m] ["welds", "bolts"]
def doubleTab : Cond := w "shear" ["double"] ["single"]
def T_2_4_4 : DetailRule := ⟨"T.2.4.4", "every harness bracket is bolted to the chassis by two or more Critical Fasteners of 6 mm or 1/4 inch; or is welded along a base at least as long as the tab or eye is wide, and a single shear tab on both sides of the base",
  tab ((heldOn "bolts" &. 2 ≤. "bolts" &. critical &. 6 ≤. "boltDiameterMm" &. (w "boltStandard" ["SAE"] ["metric", "AN", "MS"] =>. .q (635/100) ≤. "boltDiameterMm")) |.
    (heldOn "welds" &. .f "widthMm" ≤. "baseMm" &. (doubleTab |. 2 ≤. "sidesWelded"))), "", false⟩
def T_2_4_4s : DetailRule := ⟨"T.2.4.4.should", "every harness tab is in double shear, and is welded on both sides", tab (doubleTab &. (heldOn "welds" =>. 2 ≤. "sidesWelded")), "", true⟩
def eye (c : Cond) : Cond := .all "harnessEyebolts" c
def T_2_4_5 : DetailRule := ⟨"T.2.4.5", "every eyebolt or weld eye of the harness is one piece, comes from the harness maker, lets its clip turn freely and touch nothing else, is locked by a positive device or by the belt (T.2.4.6), and goes through a welded insert. An empty list means there is none",
  eye (eq "pieces" 1 &. w "madeBy" ["harnessMaker"] ["other", "team"] &. 0 <. "clipLeastGapMm" &. w "lockedBy" ["safetyWire", "cotterPin", "prevailingTorqueNut", "belt"] ["none", "threadLocker", "lockWasher"] &. w "through" ["weldedInsert"] ["tubeWall", "tab"]), "", false⟩
def T_2_4_5s : DetailRule := ⟨"T.2.4.5.should", "every harness eyebolt has a thread of 7/16 inch (11.11 mm) or more", eye (.q (11111/1000) ≤. "threadDiameterMm"), "", true⟩
def T_2_4_6 : DetailRule := ⟨"T.2.4.6", "every eyebolt locked by its belt has 10 or more threads in the insert, is shimmed so that no gap is left under it, and lines up with the clip with no twist. An empty list means there is no eyebolt",
  eye (w "lockedBy" ["belt"] ["safetyWire", "cotterPin", "prevailingTorqueNut", "none", "threadLocker", "lockWasher"] =>. (10 ≤. "threadsEngaged" &. eq "gapUnderEyeMm" 0 &. eq "twistToClipDeg" 0)), "", false⟩
def straightRun (b : String) : Cond := .any "beltRuns" (isBelt b) &. .all "beltRuns" (isBelt b =>. (eq "offStraightLineMm" 0 &. 0 <. "leastGapOnTheWayMm"))
def T_2_5_2 : DetailRule := ⟨"T.2.5.2", "for every driver each Lap Belt runs in a straight line from its mount to the driver, clear of the seat's holes and everything else on the way", straightRun "lap", "", false⟩
def T_2_5_3 : DetailRule := ⟨"T.2.5.3", "every hole in the seat that a belt goes through has a rolled edge or a grommet. An empty list means no belt goes through the seat",
  .all "seatBeltHoles" (w "edge" ["rolled", "grommet"] ["raw", "tape"]), "", false⟩
def T_2_5_7 : DetailRule := ⟨"T.2.5.7", "both ends of the Lap Belt turn on a shouldered bolt or an eye bolt, with play between the bracket and what holds it", 2 ≤. .count "lapBeltPivots" &. .all "lapBeltPivots" (w "pivot" ["shoulderedBolt", "eyeBolt"] ["plainBolt", "wrapped", "welded"] &. 0 <. "playAtBracketMm"), "", false⟩
def shoulderWays : List String := ["wrappedRoundBar", "boltedThroughWeldedInsert", "boltedToMonocoque", "gussetedTab", "eyeOnBar", "wrappedRoundMonocoqueHardware", "plainTab", "seat"]
def T_2_6_3 : DetailRule := ⟨"T.2.6.3", "each Shoulder Belt is wrapped round the Shoulder Harness Mounting Bar; or bolted through a welded insert; or bolted to a tab behind the bar with two or more gussets (the rule says well gusseted); or clipped to an eye on the bar that is pulled and not bent; or, on a monocoque, held by an attachment or hardware tested to 15 kN",
  2 ≤. .count "shoulderBeltMounts" &. .all "shoulderBeltMounts" (among "method" ["wrappedRoundBar", "boltedThroughWeldedInsert"] shoulderWays |.
    (among "method" ["gussetedTab"] shoulderWays &. 2 ≤. "gussets" &. w "tabSide" ["behindBar"] ["aheadOfBar", "aboveBar"]) |. (among "method" ["eyeOnBar"] shoulderWays &. w "eyeLoad" ["tension"] ["bending"]) |.
    (among "method" ["boltedToMonocoque", "wrappedRoundMonocoqueHardware"] shoulderWays &. 15000 ≤. "testedToN")), "", false⟩
def sub (c : Cond) : Cond := one "antiSubmarineBelts" c
def points (l : List String) : Cond := among "harnessPoints" l ["five", "six", "seven"]
def subPlace (p : String) : Cond := among "mountedAt" [p] ["belowGroin", "nearLapAnchors"]
def T_2_7_1 : DetailRule := ⟨"T.2.7.1", "the Anti-Submarine Belt of a 5 point harness is mounted in line with the driver's Chest to Groin Line, or ahead of it by a side view angle of 20° or less",
  sub (points ["six", "seven"] |. within 0 "aheadOfChestToGroinLineDeg" 20), "", false⟩
def T_2_7_2 : DetailRule := ⟨"T.2.7.2", "the Anti-Submarine Belts of a 6 point harness go straight down from the groin or up to 20° rearward; or are mounted on the Primary Structure within a hand's length (160 mm; the rule says at or near) of the lap belt mounts, pass under the driver and come up round the groin to the buckle",
  sub (points ["five"] |. (subPlace "belowGroin" &. within 0 "rearwardOfVerticalDeg" 20) |. (subPlace "nearLapAnchors" &. .f "toLapAnchorMm" ≤. handLength &. w "route" ["underDriverAndRoundGroin"] ["overThighs", "besideDriver"])), "", false⟩
def T_2_7_2s : DetailRule := ⟨"T.2.7.2.should", "belts that go down from the groin are mounted 80 to 120 mm apart. The rule says approximately 100 mm; 20 mm either way is this check's reading",
  sub (points ["five"] |. subPlace "nearLapAnchors" |. within 80 "mountSpacingMm" 120), "", true⟩
def T_2_7_3 : DetailRule := ⟨"T.2.7.3", "for every driver each Anti-Submarine Belt runs in a straight line from its mount to the release buckle (5 point) or to the driver (6 point), clear of the seat's holes and everything else on the way", straightRun "antiSubmarine", "", false⟩
def T_2_7_4 : DetailRule := ⟨"T.2.7.4", "c: where the belt wraps round a tube, its lowest place is above the lowest part of the frame or floor beside it, so that they meet the ground first. The rest is decided by layout-check and systems-check",
  sub (w "fixing" ["bolt", "eyebolt", "tab", "clip"] ["wrapped"] |. 0 <. "beltAboveFrameBottomMm"), "", false⟩

/-! ### T.2.8 and T.2.9 -/

def rest (c : Cond) : Cond := some_ "headRestraints" c
def T_2_8_1 : DetailRule := ⟨"T.2.8.1", "a Head Restraint is fitted behind the driver's head, and the helmet meets it when the head moves rearward: seen from ahead the two overlap", rest (w "place" ["behindHead"] ["above", "beside"] &. 0 <. "overlapWithHelmetMm2"), "", false⟩
def T_2_8_2 : DetailRule := ⟨"T.2.8.2", "in side view the Head Restraint is within 10° of vertical, the limit that F.5.8.3 sets for the Main Hoop. The rule says near vertical and gives no number", rest (.f "leanDeg" ≤. 10), "", false⟩
def T_2_8_3 : DetailRule := ⟨"T.2.8.3", "no part of the Head Restraint, its mounts among them, is outside the Rollover Protection Envelope, or outside the Head Restraint Protection if there is one", rest (eq "outsideProtectionMm" 0), "", false⟩
def T_2_8_4 : DetailRule := ⟨"T.2.8.4", "nothing but its own mounts is attached to the Head Restraint, and every other item, lines and wires among them, is more than 25 mm from it",
  some_ "nearHeadRestraint" (w "attachedTo" ["elsewhere"] ["headRestraint"] &. 25 <. "gapMm"), "", false⟩
def T_2_8_5 : DetailRule := ⟨"T.2.8.5", "the Head Restraint is fixed to the chassis within a quarter of its height from its top and from its bottom (the rule says near), and everything that holds it, plate, fasteners and welds among them, withstands more than 900 N rearward and 300 N sideways or up and down, wherever it is pushed",
  rest (4 * .f "upperMountFromTopMm" ≤. "heightMm" &. 4 * .f "lowerMountFromBottomMm" ≤. "heightMm" &. 900 <. "leastRearwardStrengthN" &. 300 <. "leastSideOrVerticalStrengthN"), "", false⟩
def T_2_8_6 : DetailRule := ⟨"T.2.8.6", "for the 95th percentile male and every driver of the team (two or more entries), in the driving position, the helmet is 25 mm or less from the Head Restraint and touches it 50 mm or more from every edge",
  2 ≤. .count "helmetFit" &. .any "helmetFit" (w "driver" ["95thMale"] ["team"]) &. .any "helmetFit" (w "driver" ["team"] ["95thMale"]) &. .all "helmetFit" (.f "helmetToRestraintMm" ≤. 25 &. 50 ≤. "contactToEdgeMm"), "", false⟩
def T_2_8_6s : DetailRule := ⟨"T.2.8.6.should", "the Head Restraint moves 100 mm or more fore and aft, or there are two or more of different thickness", rest (100 ≤. "lengthwaysAdjustmentMm" |. 2 ≤. "thicknessesCarried"), "", true⟩
def T_2_8_7 : DetailRule := ⟨"T.2.8.7", "the padding is SFI 45.2, CONFOR CF45 or CF45M, 38 mm thick and 150 mm wide or more; 235 cm² or more with 175 mm of height adjustment, or 280 mm high; under a thin flexible cover with an inspection hole of 18 to 22 mm (the rule says about 20) that is not in the front",
  rest (w "padding" ["SFI45.2", "CONFOR-CF45", "CONFOR-CF45M"] ["SFI45.1", "foamRubber", "none"] &. 38 ≤. "thicknessMm" &. 150 ≤. "widthMm" &. ((23500 ≤. "areaMm2" &. 175 ≤. "heightAdjustmentMm") |. 280 ≤. "heightMm") &.
    w "cover" ["thinFlexible"] ["none", "rigid"] &. within 18 "inspectionHoleMm" 22 &. w "inspectionHoleIn" ["side", "top", "bottom", "rear"] ["front", "none"]), "", false⟩
def T_2_9 : DetailRule := ⟨"T.2.9", "every tube of the hoops, their bracing and the chassis that any driver's helmet can reach, belted in, is covered there by 12 mm or more of padding to SFI 45.1 or FIA 8857-2001",
  some_ "tubesNearHelmet" (0 <. "beyondHelmetsReachMm" |. (12 ≤. "paddingMm" &. w "padding" ["SFI45.1", "FIA8857-2001"] ["pipeFoam", "none"] &. eq "barePartMm" 0)), "", false⟩

/-! ## T.3 -/

def brakes (c : Cond) : Cond := one "brakeSystem" c
def T_3_1_2 : DetailRule := ⟨"T.3.1.2", "one control works the brakes of all four wheels, and with that control each wheel's brake torque is at least what the tire's greatest grip can turn against, from the measured friction and the driver's force",
  brakes (eq "controls" 1) &. eq (.count "wheelBrakes") 4 &. .all "wheelBrakes" (0 <. "gripTorqueNm" &. .f "gripTorqueNm" ≤. "brakeTorqueNm"), "the brake test (IN.14)", false⟩
def T_3_1_3 : DetailRule := ⟨"T.3.1.3", "there are two hydraulic circuits that share no fluid, and after the failure of any one part, line, seal, cylinder, pedal linkage or balance bar, two or more wheels still brake",
  brakes (eq "circuits" 2 &. eq "sharedFluidPassages" 0) &. some_ "brakeFailures" (2 ≤. "wheelsStillBraked"), "", false⟩
def T_3_1_4 : DetailRule := ⟨"T.3.1.4", "each circuit has a reservoir of its own, or both share an OEM style one that keeps a separate reserve for each", brakes (.f "circuits" ≤. "reservoirs" |. w "sharedReservoir" ["OEMDivided"] ["undivided", "none"]), "", false⟩
def T_3_1_6 : DetailRule := ⟨"T.3.1.6", "the pedal works the master cylinders by solid parts, and they work the calipers by fluid, with no electric signal or motor between", brakes (w "pedalToCylinders" ["solidLinkage"] ["electricSignal", "electricMotor"] &. w "cylindersToCalipers" ["fluid"] ["electricSignal", "electricMotor"]), "", false⟩
def pedalPath : List String := ["pedal", "pivot", "balanceBar", "pedalBox", "chassisMounting", "adjuster", "hydraulics"]
def T_3_2_2 : DetailRule := ⟨"T.3.2.2", "the pedal, its pivot, the pedal box, the chassis mounting and the hydraulics, and a balance bar and adjuster if there are any, each withstand 2000 N or more at the pedal",
  (["pedal", "pivot", "pedalBox", "chassisMounting", "hydraulics"].foldr (fun p acc => .any "brakePedalLoadPath" (among "part" [p] pedalPath) &. acc) (.all "brakePedalLoadPath" (2000 ≤. "failsAtPedalForceN"))), "the officials' own push on the pedal", false⟩
def T_3_4_2 : DetailRule := ⟨"T.3.4.2", "c: the Brake Light is 50 mm or less from the vehicle centerline. The rule says approximately and gives no number. The rest is decided by layout-check and systems-check", one "brakeLightVisibility" (.f "offCenterlineMm" ≤. 50), "", false⟩

/-! ## T.5 to T.7 -/

def shields (c : Cond) : Cond := some_ "drivetrainShields" c
def T_5_2_2 : DetailRule := ⟨"T.5.2.2", "the real shield has no hole, covers the whole chain or belt from sprocket to sprocket, starts and ends no higher than the lowest point of the chain wheel, and covers the bottom too if fuel, brake, control, pressurized or electrical parts or lines are below",
  shields (eq "perforatedAreaMm2" 0 &. eq "uncoveredLengthMm" 0 &. .f "startAboveWheelBottomMm" ≤. 0 &. .f "endAboveWheelBottomMm" ≤. 0 &. (eq "partsBelow" 0 |. eq "uncoveredBottomLengthMm" 0)), "", false⟩
def T_5_2_7 : DetailRule := ⟨"T.5.2.7", "d: the chain's shield moves with the sprockets when the chain is adjusted, and stays so close to the chain's centreline under load that it still covers three chain widths about it. a, b and c are decided by layout-check and systems-check",
  shields (w "drive" ["belt"] ["chain"] |. (w "movesWith" ["sprockets"] ["nothing"] &. 3 * .f "chainWidthMm" + 2 * .f "greatestOffsetMm" ≤. "widthMm")), "", false⟩
def T_5_2_10 : DetailRule := ⟨"T.5.2.10", "a guard covers every drivetrain part that spins with the vehicle at rest and the engine running, holds a finger's push of 50 N, and lets nothing 12 mm wide through. The rule gives no force; 50 N is this check's reading",
  some_ "fingerGuards" (eq "uncoveredAreaMm2" 0 &. 50 ≤. "holdsPushOfN" &. .f "largestOpeningMm" <. 12), "", false⟩
def T_5_4_1 : DetailRule := ⟨"T.5.4.1", "every water cooled engine is filled with plain water and nothing added. An empty list means the engine is air cooled", .all "engineCoolants" (w "fluid" ["plainWater"] ["glycolMix", "waterlessCoolant"] &. eq "additivesPercent" 0), "", false⟩
def T_5_5_1 : DetailRule := ⟨"T.5.5.1", "every cooling and lubrication system held the greatest pressure it works at without a leak, and has no open joint", some_ "fluidSystems" (.f "greatestPressureKPa" ≤. "heldWithoutLeakKPa" &. eq "openJoints" 0), "", false⟩
def T_5_6_1 : DetailRule := ⟨"T.5.6.1", "every vent of the powertrain systems ends in a catch can, and no can takes the vents of two systems", some_ "powertrainVents" (w "endsIn" ["catchCan"] ["atmosphere", "drivetrainBay", "anotherTank"] &. eq "systemsOnThatCan" 1), "", false⟩
def T_5_6_2 : DetailRule := ⟨"T.5.6.2", "every catch can, whatever it is made of, keeps its shape to 100 °C or more, is behind the firewall and below the driver's shoulders, and is held by bolts, screws or a metal clamp",
  some_ "catchCans" (100 ≤. "keepsShapeToC" &. 0 ≤. "behindFirewallMm" &. 0 <. "belowShoulderMm" &. w "heldBy" ["bolts", "screws", "metalClamp"] ["tieWraps", "tape", "pressFit"]), "", false⟩
def T_7_2_4 : DetailRule := ⟨"T.7.2.4", "along the top, sides and bottom of every forward facing edge of the bodywork, the nose among them, the radius is 38 mm or more and goes on for 45° or more from straight ahead",
  some_ "forwardEdges" (38 ≤. "leastRadiusMm" &. 45 ≤. "leastArcFromForwardDeg"), "", false⟩
def T_7_4 : DetailRule := ⟨"T.7.4", "V.1.4.1 is met by every drawn part, bodywork among them. V.1.1 is decided by layout-check", groundClear, "", false⟩

/-! ## T.8 and T.9 -/

def T_8_3_1 : DetailRule := ⟨"T.8.3.1", "every positive lock can be seen once fitted, and is of a kind that still holds when the fastener has come loose",
  some_ "positiveLocks" (w "device" ["safetyWire", "cotterPin", "prevailingTorqueNut", "nylonLockNut", "tabWasher"] ["lockWasher", "threadLocker", "nylonPatchBolt", "jamNut", "none"] &. w "hiddenBy" ["nothing", "removableCover"] ["fixedPanel", "fixedPart"]), "", false⟩
def T_8_4 : DetailRule := ⟨"T.8.4", "every adjustable tie rod end has a jam nut. An empty list means there is no adjustable one", .all "adjustableRodEnds" (1 ≤. "jamNuts"), "", false⟩
def battery (c : Cond) : Cond := some_ "batteries" c
def chemistries : List String := ["leadAcid", "lithium", "nickel"]
def T_9_2_1 : DetailRule := ⟨"T.9.2.1", "every Low Voltage battery and onboard supply is bolted or clamped to frame tubes that would carry a suspension load, and is wholly below the Shoulder Belt mounts",
  battery (.f "topMm" <. "shoulderBeltMountMm" &. w "heldBy" ["bolts", "metalClamp"] ["tieWraps", "hookAndLoop", "tape"] &. w "mountedOn" ["structuralTubes"] ["nonStructuralTube", "floorPanel", "bodywork"] &. .f "suspensionLoadN" ≤. "tubesHoldN"), "", false⟩
def T_9_2_3 : DetailRule := ⟨"T.9.2.3", "a boot, cap or cover of insulating material hides the whole hot terminal of every battery", battery (w "hotTerminalUnder" ["rubberBoot", "plasticCover", "insulatedBox"] ["nothing", "metalCover"] &. eq "hotTerminalBareMm2" 0), "", false⟩
def T_9_2_4 : DetailRule := ⟨"T.9.2.4", "every battery is sealed or dry, or out of the driver compartment, or in a nonconductive marine container",
  battery (w "cell" ["sealed", "dry"] ["wet"] |. w "place" ["outsideDriverCompartment"] ["driverCompartment"] |. w "container" ["marineNonconductive"] ["none", "metalBox"]), "", false⟩
def T_9_2_5 : DetailRule := ⟨"T.9.2.5", "every lithium battery is in a rigid casing of metal or a material rated UL94-V0 or FAR 25, or is a commercial one made to replace an OEM battery",
  battery (among "chemistry" ["leadAcid", "nickel"] chemistries |. w "casing" ["metal", "UL94V0", "FAR25"] ["softPack", "plainPlastic"] |. w "builtAs" ["commercialOEMReplacement"] ["teamBuiltPack", "hobbyPack"]), "", false⟩
def T_9_2_6 : DetailRule := ⟨"T.9.2.6", "every battery that is not lead acid is marked with its maker and model, and its datasheet allows the voltage and current the car puts through it",
  battery (among "chemistry" ["leadAcid"] chemistries |. (w "marking" ["makerAndModel"] ["none", "teamLabel"] &. .f "greatestCurrentA" ≤. "datasheetCurrentA" &. .f "greatestVoltageV" ≤. "datasheetVoltageV")), "presenting the battery at Technical Inspection", false⟩
def master (c : Cond) : Cond := one "primaryMasterSwitch" c
def T_9_3_1 : DetailRule := ⟨"T.9.3.1", "b: the Primary Master Switch is within a hand's length (160 mm; the rule gives no number) of the Main Hoop. d: a person beside the car reaches it with nothing in front of it. a and c are decided by layout-check",
  master (.f "toMainHoopMm" ≤. handLength &. eq "thingsInFrontOfIt" 0 &. .f "insideBodySideMm" ≤. 0), "", false⟩
def T_9_3_2 : DetailRule := ⟨"T.9.3.2", "the Primary Master Switch is a rotary mechanical one, bolted to the frame or a panel fixed to it, and stays on for maintenance; its key turns about an axis within 10° of level and of straight across the car (the rule says near; 10° is this check's reading); ON is level and marked, and OFF is marked",
  master (w "type" ["rotaryMechanical"] ["pushButton", "toggle", "electronic"] &. w "boltedTo" ["frame", "fixedPanel"] ["removableBodywork", "wiring"] &. .f "axisFromLevelDeg" ≤. 10 &. .f "axisFromAcrossDeg" ≤. 10 &. eq "onPositionFromLevelDeg" 0 &.
    w "onMark" ["ON", "symbol"] ["none"] &. w "offMark" ["OFF", "symbol"] ["none"]), "f: electric cars", false⟩
def T_9_4_2 : DetailRule := ⟨"T.9.4.2", "the Inertia Switch is a car maker's crash sensor that can be reset, is screwed or bolted to the frame or a stiff bracket on it, and comes off without cutting anything",
  one "inertiaSwitch" (w "sensor" ["automotiveResettable"] ["automotiveSingleUse", "electronicBoard", "none"] &. w "heldBy" ["bolts", "screws"] ["tieWraps", "tape", "adhesive"] &. w "heldTo" ["frame", "stiffBracket"] ["bodywork", "wiring", "rubberMount"] &. w "connection" ["plug", "screwTerminals"] ["soldered", "crimpSplice"]), "", false⟩

def restTechnicalRules : List DetailRule := [T_1_1_1, T_1_1_2, T_1_1_3, T_1_1_4, T_1_2_1, T_1_2_2, T_1_2_3, T_1_3_4, T_1_4_1, T_1_4_2, T_1_5_1, T_1_6_3, T_1_7_3, T_1_7_4, T_1_8_1, T_1_8_2, T_1_8_3, T_1_8_4, T_1_8_6,
  T_2_2_2, T_2_2_6, T_2_3_2, T_2_3_2s, T_2_4_1, T_2_4_3, T_2_4_4, T_2_4_4s, T_2_4_5, T_2_4_5s, T_2_4_6, T_2_5_2, T_2_5_3, T_2_5_7, T_2_6_3, T_2_7_1, T_2_7_2, T_2_7_2s, T_2_7_3, T_2_7_4, T_2_8_1, T_2_8_2, T_2_8_3, T_2_8_4, T_2_8_5,
  T_2_8_6, T_2_8_6s, T_2_8_7, T_2_9, T_3_1_2, T_3_1_3, T_3_1_4, T_3_1_6, T_3_2_2, T_3_4_2, T_5_2_2, T_5_2_7, T_5_2_10, T_5_4_1, T_5_5_1, T_5_6_1, T_5_6_2, T_7_2_4, T_7_4, T_8_3_1, T_8_4, T_9_2_1, T_9_2_3, T_9_2_4, T_9_2_5,
  T_9_2_6, T_9_3_1, T_9_3_2, T_9_4_2]

end Fsae.Detail
