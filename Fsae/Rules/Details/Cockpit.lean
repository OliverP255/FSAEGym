import Fsae.Rules.Details.Basic

/-! # Driver, cockpit, harness, brakes, drivetrain and bodywork details: V, T.1 to T.3, T.5, T.7 and VE -/

namespace Fsae.Detail

/-! ## V -/

def percentile (p : String) : Cond := w "driver" [p] (["5thFemale", "95thMale"].filter (· != p))
def V_2_1_1 : DetailRule := ⟨"V.2.1.1",
  "for both the 5th percentile female and the 95th percentile male driver: the hip to pedal distance they need is in the range the pedals and seat adjust to, the seat is wide enough, every control is within reach, and the harness adjusts to them. The drivers' sizes come from the team's anthropometric data",
  .any "driverSizes" (percentile "5thFemale") &. .any "driverSizes" (percentile "95thMale") &.
    .all "driverSizes" (within "shortestHipToPedalMm" "neededHipToPedalMm" "longestHipToPedalMm" &. .f "hipWidthMm" ≤. "seatWidthMm" &. .f "farthestControlFromShoulderMm" ≤. "armReachMm" &.
      within "shortestHarnessMm" "neededHarnessMm" "longestHarnessMm"), "", false⟩
def V_2_2 : DetailRule := ⟨"V.2.2",
  "the seated driver sees over everything ahead (eye height above the highest thing in front), and at least 100° to the left and to the right. If that takes mirrors, they are rigidly mounted and locked in place",
  one "visibility" (.f "highestObstructionAheadMm" <. "eyeHeightMm" &. 100 ≤. "fieldOfVisionLeftDeg" &. 100 ≤. "fieldOfVisionRightDeg" &.
    (off "mirrorsNeeded" |. (w "mirrorMount" ["rigid"] ["flexible", "suction", "none"] &. on "mirrorAdjustmentLocks"))), "c: adjusting the mirrors during the events", false⟩
def V_3_2_6 : DetailRule := ⟨"V.3.2.6", "the steering rack is bolted or welded to a frame tube or a bracket welded to the frame",
  one "steeringRackMount" (w "attachment" ["bolted", "welded"] ["bonded", "tie", "hoseClamp", "none"] &. w "attachedTo" ["frameTube", "weldedBracket"] ["bodywork", "floor", "pedalBox", "none"]), "", false⟩

/-! ## T.1 -/

def T_1_3_2 : DetailRule := ⟨"T.1.3.2", "with the feet on the pedals, at every station ahead of the Front Hoop (one at the hoop, the knees, the shins and the feet, four or more) the legs and feet are below the top, above the bottom and inside the sides of the structural tubes there",
  4 ≤. .count "legStations" &. .all "legStations" (.f "legsTopMm" ≤. "tubesTopMm" &. .f "tubesBottomMm" ≤. "legsBottomMm" &. .f "legsHalfWidthMm" ≤. "tubesHalfWidthMm"), "", false⟩
def T_1_3_3 : DetailRule := ⟨"T.1.3.3", "every moving suspension or steering part and sharp edge in the cockpit between the Front Hoop and 100 mm behind the pedals is wholly covered by a shield of solid material. An empty list means there is none there",
  .all "movingPartsInFootwell" (w "shield" ["metalSheet", "compositeSheet", "plasticSheet"] ["none", "mesh", "fabric", "foam"] &. eq "uncoveredAreaMm2" 0), "", false⟩

/-- Greatest |y| of the outside of the upper side impact members. -/
def sideTubeOutside : Expr := carNum "outside of the upper side impact members" (fun d =>
  (d.withRole .sideImpactUpper).flatMap fun m => m.segments.flatMap fun s => [d.pos s.start, d.pos s.stop].map fun p => max p.y (-p.y) + m.profile.od / 2) most
def T_1_4_3 : DetailRule := ⟨"T.1.4.3", "while the driver works each control (steering, gear change and Cockpit Main Switch) through its whole range, no part of the hands, arms or elbows is further out than the upper side impact members, or outside the Side Impact Structure",
  .any "controlUse" (w "control" ["steering"] ["gearChange", "cockpitMainSwitch", "other"]) &. .any "controlUse" (w "control" ["gearChange"] ["steering", "cockpitMainSwitch", "other"]) &.
    .any "controlUse" (w "control" ["cockpitMainSwitch"] ["steering", "gearChange", "other"]) &.
    .all "controlUse" (0 ≤. "armsOutermostMm" &. .f "armsOutermostMm" ≤. sideTubeOutside &. .f "sideImpactBottomMm" ≤. "armsLowestMm"), "", false⟩
def T_1_6_1 : DetailRule := ⟨"T.1.6.1", "every part that can pass 60 °C near the seated driver is out of reach, or insulated so that the side the driver can touch stays at 60 °C or less",
  .all "hotParts" (.f "surfaceC" ≤. 60 |. 0 <. "distanceFromDriversReachMm" |. .f "insulatedSurfaceC" ≤. 60), "", false⟩
def T_1_7_1 : DetailRule := ⟨"T.1.7.1", "a Floor Closeout is drawn that runs from the pedals to the firewall and from side to side, with no opening a stone could pass (3 mm, as T.1.7.4) other than drain holes",
  1 ≤. carCount "Floor Closeout boxes" (fun d => (boxes d .floorCloseout).length) &.
    one "floor" (.f "frontGapToPedalsMm" ≤. 3 &. .f "rearGapToFirewallMm" ≤. 3 &. .f "sideGapMm" ≤. 3 &. .f "largestOpeningMm" ≤. 3), "", false⟩

/-! ## T.2 -/

def T_2_2_5 : DetailRule := ⟨"T.2.2.5", "every piece of harness hardware is the maker's own, threaded in the pattern of the maker's instructions, with at least the free tail and the bolt torque they ask for",
  some_ "harnessHardware" (w "hardware" ["makersOwn"] ["substitute"] &. w "threading" ["makersPattern", "sewnByMaker"] ["singlePass", "reversed", "knotted"] &. .f "makersTailMm" ≤. "tailMm" &. .f "makersTorqueNm" ≤. "torqueNm"), "", false⟩
def T_2_4_2 : DetailRule := ⟨"T.2.4.2", "every guide or support for a belt is steel tube of Size B or better (F.3.2.1.j), or equivalent. An empty list means there is none", .all "beltGuides" sizeB, "", false⟩
def T_2_4_7 : DetailRule := ⟨"T.2.4.7", "a firewall separates every part of the harness from the fuel system, engine oil, liquid cooling and lithium batteries",
  some_ "harnessRuns" (w "separatedFromHazardsBy" ["firewall"] ["none", "seat", "bodywork", "gap"]), "", false⟩
def T_2_5_1 : DetailRule := ⟨"T.2.5.1", "for every driver the top edge of the lap belt crosses below the front hip bones (Anterior Superior Iliac Spines) and above the thighs",
  some_ "lapBeltFit" (.f "beltTopEdgeMm" <. "hipBoneMm" &. .f "thighTopMm" ≤. "beltTopEdgeMm"), "", false⟩

/-! ## T.3 -/

def T_3_1_8 : DetailRule := ⟨"T.3.1.8", "every brake part in the plane of a rotating drivetrain part is behind a scatter shield, and every one that a minor collision could reach is inside the frame or behind a metal shield",
  some_ "brakeParts" ((on "inPlaneOfDrivetrain" =>. w "drivetrainShield" ["scatterShield"] ["none", "bodywork", "plastic"]) &.
    (w "collisionProtection" ["insideFrame", "metalShield", "insideWheel"] ["none", "bodywork"])), "", false⟩
def T_3_2_3 : DetailRule := ⟨"T.3.2.3", "every part of the brake system or pedal box that carries no load is held by a second fastener, or if it broke loose could not reach the pedal, balance bar and pushrods",
  .all "brakeSmallParts" (on "heldByASecondFastener" |. .f "reachIfLooseMm" <. "gapToMovingPartsMm"), "", false⟩
def T_3_3_1 : DetailRule := ⟨"T.3.3.1", "a Brake Over Travel Switch is placed so that the pedal works it beyond its usual travel, and before the pedal stops at its end",
  one "brakeOverTravelSwitch" (0 <. "usualPedalTravelMm" &. .f "usualPedalTravelMm" <. "switchTravelMm" &. .f "switchTravelMm" <. "greatestPedalTravelMm"), "", false⟩
def T_3_4_1 : DetailRule := ⟨"T.3.4.1", "there is a Brake Light, nothing on the car hides any of it from behind, it points rearward, and it is at least as bright as a road car's stop lamp (60 cd, UN Regulation 7), which is made to be seen in sunlight. The rule itself gives no number",
  one "brakeLightVisibility" (eq "hiddenAreaMm2" 0 &. .f "axisFromRearwardDeg" ≤. 10 &. 60 ≤. "luminousIntensityCd"), "", false⟩

/-! ## T.5 -/

def T_5_2_1 : DetailRule := ⟨"T.5.2.1", "every exposed high speed part of the final drive has a scatter shield round the whole of its plane of rotation that faces the driver, bystanders, and fuel, brake and electrical parts, strong enough to hold a part that comes off",
  .all "finalDriveParts" (off "exposed" |. (w "shield" ["steel", "aluminum"] ["none", "plastic", "composite", "mesh"] &. .f "arcNeededDeg" ≤. "arcCoveredDeg" &. .f "fragmentEnergyJ" ≤. "shieldEnergyJ")), "", false⟩
def T_5_2_8 : DetailRule := ⟨"T.5.2.8", "the shield of every non-metallic belt drive is aluminum alloy of at least 3.0 mm, at least 1.7 times as wide as the belt, centred on it, and mounted to the same part as the pulleys or moved with them, so it stays aligned. An empty list means there is no such belt",
  .all "beltDrives" (w "shieldMaterial" ["aluminumAlloy"] ["steel", "plastic", "composite", "none"] &. 3 ≤. "shieldThicknessMm" &. .q (17/10) * "beltWidthMm" ≤. "shieldWidthMm" &. eq "centreOffsetMm" 0 &.
    w "shieldMovesWith" ["pulleys"] ["fixedWhilePulleysAdjust"]), "", false⟩
def T_5_5_2 : DetailRule := ⟨"T.5.5.2", "tilted 45° to either side, every fluid in the car is held by a sealed system or a closed valve, or its surface stays below the opening",
  some_ "fluidOpenings" (w "closure" ["sealed", "checkValve", "sealedCap"] ["open"] |. (.f "fluidAtOpeningTilted45LeftMm" <. 0 &. .f "fluidAtOpeningTilted45RightMm" <. 0)), "", false⟩
def T_5_5_3 : DetailRule := ⟨"T.5.5.3", "under every place that could leak, the liquid runs out of the car through a drain, with no pocket on the way, and a firewall is between it and the driver",
  some_ "leakPaths" (w "drainsTo" ["outside"] ["pan", "cockpit", "engineBay"] &. eq "pocketVolumeMl" 0 &. w "separatedFromDriverBy" ["firewall"] ["none", "gap"]), "", false⟩
def exhaustTop : Expr := carNum "highest point of the exhaust boxes" (fun d => (boxes d .exhaust).map (·.max.z)) most
def T_5_5_5 : DetailRule := ⟨"T.5.5.5", "in the compartments of the engine, drivetrain, exhaust and fuel system, every absorbent material and open collection device is above the highest point of the exhaust. An empty list means there is none",
  .all "absorbentsAndOpenTrays" (w "compartment" ["cockpit", "nose", "outside"] ["engine", "drivetrain", "exhaust", "fuel"] |. exhaustTop ≤. "bottomMm"), "", false⟩

/-! ## T.7 -/

def T_7_1_2 : DetailRule := ⟨"T.7.1.2", "no fan, blower or other powered device moves air from under the car. An empty list means there is none",
  .all "poweredAirDevices" (w "drawsAirFrom" ["radiator", "engineBay", "cockpit", "ambientAboveFloor"] ["underVehicle"] &. w "blowsAirTo" ["rear", "side", "up", "engineBay"] ["underVehicle"]), "", false⟩
def T_7_2_3 : DetailRule := ⟨"T.7.2.3", "ahead of the Main Hoop or firewall, the only openings from the bodywork into the cockpit are the cockpit opening and those round front suspension parts, each no more than 25 mm larger than the part needs over its travel. The rule says minimal; 25 mm is this page's reading",
  some_ "bodyworkOpenings" (w "opening" ["cockpitOpening"] ["frontSuspension", "coolingInlet", "cableHole", "other"] |.
    (w "opening" ["frontSuspension"] ["cockpitOpening", "coolingInlet", "cableHole", "other"] &. .f "gapRoundPartMm" ≤. 25)), "", false⟩

/-! ## VE -/

def VE_1_5_1 : DetailRule := ⟨"VE.1.5.1", "a transponder or RFID tag of the specified type is powered, and mounted as its maker and the Event Website say: height, distance from metal, and orientation",
  some_ "transponder" (on "typeOnEventList" &. (off "needsPower" |. on "wiredToSupply") &. .f "heightMm" ≤. "greatestHeightMm" &. .f "leastGapToMetalMm" ≤. "gapToMetalMm" &. w "orientation" ["asSpecified"] ["rotated", "inverted"]), "", false⟩
def VE_3_3_2 : DetailRule := ⟨"VE.3.3.2", "under the suit the driver has fire retardant long trousers and a long sleeved shirt (a should)",
  one "underwear" (w "material" ["fireRetardant"] ["cotton", "synthetic", "none"] &. w "trousers" ["long"] ["short", "none"] &. w "sleeves" ["long"] ["short", "none"]), "", true⟩

def cockpitRules : List DetailRule := [V_2_1_1, V_2_2, V_3_2_6, T_1_3_2, T_1_3_3, T_1_4_3, T_1_6_1, T_1_7_1, T_2_2_5, T_2_4_2, T_2_4_7, T_2_5_1, T_3_1_8, T_3_2_3, T_3_3_1, T_3_4_1,
  T_5_2_1, T_5_2_8, T_5_5_2, T_5_5_3, T_5_5_5, T_7_1_2, T_7_2_3, VE_1_5_1, VE_3_3_2]

end Fsae.Detail
