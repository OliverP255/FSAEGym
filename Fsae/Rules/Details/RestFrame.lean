import Fsae.Rules.Details.Measures
import Fsae.Rules.Details.Frame
import Fsae.Rules.Details.FrontImpact

/-!
# The parts of V and F that no other check decides

Each rule here is the rest of a rule: another checker decides some of it from the drawing or `systems.json`, or can only pass or only fail
it. The reading says which part this is. With both, every part of the rule about the design is decided.
-/

namespace Fsae.Detail

/-- One of the words `l`, and not the others of `all`. -/
def among (n : String) (l all : List String) : Cond := w n l (all.filter fun x => !l.contains x)
/-- A Size B steel tube, or a structure as stiff and strong as one (F.3.2.1, F.3.4.1). `protector` says which. -/
def sizeBOrEqual : Cond := (w "protector" ["steelTube"] ["equivalent", "none"] &. sizeB) |.
  (w "protector" ["equivalent"] ["steelTube", "none"] &. .q (200000 * 8509) ≤. "bendingStiffnessNmm2" &. .q (305 * 114) ≤. "tensionYieldN" &. .q (365 * 114) ≤. "tensionUltimateN")
/-- The reading of "near", "adjacent" and "in proximity": one hand's length. -/
def handLength : Expr := 160

/-! ## V -/

def groundCases : List String := ["braking", "accelerating", "cornering", "bump"]
def groundClear : Cond := groundCases.foldr (fun c acc => .any "groundCases" (among "case" [c] groundCases) &. acc) (.all "groundCases" (0 <. groundGap))
def V_1_4_1 : DetailRule := ⟨"V.1.4.1", "in the worst braking, acceleration, cornering and bump of the events, every drawn box and frame tube stays above the ground, with the body lower at each axle and over the outer wheels by the amounts given (springs, bars and tyres), and every part lower by the flex given. Lean works out the least height from the drawing. A bend counts as the box round it",
  groundClear, "", false⟩
def V_1_4_2 : DetailRule := ⟨"V.1.4.2", "a: under the lowest point of the Lower Side Impact Structure there is an opening at least as wide as the ride height gauge, with no aerodynamic device to take off first. The heights are decided by fsae-check",
  one "rideHeightAccess" (.f "gaugeWidthMm" ≤. "openingWidthMm" &. w "reachedBy" ["openFloor", "holeInPanel"] ["removingAeroDevice", "noAccess"]), "", false⟩
def V_3_1_1 : DetailRule := ⟨"V.3.1.1", "each of the four wheels has a shock absorber that damps by fluid or gas, and over the travel it needs with a driver seated (50 mm or more at the wheel) neither the spring nor the damper reaches the end of its stroke. The travel itself is decided by layout-check",
  4 ≤. .count "suspensionUnits" &. .all "suspensionUnits" (w "shockAbsorber" ["hydraulic", "gas"] ["none", "friction", "rubberOnly"] &. .f "springStrokeNeededMm" ≤. "springStrokeMm" &. .f "damperStrokeNeededMm" ≤. "damperStrokeMm"), "", false⟩
def V_3_1_3 : DetailRule := ⟨"V.3.1.3", "every suspension mounting point is in plain view, or behind a cover that comes off",
  some_ "suspensionMounts" (w "hiddenBy" ["nothing", "removableCover"] ["fixedPanel", "fixedPart"]), "", false⟩

def doubleShearOrCaptured : Cond := w "mounting" ["doubleShear"] ["singleShear"] |. .f "housingInsideMm" <. "captureOutsideMm"
def jointIn (s : String) : Cond := among "system" [s] ["suspension", "steering"]
def V_3_1_5 : DetailRule := ⟨"V.3.1.5", "every spherical rod end and bearing on the suspension and steering, damper and rocker eyes among them, is in double shear, or held by a bolt head or washer wider than the inside of its housing",
  .any "sphericalJoints" (jointIn "suspension") &. .all "sphericalJoints" doubleShearOrCaptured, "", false⟩
def V_3_2_9 : DetailRule := ⟨"V.3.2.9", "every spherical rod end and bearing of the steering is in double shear, or held by a bolt head or washer wider than the inside of its housing",
  .all "sphericalJoints" (jointIn "steering" =>. doubleShearOrCaptured), "", false⟩

def steeringPart (c : Cond) : Cond := some_ "steeringParts" c
def steeringNames : List String := ["steeringWheel", "quickDisconnect", "column", "universalJoint", "rack", "leftTieRod", "rightTieRod"]
def hasSteering (n : String) : Cond := .any "steeringParts" (among "part" [n] steeringNames)
def mechanicalJoints : List String := ["splined", "bolted", "pinned", "welded", "threaded", "geared", "rodEnd"]
def allJoints : List String := mechanicalJoints ++ ["bonded", "electricSignal", "hydraulicHose", "none"]
def V_3_2_1 : DetailRule := ⟨"V.3.2.1", "the chain from the steering wheel through the column and rack to both tie rods is listed, and each part is joined to the next, and the last to its upright, by a joint that carries force and not by a signal or a hose",
  hasSteering "steeringWheel" &. hasSteering "column" &. hasSteering "rack" &. hasSteering "leftTieRod" &. hasSteering "rightTieRod" &. steeringPart (among "jointToNext" (mechanicalJoints ++ ["bonded"]) allJoints), "", false⟩
def V_3_2_2 : DetailRule := ⟨"V.3.2.2", "nothing that helps to steer the front wheels is driven by electricity. An empty list means the driver's hands alone steer them",
  .all "frontSteeringAssist" (w "drivenBy" ["enginePump", "spring"] ["electricMotor", "electricPump"]), "", false⟩
def V_3_2_3 : DetailRule := ⟨"V.3.2.3", "every part of the steering is a rigid one, and is stronger than its greatest load both pulled and pushed (buckling included)",
  steeringPart (w "form" ["tube", "bar", "gear", "yoke", "casting"] ["cable", "chain", "belt", "flexibleShaft"] &. 0 <. "greatestLoadN" &. .f "greatestLoadN" ≤. "tensionStrengthN" &. .f "greatestLoadN" ≤. "compressionStrengthN"), "", false⟩
def V_3_2_4 : DetailRule := ⟨"V.3.2.4", "to each side a solid stop on the rack or the uprights ends the rack's travel before the place where a linkage locks up, and with the wheels at that stop no tyre touches suspension, bodywork or chassis anywhere in the wheel's travel",
  2 ≤. .count "steeringStops" &. .all "steeringStops" (w "stopOn" ["rack", "upright"] ["none", "tireOnChassis", "jointBinding"] &. .f "rackTravelAtStopMm" <. "rackTravelAtLockUpMm" &. 0 <. "leastTireGapMm"), "", false⟩
def V_3_2_5 : DetailRule := ⟨"V.3.2.5", "the play of every joint between the steering wheel and the front wheels, each given as degrees at the steering wheel, adds up to less than 7°",
  1 ≤. .count "steeringPlay" &. totalOf "steeringPlay" "atSteeringWheelDeg" <. 7, "", false⟩
def V_3_2_7 : DetailRule := ⟨"V.3.2.7", "every joint from the steering wheel to the rack is mechanical, or bonded with a pin, bolt or rivet through it as well, and is in plain view or behind a cover that comes off",
  steeringPart ((among "jointToNext" mechanicalJoints allJoints |. w "backup" ["pin", "bolt", "rivet"] ["none"] &. among "jointToNext" ["bonded"] allJoints) &. w "jointHiddenBy" ["nothing", "removableCover"] ["fixedPanel", "fixedPart"]), "", false⟩
def V_3_2_10 : DetailRule := ⟨"V.3.2.10", "if the rear wheels steer, mechanical stops hold them to 6° from one end to the other, and the angle can be read from outside with a driver in the car. An empty list means they do not steer",
  .all "rearSteering" (w "stop" ["mechanical"] ["electronic", "none"] &. .f "rangeLeftDeg" + .f "rangeRightDeg" ≤. 6 &. w "angleReadFrom" ["scaleOutside", "wheelRim"] ["scaleInCockpit", "nothing"]), "", false⟩
def V_3_3_2 : DetailRule := ⟨"V.3.3.2", "the joint between the Steering Wheel and its column comes apart by a collar, button or lever, with no tool",
  one "quickDisconnect" (w "between" ["wheelAndColumn"] ["partsOfColumn", "none"] &. w "release" ["pullCollar", "pushButton", "lever"] ["bolt", "nut", "clampScrew", "pin"] &. eq "toolsNeeded" 0), "", false⟩
def V_3_3_3 : DetailRule := ⟨"V.3.3.3", "for every driver, belted in and with gloves on, the quick disconnect is within reach, needs no more pull than the driver has, and has room for the gloved fingers it takes",
  some_ "quickDisconnectUse" (.f "fromShoulderMm" ≤. "armReachMm" &. .f "releaseForceN" ≤. "driversPullN" &. .f "glovedFingersWidthMm" ≤. "gripWidthMm"), "", false⟩
def V_3_3_4 : DetailRule := ⟨"V.3.3.4", "the rim is closed, and the points round its outside (eight or more, anticlockwise) have no concave part. Near circular or oval is read as: no more than 5/3 as long one way as the other, and an area of 0.67 to 0.90 of the rectangle round it (an oval has 0.79, a rectangle 1). The rule gives no number",
  one "steeringWheelShape" (eq "openGapMm" 0) &. 8 ≤. .count "steeringWheelRim" &. 0 ≤. rimLeastTurn &. 3 * rimWidth ≤. 5 * rimHeight &. 3 * rimHeight ≤. 5 * rimWidth &.
    .q (67/100) * (rimWidth * rimHeight) ≤. rimArea &. rimArea ≤. .q (90/100) * (rimWidth * rimHeight), "", false⟩
def V_4_2_1 : DetailRule := ⟨"V.4.2.1", "every wheel has two or more nuts, or its single nut and the wheel are kept on by a pin, clip or locking ring if the nut loosens. A second nut is not enough",
  some_ "wheelMounts" (2 ≤. "nuts" |. w "retainer" ["pin", "clip", "lockingRing"] ["none", "jamNut", "threadLocker"]), "", false⟩
def V_4_2_2 : DetailRule := ⟨"V.4.2.2", "each modified or custom wheel fastener is proven by calculation or test to be stronger than its greatest load in cornering, braking and bump. An empty list means all are as their maker made them",
  .all "customWheelFasteners" (0 <. "greatestLoadN" &. .f "greatestLoadN" <. "strengthN" &. w "strengthFrom" ["calculation", "test"] ["estimate", "none"]), "", false⟩
def V_4_2_3 : DetailRule := ⟨"V.4.2.3", "every aluminum wheel nut is hard anodized. An empty list means the nuts are of another metal",
  .all "aluminumWheelNuts" (w "finish" ["hardAnodized"] ["bare", "decorativeAnodized", "painted"]), "pristine condition at the event", false⟩
def V_4_3_2 : DetailRule := ⟨"V.4.3.2", "the grooves of every wet tire were molded in by its maker, or cut by the maker or its appointed agent with a document to show it, and are 2.4 mm deep or more. An empty list means no wet tires",
  .all "wetTires" ((w "groovesMadeBy" ["makersMold"] ["maker", "makersAgent", "team"] |. (w "groovesMadeBy" ["maker", "makersAgent"] ["makersMold", "team"] &. w "proof" ["makersDocument"] ["none"])) &.
    .q (12/5) ≤. "treadDepthMm"), "", false⟩
def V_4_3_5 : DetailRule := ⟨"V.4.3.5", "a: the tread of every tire is as its maker or the maker's agent left it", some_ "tires" (w "lastWorkedBy" ["maker", "makersAgent"] ["team", "shop"]), "b and c: tire warmers and traction enhancers at the event", false⟩

/-! ## F.3 and F.5 -/

def unwelded6061 : Cond := eq "yieldUsedMPa" 240 &. eq "ultimateUsedMPa" 290
def treated : Cond := w "treatmentAfterWelding" ["solutionAndAged"] ["none", "agedOnly"] &. off "heatedByTeamAfterwards" &. w "treatmentRecord" ["facilityProcessAndFixturing"] ["none", "partial"]
def F_3_5_3 : DetailRule := ⟨"F.3.5.3", "every aluminum tube has a wall of 2.0 mm, or 3.0 mm if welded. The calculations use the rule's values for 6061-T6, welded or not; any other welded alloy counts as welded. Only a tube that was solution heat treated and aged after welding, with a record of where, how and in what fixture, and not heated again, counts as not welded. An empty list means no aluminum tubing",
  .all "aluminumTubes" (((off "welded" &. 2 ≤. "wallMm") |. (on "welded" &. 3 ≤. "wallMm")) &.
    (among "alloy" ["6061-T6"] ["6061-T6", "6063-T6", "7005-T6", "7075-T6"] =>. (eq "modulusUsedMPa" 69000 &. ((off "welded" |. treated) =>. unwelded6061) &. (on "welded" =>. ((eq "yieldUsedMPa" 115 &. eq "ultimateUsedMPa" 175) |. treated)))) &.
    (on "welded" =>. (.f "yieldUsedMPa" ≤. "asWeldedYieldMPa" |. treated))), "", false⟩
def F_5_1_1 : DetailRule := ⟨"F.5.1.1", "every part of the Primary Structure is steel tube, alternative tube or a composite. What each must then meet is decided under F.3 and F.4",
  some_ "primaryStructureParts" (w "construction" ["steelTube", "alternativeTube", "composite"] ["sheetMetal", "casting", "solidBar", "plastic", "wood"]), "", false⟩
def bentTubeUses : List String := ["upperSideImpact", "shoulderHarnessBar", "frontBulkhead", "bulkheadSupport", "bracing", "lowerSideImpact"]
def F_5_2_3 : DetailRule := ⟨"F.5.2.3", "every bent tube of the frame that is not a Roll Hoop, and every member of several tubes that are not in line, is listed with its support tube, which meets it where it is farthest from the line between its ends (within half the support's own diameter) and ends at a node of the chassis. But for the Upper Side Impact Member and Shoulder Harness Mounting Bar, the support has the same diameter and wall as the bent tube and is at most 30° from its plane",
  carCount "bent frame members that are not hoops" (fun d => (d.members.filter fun m => m.isStructural && m.hasArc && m.role != .mainHoop && m.role != .frontHoop).length) ≤. .count "bentTubes" &.
    .all "bentTubes" (2 * .f "supportFromFarthestPointMm" ≤. "supportOdMm" &. w "supportEndsAt" ["chassisNode"] ["middleOfTube", "bracket", "none"] &.
      (among "use" ["upperSideImpact", "shoulderHarnessBar"] bentTubeUses |. (eq "supportOdMm" "odMm" &. eq "supportWallMm" "wallMm" &. .f "supportFromPlaneDeg" ≤. 30))), "", false⟩
def F_5_3_1 : DetailRule := ⟨"F.5.3.1", "every hole of 4 mm or more in regulated tubing is in the SES at its true size (0 if it is not there). An empty list means there is none",
  .all "holesInTubing" (.f "diameterMm" <. 4 |. eq "diameterInSESMm" "diameterMm"), "", false⟩
def F_5_3_3 : DetailRule := ⟨"F.5.3.3", "every end of a regulated tube that meets no other tube is the lower end of a Roll Hoop, or is closed by a welded cap or a metal plug. An empty list means there is no such end",
  .all "openTubeEnds" (w "at" ["rollHoopLowerEnd"] ["elsewhere"] |. w "closedBy" ["weldedCap", "metalPlug"] ["nothing", "plasticPlug", "tape"]), "", false⟩
def F_5_4_1 : DetailRule := ⟨"F.5.4.1", "every bolted joint of the Primary Structure is a bolt and nut that both come off. An empty list means it has no bolted joint",
  .all "primaryStructureBolts" (w "fastener" ["removableBoltAndNut"] ["blindNut", "blindBolt", "bondedFastener", "weldedNut", "rivet"]), "", false⟩
def hoopBraces : List String := ["rearward", "forward"]
def F_5_6_4 : DetailRule := ⟨"F.5.6.4", "for the 95th percentile male and every driver of the team (two or more entries), belted in, the helmet is 50 mm or more inside the line over the two hoops; with rearward Main Hoop braces 50 mm or more inside the line from the hoop's top to the braces' lower ends, and with forward ones not behind the hoop's rear surface. The gaps are measured in the drawing, whatever the hoops' shape; layout-check works them out again for the template",
  2 ≤. .count "helmetPositions" &. .any "helmetPositions" (w "driver" ["95thMale"] ["team"]) &. .any "helmetPositions" (w "driver" ["team"] ["95thMale"]) &.
    .all "helmetPositions" (50 ≤. "gapToHoopLineMm" &. ((among "mainHoopBraces" ["rearward"] hoopBraces &. 50 ≤. "gapToBraceLineMm") |. (among "mainHoopBraces" ["forward"] hoopBraces &. .f "behindMainHoopMm" ≤. 0))), "", false⟩
def F_5_9_4 : DetailRule := ⟨"F.5.9.4.should", "every Main Hoop Brace meets the hoop no lower than one brace diameter below the lower end of the hoop's topmost bend, worked out from the frame. That is as near as a tube at the least angle of 30° (F.5.9.5) can come and still meet the straight part: its joint is two diameters long. The rule gives no number",
  braceBelowBend .mainHoop .mainHoopBrace "depth of the lowest Main Hoop Brace below the hoop's top bend, less one brace diameter" ≤. 0, "", true⟩
def F_6_3_4 : DetailRule := ⟨"F.6.3.4", "every Front Hoop Brace meets the hoop no lower than one brace diameter below the lower end of the hoop's topmost bend, worked out from the frame, as F.5.9.4. The rule says as near as possible and gives no number. The 50 mm are decided by fsae-check",
  braceBelowBend .frontHoop .frontHoopBrace "depth of the lowest Front Hoop Brace below the hoop's top bend, less one brace diameter" ≤. 0, "", false⟩
def F_5_9_5 : DetailRule := ⟨"F.5.9.5", "the angle between each Main Hoop Brace and the hoop where they meet, on a bend along the bend's tangent, is 30° or more",
  1 ≤. .count "hoopBraceAngles" &. carCount "Main Hoop Braces" (fun d => (d.withRole .mainHoopBrace).length) ≤. .count "hoopBraceAngles" &. .all "hoopBraceAngles" (30 ≤. "includedAngleDeg"), "", false⟩
def F_5_10_1 : DetailRule := ⟨"F.5.10.1", "c: every tube bend, those of the Head Restraint Protection among them, meets F.5.2.2. The rest is decided by fsae-check", F_5_2_2.cond, "", false⟩
def externalMounts : List String := ["tabsAtBraceNode", "aboveExtraBracing", "elsewhere"]
def F_5_11_2 : DetailRule := ⟨"F.5.11.2", "every External Item is on tabs at the node of Main Hoop and brace and turns freely about an axis, or is mounted above an extra brace of Size C steel tube by a mount that fails below the load the SES permits. An empty list means there is none",
  .all "externalItems" ((among "mount" ["tabsAtBraceNode"] externalMounts &. w "pivot" ["free"] ["fixed"]) |. (among "mount" ["aboveExtraBracing"] externalMounts &. sizeC &. .f "mountFailsAtN" <. "permittedLoadN")), "", false⟩
def F_5_11_5 : DetailRule := ⟨"F.5.11.5", "seen from the side, every External Item lies clear ahead of or behind the hoop or brace tube it is on, so that it is not between the tube and the ground in a rollover. An empty list means there is none",
  .all "externalItems" (0 <. "lengthwaysGapToTubeMm"), "", false⟩

/-! ## F.6 -/

def F_6_2_3 : DetailRule := ⟨"F.6.2.3", "b: on each side the upper Front Bulkhead Support member meets the Front Hoop no more than 100 mm above the Upper Side Impact member, or triangulated bracing takes its load to the Main Hoop, by that member or an added one. The rest is decided by fsae-check",
  2 ≤. .count "upperBulkheadSupports" &. .all "upperBulkheadSupports" (.f "aboveSideImpactMm" ≤. 100 |. (w "loadPathToMainHoop" ["upperSideImpact", "addedMember"] ["none"] &. eq "openPanelsInPath" 0)), "", false⟩
def F_6_3_5 : DetailRule := ⟨"F.6.3.5", "above the Upper Side Impact Structure the Front Hoop leans rearward by 10° or less, or has two more braces to the rear, each to a triangulated node",
  one "frontHoopLean" (.f "leanRearwardDeg" ≤. 10 |. (2 ≤. "rearwardBraces" &. w "bracesEndAt" ["triangulatedNode"] ["openNode", "middleOfTube"])), "", false⟩
def F_6_3_6 : DetailRule := ⟨"F.6.3.6.should", "the line of every Front Hoop Brace, carried on to the rear, passes clear of the driver. That the braces are straight is decided by fsae-check",
  some_ "frontHoopBraces" (0 <. "axisClearanceToDriverMm"), "", true⟩
def F_6_5_2 : DetailRule := ⟨"F.6.5.2", "a bent Shoulder Harness Mounting Bar has smooth bends of three times its diameter or more, and at each bend a brace of Size C tube to the Main Hoop, at 30° or more to the bar in side view. An empty list means the bar is straight",
  carCount "bent Shoulder Harness Mounting Bars" (fun d => ((d.withRole .shoulderHarnessBar).filter (·.hasArc)).length) ≤. .count "bentShoulderBars" &.
    .all "bentShoulderBars" (3 * .f "barOdMm" ≤. "leastBendRadiusMm" &. w "surface" ["smooth"] ["crimped", "kinked", "wrinkled", "split"] &. .f "bends" ≤. "braces" &. w "bracesRunTo" ["mainHoop"] ["frontHoop", "floor", "other"] &.
      sizeC &. 30 ≤. "braceAngleDeg"), "", false⟩

/-! ## F.8 -/

def plateIs (m : String) : Cond := among "material" [m] ["steel", "aluminum", "composite"]
def F_8_2_1 : DetailRule := ⟨"F.8.2.1", "the plate is solid steel of 1.5 mm or more, solid aluminum of 4.0 mm or more, or a composite that meets F.8.3",
  (one "antiIntrusionPlate" ((plateIs "steel" &. .q (3/2) ≤. "thicknessMm" |. plateIs "aluminum" &. 4 ≤. "thicknessMm") &. w "section" ["solid"] ["perforated", "cored"])) |.
    (one "antiIntrusionPlate" (plateIs "composite") &. F_8_3_1.cond &. F_8_3_2.cond), "", false⟩
def plateMethods : List String := ["welded", "bolted", "bonded", "laminated"]
def plateBy (m : String) : Cond := among "method" [m] plateMethods
def F_8_2_2 : DetailRule := ⟨"F.8.2.2", "on all four sides the plate reaches the centreline of the Front Bulkhead tubes if it is welded, and their outside if it is bolted, bonded or laminated",
  one "plateAttachment" ((plateBy "welded" &. .all "plateSides" (0 ≤. "beyondTubeCentrelineMm")) |. (among "method" ["bolted", "bonded", "laminated"] plateMethods &. .all "plateSides" (0 ≤. "beyondTubeOutsideMm"))) &. 4 ≤. .count "plateSides", "", false⟩
def F_8_2_3 : DetailRule := ⟨"F.8.2.3", "the plate is welded in lengths of 25 mm or more with no gap longer than the welds; or bolted by eight or more 8 mm Critical Fasteners, 50 mm or more apart, each good for 15 kN in pullout, bending and tearout (or all together for more tearout than the attenuator's attachment holds); or bonded over its whole face to a bulkhead with no opening, with more than 120 kN in shear and peel; or laminated in front of the outer skin, wholly covered, with more than 120 kN in shear",
  one "plateAttachment" ((plateBy "welded" &. 25 ≤. "shortestWeldMm" &. .f "longestWeldGapMm" ≤. "shortestWeldMm") |.
    (plateBy "bolted" &. 8 ≤. "bolts" &. critical8 &. 50 ≤. "leastBoltSpacingMm" &. 15000 ≤. "pulloutN" &. 15000 ≤. "boltBendingN" &. (15000 ≤. "tearoutN" |. .f "attenuatorAttachmentN" <. "totalTearoutN")) |.
    (plateBy "bonded" &. eq "bulkheadOpenings" 0 &. eq "unbondedAreaMm2" 0 &. 120000 <. "shearStrengthN" &. 120000 <. "peelStrengthN") |.
    (plateBy "laminated" &. w "platePosition" ["aheadOfOuterSkin"] ["behindOuterSkin"] &. eq "uncoveredAreaMm2" 0 &. 120000 <. "shearStrengthN")), "the documents in the SES", false⟩
def iaIs (l : List String) : Cond := among "type" l ["custom", "standardFoam", "standardHoneycomb"]
def F_8_4_3 : DetailRule := ⟨"F.8.4.3", "the Front Bulkhead is at most 400 x 350 mm outside and the attenuator is not the honeycomb one; or a diagonal or X of Size B steel tube, or as strong, crosses the whole opening with ends good for 30 kN in any direction; or the F.8.8.6 test left the plate bent by 25 mm or less",
  (one "bulkheadOutline" (.f "widthMm" ≤. 400 &. .f "heightMm" ≤. 350) &. ia (iaIs ["custom", "standardFoam"])) |.
    one "bulkheadOutline" (w "diagonal" ["cornerToCorner", "xBrace"] ["none", "partWay"] &. sizeBOrEqual &. 30000 ≤. "diagonalEndsN") |. ia (.f "platePermanentDeflectionMm" ≤. 25), "", false⟩
def iaCore (l : List String) : Cond := among "core" l ["foam", "honeycomb", "composite", "other"]
def F_8_5_2 : DetailRule := ⟨"F.8.5.2", "a standard attenuator, and a custom one of foam or honeycomb, is bonded; a custom one of anything else is bonded, welded or bolted",
  ia (attached "bonded" |. (iaIs ["custom"] &. iaCore ["composite", "other"] &. among "attachment" ["welded", "bolted"] ["bonded", "welded", "bolted"])), "", false⟩
/-- A foam or honeycomb attenuator, standard or custom. -/
def coreIs (c standard : String) : Cond := iaIs [standard] |. (iaIs ["custom"] &. iaCore [c])
def F_8_5_3 : DetailRule := ⟨"F.8.5.3", "a bonded attenuator meets F.5.5; its bond holds in shear more than 95 kN if it is of foam, 38.5 kN if of honeycomb, and a custom one's peak force too; the whole face of a foam one is bonded; and no more of a honeycomb one is counted than its pre-crushed area",
  ia (among "attachment" ["welded", "bolted"] ["bonded", "welded", "bolted"] |. ((coreIs "foam" "standardFoam" =>. (95000 <. "bondShearN" &. eq "unbondedFaceMm2" 0)) &.
      (coreIs "honeycomb" "standardHoneycomb" =>. (38500 <. "bondShearN" &. .f "bondAreaCountedMm2" ≤. "preCrushedAreaMm2")) &. (iaIs ["custom"] =>. .f "peakForceN" <. "bondShearN"))) &. F_5_5_1.cond, "", false⟩
def F_8_5_6 : DetailRule := ⟨"F.8.5.6", "b: a custom attenuator is 200 mm or more long and wide where it meets a level plane that is 175 mm or less above the lowest point of the Lower Side Impact Structure. a is decided by layout-check",
  ifCustom (.f "lowPlaneAboveSideImpactMm" ≤. 175 &. 200 ≤. "lengthInLowPlaneMm" &. 200 ≤. "widthInLowPlaneMm"), "", false⟩
def F_8_6_1 : DetailRule := ⟨"F.8.6.1", "everything ahead of the front of the Anti Intrusion Plate is the attenuator, a fastener head or light bodywork",
  some_ "aheadOfPlate" (w "item" ["impactAttenuator", "fastenerHead", "lightBodywork"] ["frameTube", "bracket", "towEye", "sensor", "battery", "nut"]), "", false⟩
def F_8_6_1s : DetailRule := ⟨"F.8.6.1.should", "the nuts of every bolt through the Anti Intrusion Plate are on its rear side. An empty list means no bolt goes through it", .all "boltsThroughPlate" (w "nutOn" ["rear"] ["front"]), "", true⟩
def clearOf : List String := ["antiIntrusionPlate", "bulkheadStructure", "nonCrushableItems"]
def F_8_6_3 : DetailRule := ⟨"F.8.6.3", "the pedals, at full travel and in every adjustment, are 25 mm or more from the plate's rear face, from every tube and brace of the Front Bulkhead whatever its shape, and from everything that does not crush",
  clearOf.foldr (fun c acc => .any "pedalClearances" (among "to" [c] clearOf) &. acc) (.all "pedalClearances" (25 ≤. "leastGapMm")), "", false⟩
def F_8_7_1 : DetailRule := ⟨"F.8.7.1", "the attenuator's peak force and the forces to crush or detach everything else ahead of the plate add up to no more than 40 g on 300 kg (117.72 kN)",
  .at_ "impactAttenuator" "peakForceN" + totalOf "objectsAheadOfPlate" "forceN" ≤. .q 117720, "", false⟩

/-! ## F.9 -/

def fuelParts : List String := ["tank", "fillerNeck", "sightTube", "line", "pump"]
def F_9_1_1 : DetailRule := ⟨"F.9.1.1", "no part of the Fuel System reaches outside the Primary Structure, but for a filler neck, sight tube, line or pump that is wholly above the Upper Side Impact Structure",
  .any "fuelSystemParts" (among "part" ["tank"] fuelParts) &. .all "fuelSystemParts" (eq "outsidePrimaryStructureMm" 0 |. (among "part" ["fillerNeck", "sightTube", "line", "pump"] fuelParts &. 0 ≤. "aboveSideImpactMm")), "", false⟩
def F_9_2 : DetailRule := ⟨"F.9.2", "from each side and from the rear, all of the Fuel Tank is behind structure of Size B steel tube (the size of the Side Impact Structure), or as stiff and strong",
  (["left", "right", "rear"].foldr (fun s acc => .any "tankShields" (among "against" [s] ["left", "right", "rear"]) &. acc) (.all "tankShields" (eq "tankUncoveredMm" 0 &. sizeBOrEqual))), "", false⟩

def restFrameRules : List DetailRule := [V_1_4_1, V_1_4_2, V_3_1_1, V_3_1_3, V_3_1_5, V_3_2_1, V_3_2_2, V_3_2_3, V_3_2_4, V_3_2_5, V_3_2_7, V_3_2_9, V_3_2_10, V_3_3_2, V_3_3_3, V_3_3_4,
  V_4_2_1, V_4_2_2, V_4_2_3, V_4_3_2, V_4_3_5, F_3_5_3, F_5_1_1, F_5_2_3, F_5_3_1, F_5_3_3, F_5_4_1, F_5_6_4, F_5_9_4, F_5_9_5, F_5_10_1, F_5_11_2, F_5_11_5, F_6_2_3, F_6_3_4, F_6_3_5, F_6_3_6, F_6_5_2,
  F_8_2_1, F_8_2_2, F_8_2_3, F_8_4_3, F_8_5_2, F_8_5_3, F_8_5_6, F_8_6_1, F_8_6_1s, F_8_6_3, F_8_7_1, F_9_1_1, F_9_2]

end Fsae.Detail
