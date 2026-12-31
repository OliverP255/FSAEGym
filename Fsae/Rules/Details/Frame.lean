import Fsae.Rules.Details.Basic

/-! # Tube frame details: F.2, F.3, F.5 and F.6 -/

namespace Fsae.Detail

def F_2_3_2 : DetailRule := ⟨"F.2.3.2",
  "every structure that stands in for a steel tube is compared with the steel tube of the same application, and is at least as strong: bending stiffness, yield and ultimate strength in bending and tension, and energy. An empty equivalency list means nothing stands in for one",
  .all "equivalency" (w "baselineMaterial" ["steel"] ["aluminum", "composite", "titanium"] &. equivalent), "", false⟩
def F_3_4_2 : DetailRule := ⟨"F.3.4.2",
  "the calculations use the rule's steel properties: 200 GPa, 305 and 365 MPa not welded, 180 and 300 MPa welded",
  .all "steelProperties" (eq "youngsModulusMPa" 200000 &. eq "yieldMPa" 305 &. eq "ultimateMPa" 365 &. eq "weldedYieldMPa" 180 &. eq "weldedUltimateMPa" 300), "", false⟩
def F_3_4_3 : DetailRule := ⟨"F.3.4.3",
  "every tube with a welded reinforcement is at least as strong and stiff as the tube before welding; an insert has a thicker wall and a smaller outside than the tube, and is welded at both ends",
  .all "weldedReinforcements" (.f "tubeStrengthN" ≤. "reinforcedStrengthN" &. .f "tubeInertiaMm4" ≤. "reinforcedInertiaMm4" &.
    (w "kind" ["insert"] ["patch", "sleeve", "gusset"] =>. (.f "tubeWallMm" <. "insertWallMm" &. .f "insertOdMm" <. "tubeOdMm" &. 2 ≤. "endsWelded"))), "", false⟩
def F_3_4_4 : DetailRule := ⟨"F.3.4.4", "no structural weld is ground, machined or hammered after welding",
  some_ "structuralWelds" (w "afterWelding" ["asWelded", "cleaned"] ["ground", "machined", "hammered", "filled"]), "", false⟩
def F_3_5_2 : DetailRule := ⟨"F.3.5.2",
  "every aluminum tube is at least equivalent to the steel tube of its application in bending, buckling, tension and energy. An empty list means no aluminum tubing",
  .all "aluminumTubes" equivalent, "a and c: the documents in the SES", false⟩

def F_5_1_2 : DetailRule := ⟨"F.5.1.2",
  "where two kinds of chassis structure meet, the joint is bolted with Critical Fasteners and a removable nut, or bonded with a strength proven for both materials, and carries 30 kN in any direction. An empty list means the chassis is of one kind",
  .all "chassisTypeJoints" (30000 ≤. "strengthAnyDirectionN" &.
    ((w "method" ["bolted"] ["bonded", "clamped", "riveted"] &. critical &. on "removableNut") |.
      (w "method" ["bonded"] ["bolted", "clamped", "riveted"] &. .f "adhesiveStrengthUsedMPa" ≤. "adhesiveStrengthOnFirstMPa" &.
        .f "adhesiveStrengthUsedMPa" ≤. "adhesiveStrengthOnSecondMPa"))), "b: the approval of the SES", false⟩
def F_5_2_2 : DetailRule := ⟨"F.5.2.2", "every tube bend is one smooth curve with no crimp, kink, wrinkle or split. An empty list means no tube is bent",
  .all "tubeBends" (w "surface" ["smooth"] ["crimped", "kinked", "wrinkled", "split"] &. w "shape" ["continuousCurve"] ["segmented", "stepped"]), "", false⟩
def F_5_2_4 : DetailRule := ⟨"F.5.2.4", "where several tubes stand in for a bend, their ends are mitred together, and no tube end in the load path is open. An empty list means there is no such joint",
  .all "segmentedBends" (w "endCut" ["mitred"] ["square", "flattened", "notchedShort"] &. eq "openEnds" 0), "", false⟩
def F_5_5_1 : DetailRule := ⟨"F.5.5.1", "the bond strength used in each calculation is no more than the adhesive's strength on either of the two materials. An empty list means nothing structural is bonded",
  .all "structuralBonds" (.f "adhesiveStrengthUsedMPa" ≤. "adhesiveStrengthOnFirstMPa" &. .f "adhesiveStrengthUsedMPa" ≤. "adhesiveStrengthOnSecondMPa"), "", false⟩
def F_5_6_6 : DetailRule := ⟨"F.5.6.6",
  "the Driver Template is placed with the seat rearmost and the pedals fully forward, the hip circle resting on the seat bottom (100 mm from it) at least 915 mm from the pedals' rear face, the shoulder circle on the seat back (100 mm), and the head circle no more than 25 mm from the head restraint",
  .all "templatePlacement" (eq "seatFromRearmostMm" 0 &. eq "pedalsFromForwardmostMm" 0 &. 915 ≤. "hipCentreToPedalFaceMm" &. eq "hipCentreToSeatBottomMm" 100 &.
    eq "shoulderCentreToSeatBackMm" 100 &. within 0 "headCircleToHeadRestraintMm" 25), "", false⟩

/-- A joint between two pieces of what would be one member. -/
def pieceJoint : Cond := w "attachment" ["welded"] ["bolted", "bonded", "clamped"] &. 1 ≤. "bracingTubes" &. on "bracedOnBothSidesByTriangles"
def F_5_7_2 : DetailRule := ⟨"F.5.7.2", "the Front Hoop is one member of the frame file, or every joint between its pieces is welded and braced by at least one structural tube, with a closed triangle on both sides",
  carCount "Front Hoop members" (fun d => (d.withRole .frontHoop).length) ≤. 1 &. 1 ≤. carCount "Front Hoop members" (fun d => (d.withRole .frontHoop).length) |.
    some_ "frontHoopPieceJoints" pieceJoint, "", false⟩
def F_6_4_2 : DetailRule := ⟨"F.6.4.2", "no side impact member is bent, and every joint between pieces of one member is welded and braced by at least one structural tube, with a closed triangle on both sides. An empty list means every member is one piece",
  .all "sideImpactPieceJoints" (pieceJoint &.
    carCount "bent side impact members" (fun d => ((d.withRoles [.sideImpactUpper, .sideImpactLower, .sideImpactDiagonal]).filter (·.hasArc)).length) ≤. 0), "", false⟩
def F_5_7_7 : DetailRule := ⟨"F.5.7.7", "every Front Hoop member is steel, or a 4 mm inspection hole is drilled where it can be reached",
  (1 ≤. carCount "Front Hoop members" (fun d => (d.withRole .frontHoop).length) &.
    carCount "Front Hoop members that are not steel" (fun d => ((d.withRole .frontHoop).filter (·.material != .steel)).length) ≤. 0) |.
    one "frontHoopInspectionHole" (eq "diameterMm" 4 &. w "place" ["reachable"] ["covered", "insideBodywork"]), "", false⟩
def F_5_9_7 : DetailRule := ⟨"F.5.9.7", "each end of each Main Hoop Brace is welded, or a Double Lug or Sleeved Butt joint, and the brace and its joints carry the greatest load the Main Hoop puts into them",
  some_ "mainHoopBraceEnds" (w "attachment" ["welded", "doubleLug", "sleevedButt"] ["rodEnd", "singleLug", "clamped", "bonded"] &. 0 <. "loadN" &. .f "loadN" ≤. "strengthN"), "", false⟩
def F_5_10_2 : DetailRule := ⟨"F.5.10.2", "no mount of the Head Restraint is on the Head Restraint Protection member",
  some_ "headRestraintMounts" (w "attachedTo" ["mainHoop", "mainHoopBrace", "shoulderHarnessBar", "struts", "firewall", "otherFrameTube"] ["headRestraintProtection"]), "", false⟩
def F_5_11_4 : DetailRule := ⟨"F.5.11.4", "no engine or suspension mount on the Main Hoop or its braces is above the highest other tube node on that member",
  some_ "engineAndSuspensionMounts" (w "member" ["otherFrameTube", "engine"] ["mainHoop", "mainHoopBrace"] |. .f "heightMm" ≤. "highestOtherNodeMm"), "", false⟩
def F_5_11_6 : DetailRule := ⟨"F.5.11.6", "the axis of every External Item passes clear of the driver. An empty list means there is none",
  .all "externalItems" (0 <. "axisClearanceToDriverMm"), "", true⟩

/-! ## F.5.12 mechanically attached bracing -/

def lug : Cond := w "type" ["doubleLug"] ["sleevedButt", "singleLug", "rodEnd", "other"]
def sleeve : Cond := w "type" ["sleevedButt"] ["doubleLug", "singleLug", "rodEnd", "other"]
def closeFit : List String := ["interference", "transition", "close"]
def looseFit : List String := ["medium", "loose", "slotted"]
/-- `boltedBraceJoints`: every joint of roll hoop bracing that is not welded; empty when all are welded. -/
def braces (c : Cond) : Cond := .all "boltedBraceJoints" c
def F_5_12_1 : DetailRule := ⟨"F.5.12.1", "every bolted brace joint uses Critical Fasteners and no rod end, its bolt is a close fit in the holes, and a lug's hole is at least 1.5 hole diameters from the nearest free edge",
  braces (critical &. w "type" ["doubleLug", "sleevedButt"] ["rodEnd"] &. w "holeFit" closeFit looseFit &. (lug =>. .q (3/2) * "holeMm" ≤. "edgeDistanceMm")), "", false⟩
def F_5_12_2 : DetailRule := ⟨"F.5.12.2", "every bolted brace joint is a Double Lug Joint or a Sleeved Butt Joint",
  braces (w "type" ["doubleLug", "sleevedButt"] ["singleLug", "rodEnd", "other"]), "", false⟩
def F_5_12_3 : DetailRule := ⟨"F.5.12.3", "each lug is steel of at least 4.5 mm, measures at least 25 mm across the brace, and is no longer along the brace than the shortest that keeps the hole's edge distance and clears the tube end",
  braces (lug =>. (w "lugMaterial" ["steel"] ["aluminum", "titanium", "composite"] &. .q (9/2) ≤. "lugThicknessMm" &. 25 ≤. "lugWidthMm" &. .f "lugLengthMm" ≤. "shortestLugThatFitsMm")), "", false⟩
def F_5_12_4 : DetailRule := ⟨"F.5.12.4", "every Double Lug Joint has a steel cap of at least 4.5 mm",
  braces (lug =>. (w "capMaterial" ["steel"] ["none", "aluminum", "titanium", "composite"] &. .q (9/2) ≤. "capThicknessMm")), "", false⟩
def F_5_12_5 : DetailRule := ⟨"F.5.12.5", "the bolt of a Double Lug Joint is at least 10 mm class 9.8, or 3/8 inch SAE Grade 8",
  braces (lug =>. boltAtLeast 10 (49/5) (381/40) 8), "", false⟩
def F_5_12_6 : DetailRule := ⟨"F.5.12.6", "the sleeve of a Sleeved Butt Joint is outside the tubes, a close fit, 37.5 mm or more to each side, 75 mm or more in all, with a wall of at least 2.0 mm",
  braces (sleeve =>. (75 ≤. "sleeveLengthMm" &. .q (75/2) ≤. "sleeveShorterSideMm" &. w "sleevePosition" ["outside"] ["inside"] &. w "sleeveFit" closeFit looseFit &. 2 ≤. "sleeveWallMm")), "", false⟩
def F_5_12_7 : DetailRule := ⟨"F.5.12.7", "the bolts of a Sleeved Butt Joint are at least 6 mm class 9.8, or 1/4 inch SAE Grade 8",
  braces (sleeve =>. boltAtLeast 6 (49/5) (127/20) 8), "", false⟩
def F_5_13_1 : DetailRule := ⟨"F.5.13.1", "every bolted brace joint uses Critical Fasteners of at least 8 mm or 5/16 inch",
  braces critical8, "", false⟩
def F_5_13_2 : DetailRule := ⟨"F.5.13.2", "every mounting plate welded to roll hoop bracing is steel of at least 2.0 mm. An empty list means there is none",
  .all "bracingPlates" (w "material" ["steel"] ["aluminum", "titanium", "composite"] &. 2 ≤. "thicknessMm"), "", false⟩

/-! ## F.5.14 to F.5.16 protection -/

def rackTop : Expr := carNum "top of the steering rack box" (fun d => (boxes d .steeringRack).map (·.max.z)) most
def rackBottom : Expr := carNum "bottom of the steering rack box" (fun d => (boxes d .steeringRack).map (·.min.z)) least
def F_5_14 : DetailRule := ⟨"F.5.14",
  "the steering rack box and its mounts lie between the bottom and top of the Primary Structure around them; or a structure of Size C steel tube, or equivalent, reaches past them above and below and spans the chassis, welded on or bolted as F.7.8 (30 kN, two 8 mm Critical Fasteners)",
  one "steeringProtection" ((.f "primaryStructureBottomMm" ≤. rackBottom &. rackTop ≤. "primaryStructureTopMm" &.
      .f "primaryStructureBottomMm" ≤. "rackMountsBottomMm" &. .f "rackMountsTopMm" ≤. "primaryStructureTopMm") |.
    ((w "protector" ["steelTube"] ["none", "equivalent"] &. sizeC |. (w "protector" ["equivalent"] ["none", "steelTube"] &. .q (200000 * 6695) ≤. "bendingStiffnessNmm2" &.
        .q (305 * 91) ≤. "tensionYieldN" &. .q (365 * 91) ≤. "tensionUltimateN")) &.
      rackTop ≤. "protectorTopMm" &. .f "rackMountsTopMm" ≤. "protectorTopMm" &. .f "protectorBottomMm" ≤. rackBottom &. .f "protectorBottomMm" ≤. "rackMountsBottomMm" &.
      .f "chassisWidthThereMm" ≤. "protectorWidthMm" &.
      (w "attachment" ["welded"] ["bolted", "clamped", "bonded"] |. (w "attachment" ["bolted"] ["welded", "clamped", "bonded"] &. 2 ≤. "boltsPerAttachment" &. critical8 &. 30000 ≤. "attachmentStrengthN")))), "", false⟩
def F_5_15 : DetailRule := ⟨"F.5.15", "every frame tube beside the driver at the height of any driver's neck has a metal tube or sheet fixed to the frame that closes the space under it. An empty list means no tube is there",
  .all "tubesBesideNeck" (w "guard" ["metalTube", "sheetMetal"] ["none", "plastic", "composite", "foam"] &. w "guardAttachedTo" ["frame"] ["bodywork", "seat"] &.
    .f "gapUnderTubeMm" ≤. "guardHeightMm"), "", false⟩
def F_5_16 : DetailRule := ⟨"F.5.16", "every component protection structure is fully triangulated Size C steel tube, or has at least the stiffness and strength of one. An empty list means no rule asks for one on this car",
  .all "componentProtection" ((w "method" ["triangulatedTubes"] ["equivalentStructure", "other"] &. on "everyPanelTriangulated" &. sizeC) |.
    (w "method" ["equivalentStructure"] ["triangulatedTubes", "other"] &. equivalent)), "", false⟩

/-! ## F.6 -/

def F_6_2_2 : DetailRule := ⟨"F.6.2.2", "the Front Bulkhead meets the frame at four corners or more, each welded all round or bolted with Critical Fasteners, and each at a tube of the bulkhead support",
  4 ≤. .count "bulkheadCorners" &. .all "bulkheadCorners" (1 ≤. "supportTubes" &.
    (w "attachment" ["weldedAllRound"] ["bolted", "tackWelded", "bonded", "clamped"] |. (w "attachment" ["bolted"] ["weldedAllRound", "tackWelded", "bonded", "clamped"] &. critical))), "", false⟩
def F_6_5_3 : DetailRule := ⟨"F.6.5.3", "nothing is attached to the Shoulder Harness Mounting Bar but the shoulder harness, head restraint, firewall, seat and light bodywork",
  some_ "onShoulderHarnessBar" (w "item" ["shoulderHarness", "headRestraint", "firewall", "seat", "lightBodywork"]
    ["engine", "suspension", "fuelSystem", "exhaust", "electrical", "steering", "brakes", "pushBar", "otherLoad"]), "", false⟩
def F_6_6_3 : DetailRule := ⟨"F.6.6.3", "the lower end of each Main Hoop Brace is mitred to a lower support tube with no gap in the load path",
  2 ≤. .count "mainHoopBraceLowerEnds" &. .all "mainHoopBraceLowerEnds" (w "endCut" ["mitred"] ["square", "flattened", "plate"] &. w "meets" ["lowerSupportTube"] ["upperSupportTube", "bracket", "other"]), "", false⟩

def frameRules : List DetailRule := [F_2_3_2, F_3_4_2, F_3_4_3, F_3_4_4, F_3_5_2, F_5_1_2, F_5_2_2, F_5_2_4, F_5_5_1, F_5_6_6, F_5_7_2, F_5_7_7,
  F_5_9_7, F_5_10_2, F_5_11_4, F_5_11_6, F_5_12_1, F_5_12_2, F_5_12_3, F_5_12_4, F_5_12_5, F_5_12_6, F_5_12_7, F_5_13_1, F_5_13_2, F_5_14,
  F_5_15, F_5_16, F_6_2_2, F_6_4_2, F_6_5_3, F_6_6_3]

end Fsae.Detail
