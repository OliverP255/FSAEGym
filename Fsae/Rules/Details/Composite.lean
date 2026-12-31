import Fsae.Rules.Details.Basic

/-!
# Composite materials and monocoques: F.4 and F.7

Every rule here is met by a car that declares it has no such structure: `chassis.type` tubeFrame for F.7, and an empty
`compositeStructures` list for F.4.
-/

namespace Fsae.Detail

/-! ## F.4 -/

def noComposite : Cond := none_ "compositeStructures"
def comp (c : Cond) : Cond := noComposite |. c

def F_4_1_3 : DetailRule := ⟨"F.4.1.3",
  "every composite structure is at least equivalent to the steel tubes it replaces in bending, buckling, tension and energy. An empty list means no composite or other material is used in the structure",
  .all "compositeStructures" equivalent, "", false⟩
def F_4_2_1 : DetailRule := ⟨"F.4.2.1",
  "every test sample is engraved with its full date and name, the results are used only for the monocoque of the same year, and the comparison test was made before the laminate tests",
  comp (some_ "laminateTests" (on "engravedDateAndName" &. eq "resultsYear" "monocoqueYear" &. .f "comparisonTestDay" ≤. "testDay")), "", false⟩
def F_4_2_2 : DetailRule := ⟨"F.4.2.2",
  "every ply schedule in a regulated region has a flat test panel of 138 x 500 or 275 x 500 mm with equal skins, bare edges and the thickest core used; the car's core is 50 to 100% of it; properties come from deflections of 50 mm or less, and energy from the integral of force over displacement",
  comp (some_ "laminateTests" ((eq "panelWidthMm" 138 |. eq "panelWidthMm" 275) &. eq "panelLengthMm" 500 &. eq "topSkinAreaMm2" "bottomSkinAreaMm2" &.
    w "edges" ["bare"] ["skinned", "filled"] &. w "shape" ["flat"] ["curved"] &. .q (1/2) * "panelCoreMm" ≤. "thinnestCoreUsedMm" &. .f "thickestCoreUsedMm" ≤. "panelCoreMm" &.
    .f "deflectionUsedMm" ≤. 50 &. w "energyFrom" ["integral"] ["triangle", "peakTimesTravel"]) &.
    .at_ "compositeSummary" "plySchedulesInRegulatedRegions" ≤. .count "laminateTests"), "b: the data and pictures in the SES", false⟩
def F_4_2_3 : DetailRule := ⟨"F.4.2.3",
  "the comparison test bends two Size B steel tubes to at least 19 mm, takes the absorbed energy from the integral up to 19 mm, and gives at least 85% of the bending modulus of steel",
  comp (one "comparisonTest" (eq "tubes" 2 &. sizeB &. 19 ≤. "displacementMm" &. eq "energyUpToMm" 19 &. w "energyFrom" ["integral"] ["triangle", "peakTimesTravel"] &.
    .q (85/100 * 200000) ≤. "derivedModulusMPa")), "", false⟩
def F_4_2_4 : DetailRule := ⟨"F.4.2.4",
  "the laminate and comparison tests share one fixture: a metal applicator of 50 mm radius that overhangs the sample, round supports 400 mm apart, and nothing between applicator and sample",
  comp (one "bendingFixture" (on "sameForBothTests" &. w "applicatorMaterial" ["metal"] ["wood", "plastic", "rubber"] &. eq "applicatorRadiusMm" 50 &. eq "supportSpanMm" 400 &.
    w "supportShape" ["round"] ["flat", "edge"] &. .f "sampleWidthMm" <. "applicatorWidthMm" &. w "betweenApplicatorAndSample" ["nothing"] ["rubber", "tape", "plate", "other"])), "", false⟩
def F_4_2_5 : DetailRule := ⟨"F.4.2.5",
  "every perimeter shear test pushes a flat 25 mm punch through a sample of 100 x 100 mm or more with the car's core, skins and process, over a coaxial 32 mm hole, not clamped, with edge fillets of 1 mm or less; the skin strength is read at the first peak and the greatest force meets F.7.3.3 or F.7.5.5",
  comp (some_ "perimeterShearTests" (eq "punchMm" 25 &. w "punchShape" ["flat"] ["domed", "pointed"] &. 100 ≤. "sampleWidthMm" &. 100 ≤. "sampleLengthMm" &.
    eq "sampleCoreMm" "usedCoreMm" &. eq "sampleSkinMm" "usedSkinMm" &. on "sameMaterialsAndProcess" &. eq "fixtureHoleMm" 32 &. eq "holeOffsetMm" 0 &. off "clamped" &. .f "filletMm" ≤. 1 &.
    w "skinStrengthReadAt" ["firstPeak"] ["greatestForce"] &.
    ((w "region" ["frontBulkheadSupport"] ["sideImpact", "other"] &. 4000 ≤. "greatestForceN") |. (w "region" ["sideImpact"] ["frontBulkheadSupport", "other"] &. 7500 ≤. "greatestForceN") |.
      w "region" ["other"] ["frontBulkheadSupport", "sideImpact"]))), "f: the data and photos in the SES", false⟩
def F_4_2_6 : DetailRule := ⟨"F.4.2.6",
  "every bonded lap joint of laminates is stronger in shear than its skin in tension. A joint with one bond area is pulled both in pure shear and in peel; one with two perpendicular areas uses the smaller. Samples have the car's skins and process. An empty list means there is no such joint",
  comp (.all "lapJoints" (.f "skinUltimateMPa" * "skinSectionMm2" <. .f "bondShearMPa" * "smallestBondAreaMm2" &. eq "sampleSkinMm" "usedSkinMm" &. on "sameMaterialsAndProcess" &.
    ((eq "bondAreas" 1 &. on "pulledInShear" &. on "pulledInPeel") |. (eq "bondAreas" 2 &. on "areasPerpendicular" &. on "pulledInShear")))), "d: the data and photos in the SES", false⟩
def F_4_3_1 : DetailRule := ⟨"F.4.3.1", "no unidirectional ply is an outer ply or next to the core: balanced plies enclose it",
  comp (some_ "plySchedules" (eq "unidirectionalPlies" 0 |. (eq "unidirectionalPliesOutermost" 0 &. eq "unidirectionalPliesNextToCore" 0))), "", false⟩
def F_4_3_2 : DetailRule := ⟨"F.4.3.2", "in every regulated section the tested layup direction is normal to the cross section used for equivalence, within the monocoque's own taper there",
  comp (some_ "plySchedules" (0 ≤. "testedDirectionOffNormalDeg" &. .f "testedDirectionOffNormalDeg" ≤. "monocoqueTaperDeg")), "", false⟩
def F_4_3_3 : DetailRule := ⟨"F.4.3.3", "the 3 point bending results are assigned to the 0 direction of the layup", comp (some_ "plySchedules" (eq "bendingTestDirectionDeg" 0)), "", false⟩
def F_4_3_4 : DetailRule := ⟨"F.4.3.4", "in each direction the SES names, the weakest property is at least 50% of the one in the tested 0 direction",
  comp (some_ "plySchedules" (.q (1/2) ≤. "weakestDirectionRatio")), "", false⟩
def F_4_4_1 : DetailRule := ⟨"F.4.4.1", "each calculation that must be made as a flat panel uses the chassis's own laminate, about the laminate's neutral axis",
  comp (some_ "equivalenceCalculations" (on "flatPanelRequired" =>. (w "about" ["laminateNeutralAxis"] ["chassisNeutralAxis", "skinMidplane"] &. on "sameLaminateAsChassis"))), "", false⟩
def F_4_4_2 : DetailRule := ⟨"F.4.4.2", "each calculation that must be made as a flat panel leaves out the panel's curvature and the chassis's cross section",
  comp (some_ "equivalenceCalculations" (on "flatPanelRequired" =>. w "geometry" ["flat"] ["actual"])), "", false⟩
def F_4_4_3 : DetailRule := ⟨"F.4.4.3", "the chassis's actual geometry is used only in calculations that need not be made as a flat panel",
  comp (some_ "equivalenceCalculations" (w "geometry" ["actual"] ["flat"] =>. off "flatPanelRequired")), "", false⟩

/-! ## F.7 -/

def mono (c : Cond) : Cond := tubeFrame |. c
def tubesEI (n i : Rat) : Expr := .q (n * 200000 * i)

def F_7_1_1 : DetailRule := ⟨"F.7.1.1", "every regulated zone of the monocoque is at least equivalent to the welded steel tubes it replaces in energy, bending, buckling and tension",
  mono (some_ "monocoqueZones" equivalent), "", false⟩
def F_7_1_2 : DetailRule := ⟨"F.7.1.2", "metallic zones are held to the same equivalence as composite ones: every zone, of either kind, passes F.7.1.1",
  mono (some_ "monocoqueZones" (w "construction" ["composite", "metallic"] ["wood", "plastic"] &. equivalent)), "", false⟩
def F_7_1_3 : DetailRule := ⟨"F.7.1.3", "every corner between panels used for equivalence is filled with core", mono (some_ "monocoqueCorners" (w "fill" ["core"] ["none", "laminateOnly", "expandingFoam"])), "", false⟩
def F_7_1_4 : DetailRule := ⟨"F.7.1.4", "every regulated section but the vertical side impact structure has an inspection hole of 4 mm (read as 3.5 to 4.5) where the stress is low",
  mono (some_ "monocoqueZones" (on "verticalSideImpact" |. (within (.q (7/2)) "inspectionHoleMm" (.q (9/2)) &. .f "holeStressMPa" ≤. .q (1/2) * "zoneGreatestStressMPa"))), "", false⟩
def F_7_1_5 : DetailRule := ⟨"F.7.1.5", "the strengths and stiffnesses of a composite monocoque come from its laminate tests; F.4 has its own checks",
  mono (some_ "monocoqueZones" (w "construction" ["metallic"] ["composite"] |. w "propertiesFrom" ["laminateTests"] ["datasheet", "handbook", "estimate"])), "", false⟩
def F_7_1_6 : DetailRule := ⟨"F.7.1.6", "where a composite monocoque is made in pieces, each seam is a scarf joint bonded with structural adhesive over its whole length. An empty list means it is one piece",
  mono (.all "monocoqueSeams" (w "joint" ["scarf"] ["butt", "lap", "bolted"] &. w "adhesive" ["structural"] ["nonStructural", "none"] &. .f "seamLengthMm" ≤. "bondedLengthMm")), "", false⟩
def F_7_1_7 : DetailRule := ⟨"F.7.1.7", "core splice joins every pair of adjacent core sections", mono (one "coreJoints" (.f "joints" ≤. "joinedWithCoreSplice")), "", false⟩
def F_7_2_1 : DetailRule := ⟨"F.7.2.1", "as an L section, the monocoque's Front Bulkhead is at least as stiff about the vertical and the lateral axis as the Size B tube of that side",
  mono (one "monocoqueBulkhead" (tubesEI 1 8509 ≤. "stiffnessAboutVerticalNmm2" &. tubesEI 1 8509 ≤. "stiffnessAboutLateralNmm2")), "", false⟩
def F_7_2_2 : DetailRule := ⟨"F.7.2.2", "the leg of the L section is taken no longer than 25 mm from the bulkhead's rearmost face", mono (one "monocoqueBulkhead" (.f "sectionLegMm" ≤. 25)), "", false⟩
def F_7_2_3 : DetailRule := ⟨"F.7.2.3", "a bulkhead that supports the Anti Intrusion Plate is at least as strong in perimeter shear as 1.5 mm of steel: 316 N for each mm of perimeter (0.577 x 365 MPa x 1.5 mm)",
  mono (one "monocoqueBulkhead" (off "supportsAntiIntrusionPlate" |. .q (577/1000 * 365 * 3/2) ≤. "perimeterShearNPerMm")), "", false⟩
def F_7_3_1 : DetailRule := ⟨"F.7.3.1", "the monocoque's bulkhead support is at least as stiff as the six Size C tubes it replaces", mono (one "monocoqueBulkheadSupport" (tubesEI 6 6695 ≤. "stiffnessNmm2")), "", false⟩
def F_7_3_2 : DetailRule := ⟨"F.7.3.2", "each vertical side of the bulkhead support, as a flat panel, is at least as stiff as one Size C tube",
  mono (one "monocoqueBulkheadSupport" (tubesEI 1 6695 ≤. "verticalSideStiffnessNmm2")), "", false⟩
def F_7_3_3 : DetailRule := ⟨"F.7.3.3", "the laminate of the bulkhead support holds at least 4 kN in a 25 mm perimeter shear test",
  mono (one "monocoqueBulkheadSupport" (4000 ≤. "perimeterShearN" &. w "shearFrom" ["physicalTest"] ["calculation", "datasheet"])), "", false⟩

/-- F.7.4.1 and F.7.6.1: plates parallel to the two sides of the tube, with gussets along them. -/
def hoopPlates (wall : Rat) : Cond := w "method" ["mechanical", "mechanicalAndBonded"] ["bonded"] &. .q wall ≤. "plateThicknessMm" &. 2 ≤. "platesParallelToTubeSides" &. 2 ≤. "sidesGusseted"
def laminatedIn : Cond := w "method" ["fullyLaminated"] ["mechanical", "mechanicalAndBonded", "bonded"]
def F_7_4_1 : DetailRule := ⟨"F.7.4.1", "the Front Hoop is mechanically attached to the monocoque by plates of at least 2.0 mm parallel to both sides of the tube, with gussets along both; or it is laminated in, as F.7.4.3 allows",
  mono (some_ "frontHoopToMonocoque" (laminatedIn |. hoopPlates 2)), "", false⟩
def F_7_4_2 : DetailRule := ⟨"F.7.4.2", "an attachment to the monocoque that carries 30 kN (F.7.8) is within 25 mm of every bend and node of the Front Hoop, but for the top centre",
  mono (some_ "hoopBendsAndNodes" (w "hoop" ["main"] ["front"] |. on "topCentre" |. (.f "distanceToAttachmentMm" ≤. 25 &. 30000 ≤. "attachmentStrengthN"))), "", false⟩
def F_7_4_3 : DetailRule := ⟨"F.7.4.3", "a Front Hoop laminated into the monocoque has core tight round its whole circumference (no expanding foam), is equivalent to six or more F.7.8 mounts with laminate that runs from the outer skin round the hoop and back, and leaves a gap of about 25 mm (read as 15 to 35) for inspection",
  mono (some_ "frontHoopToMonocoque" (laminatedIn =>. (w "coreRoundHoop" ["tightAllRound"] ["partial", "loose", "expandingFoam"] &. 6 ≤. "equivalentMounts" &.
    w "laminatePath" ["outerSkinRoundHoopToOuterSkin"] ["innerSkinOnly", "oneSide"] &. within 15 "inspectionGapMm" 35))), "", false⟩
def F_7_4_4 : DetailRule := ⟨"F.7.4.4", "adhesive is not the only thing that holds the Front Hoop to the monocoque",
  mono (some_ "frontHoopToMonocoque" (w "method" ["mechanical", "mechanicalAndBonded", "fullyLaminated"] ["bonded"])), "", false⟩
def F_7_5_1 : DetailRule := ⟨"F.7.5.1", "the Side Impact Zone in the calculations runs from the Front Hoop to the Main Hoop and is the vertical section up to at least 290 mm above the bottom of the floor with half the floor's width",
  mono (one "monocoqueSideImpact" (290 ≤. "zoneHeightMm" &. eq "floorShare" (.q (1/2)) &. .f "zoneRearXMm" ≤. "mainHoopXMm" &. .f "frontHoopXMm" ≤. "zoneFrontXMm")), "", false⟩
def F_7_5_2 : DetailRule := ⟨"F.7.5.2", "the Side Impact Zone is at least equivalent to three Size B tubes",
  mono (some_ "monocoqueZones" (w "zone" ["frontBulkhead", "frontBulkheadSupport", "sideImpactVertical", "floor", "other"] ["sideImpactZone"] |.
    (w "application" ["sideImpact"] ["frontBulkhead"] &. 3 ≤. "tubesReplaced" &. equivalent)) &. .any "monocoqueZones" (w "zone" ["sideImpactZone"] ["frontBulkhead", "frontBulkheadSupport", "sideImpactVertical", "floor", "other"])), "", false⟩
def F_7_5_3 : DetailRule := ⟨"F.7.5.3", "the part of the side between the floor and 345 mm above its lowest point is at least as stiff and strong as two Size B tubes, and has no opening between the hoops",
  mono (one "monocoqueSideImpact" (tubesEI 2 8509 ≤. "verticalStiffnessNmm2" &. .q (2 * 305 * 114) ≤. "verticalTensionYieldN" &. .q (2 * 365 * 114) ≤. "verticalTensionUltimateN" &. eq "openingsBelow345Mm" 0)), "", false⟩
def F_7_5_4 : DetailRule := ⟨"F.7.5.4", "the floor's equivalence is calculated as a flat panel", mono (one "monocoqueSideImpact" (w "floorCalculatedAs" ["flatPanel"] ["actualGeometry"])), "", false⟩
def F_7_5_5 : DetailRule := ⟨"F.7.5.5", "the laminate of the side impact structure holds at least 7.5 kN in a 25 mm perimeter shear test",
  mono (one "monocoqueSideImpact" (7500 ≤. "perimeterShearN" &. w "shearFrom" ["physicalTest"] ["calculation", "datasheet"])), "", false⟩
def F_7_6_1 : DetailRule := ⟨"F.7.6.1", "the Main Hoop is mechanically attached to the monocoque by steel plates of at least 2.0 mm parallel to both sides of the tube, with gussets along both",
  mono (some_ "mainHoopToMonocoque" (hoopPlates 2 &. w "plateMaterial" ["steel"] ["aluminum", "titanium", "composite"])), "", false⟩
def F_7_6_2 : DetailRule := ⟨"F.7.6.2", "an attachment to the monocoque that carries 30 kN (F.7.8) is within 25 mm of every bend and node of the Main Hoop below the top of the monocoque",
  mono (some_ "hoopBendsAndNodes" (w "hoop" ["front"] ["main"] |. on "aboveMonocoque" |. (.f "distanceToAttachmentMm" ≤. 25 &. 30000 ≤. "attachmentStrengthN"))), "", false⟩

/-! `monocoqueAttachments`: every point where the monocoque meets the hoops, bracing, supports or a tube frame. -/

def attach (c : Cond) : Cond := mono (some_ "monocoqueAttachments" c)
def joins (xs : List String) : Cond :=
  w "joins" xs (["mainHoop", "frontHoop", "frontHoopBracing", "mainHoopBracing", "mainHoopBracingSupport", "tubeFrame", "sideImpact"].filter (!xs.contains ·))
def bracing : Cond := joins ["frontHoopBracing", "mainHoopBracing", "mainHoopBracingSupport"]
def oneBolt : Cond := bracing &. 1 ≤. "bolts" &. critical &. .q (381/40) ≤. "boltDiameterMm" &. on "boltOnTubeCentreline"
def twoBolts : Cond := 2 ≤. "bolts" &. critical8
def F_7_7 : DetailRule := ⟨"F.7.7", "every attachment of tubular hoop bracing to the monocoque carries 30 kN in any direction and has the fasteners of F.7.8.4 or F.7.8.7",
  attach (bracing =>. (30000 ≤. "strengthAnyDirectionN" &. (twoBolts |. oneBolt))), "", false⟩
def F_7_8_1 : DetailRule := ⟨"F.7.8.1", "every attachment carries 30 kN in any direction. A Roll Hoop attached at three places a side has them at the bottom, the top and near the middle (within a sixth of the height); one attached at only the bottom and top carries 45 kN at each",
  attach (30000 ≤. "strengthAnyDirectionN" &. (joins ["mainHoop", "frontHoop"] =>.
    ((eq "placesPerSide" 2 &. 45000 ≤. "strengthAnyDirectionN" &. w "place" ["bottom", "top"] ["middle", "other"]) |.
      (3 ≤. "placesPerSide" &. (w "place" ["bottom", "top"] ["middle", "other"] |.
        (w "place" ["middle"] ["bottom", "top", "other"] &. within (.q (1/3)) "heightShareOfMonocoque" (.q (2/3)))))))), "", false⟩
def F_7_8_2 : DetailRule := ⟨"F.7.8.2", "where a tube frame meets the monocoque, the attachment is within 25 mm of a node and has parallel brackets on both sides of the hoop and side structure, or two perpendicular ones on the hoop and the side and back of the monocoque",
  attach (joins ["tubeFrame"] =>. (.f "distanceToNodeMm" ≤. 25 &. w "brackets" ["parallelBothSides", "twoPerpendicular"] ["single", "none"])), "", false⟩
def F_7_8_3 : DetailRule := ⟨"F.7.8.3", "the laminate, bracket, backing plate, insert, bearing area and welds of every attachment each carry its load, with the laminate's shear strength taken from a perimeter shear test",
  attach (30000 ≤. "laminateStrengthN" &. 30000 ≤. "bracketStrengthN" &. 30000 ≤. "backingPlateStrengthN" &. 30000 ≤. "insertStrengthN" &. 30000 ≤. "bearingStrengthN" &. 30000 ≤. "weldStrengthN" &.
    w "laminateShearFrom" ["perimeterShearTest"] ["datasheet", "estimate"]), "", false⟩
def F_7_8_4 : DetailRule := ⟨"F.7.8.4", "every attachment has at least two Critical Fasteners of 8 mm or 5/16 inch, or the single one F.7.8.7 allows", attach (twoBolts |. oneBolt), "", false⟩
def F_7_8_5 : DetailRule := ⟨"F.7.8.5", "every backing plate is steel of at least 2 mm, or at least as stiff and strong as 2 mm of steel",
  attach ((w "backingMaterial" ["steel"] ["aluminum", "titanium", "composite", "none"] &. 2 ≤. "backingThicknessMm") |.
    (w "backingMaterial" ["aluminum", "titanium", "composite"] ["steel", "none"] &. .f "steel2mmStiffnessNmm2" ≤. "backingStiffnessNmm2" &. .f "steel2mmStrengthN" ≤. "backingPlateStrengthN")), "the approval of an alternate material", false⟩
def F_7_8_6 : DetailRule := ⟨"F.7.8.6", "every mounting and backing plate is near circular or oval with no concave part, has no cut-out but its bolt holes, and keeps every hole at least 1.5 diameters from the nearest free edge",
  attach (w "plateShape" ["nearCircular", "nearOval"] ["concave", "notched", "irregular"] &. eq "cutouts" 0 &. .q (3/2) * "holeMm" ≤. "edgeDistanceMm"), "", false⟩
def F_7_8_7 : DetailRule := ⟨"F.7.8.7", "a single bolt is used only for hoop bracing and its supports, and is then a Critical Fastener of at least 10 mm or 3/8 inch on the tube's centreline",
  attach (2 ≤. "bolts" |. oneBolt), "", false⟩
def F_7_8_8 : DetailRule := ⟨"F.7.8.8", "every Roll Hoop attachment has a solid insert enclosed by both skins, or no gap between the skins there",
  attach (joins ["mainHoop", "frontHoop"] =>. w "core" ["solidEnclosedInsert", "skinsJoined"] ["openCore", "honeycomb", "foam", "exposedInsert"]), "", false⟩
def F_7_8_9 : DetailRule := ⟨"F.7.8.9", "the laminate from every attachment to the side impact structure is continuous and has core",
  attach (w "laminateToSideImpact" ["continuousWithCore"] ["continuousWithoutCore", "spliced", "interrupted"]), "", false⟩
def F_7_9_1 : DetailRule := ⟨"F.7.9.1", "every belt attachment carries 15 kN, and 30 kN where a lap and an anti-submarine belt mount are less than 125 mm apart; the two shoulder belt attachments together carry 30 kN",
  mono (some_ "harnessInMonocoque" (15000 ≤. "strengthN" &. (w "belt" ["shoulder"] ["lap", "antiSubmarine"] =>. 30000 ≤. "pairStrengthN") &.
    (w "belt" ["lap", "antiSubmarine"] ["shoulder"] =>. (125 ≤. "distanceToOtherBeltMountMm" |. 30000 ≤. "strengthN")))), "", false⟩
def F_7_9_2 : DetailRule := ⟨"F.7.9.2",
  "every belt attachment is proven by a physical test of the car's layup and bracket: the fixture's edges are 125 mm or more from the load; lap and anti-submarine loads are normal to the panel; a shoulder load is between 90° and the installed angle, or between 90° and 45° for belts installed below 45°; a shoulder sample is no larger than the built section and no wider than the panel height; a free edge is not supported",
  mono (some_ "harnessInMonocoque" (w "strengthFrom" ["physicalTest"] ["calculation", "datasheet"] &. on "sameLayupAndBracket" &. 125 ≤. "fixtureEdgeToLoadMm" &.
    (w "belt" ["lap", "antiSubmarine"] ["shoulder"] =>. eq "testAngleDeg" 90) &.
    (w "belt" ["shoulder"] ["lap", "antiSubmarine"] =>. (.f "testAngleDeg" ≤. 90 &. (45 ≤. "installedAngleDeg" =>. .f "installedAngleDeg" ≤. "testAngleDeg") &. (.f "installedAngleDeg" <. 45 =>. 45 ≤. "testAngleDeg") &.
      .f "sampleLengthMm" ≤. "builtSectionLengthMm" &. .f "sampleWidthMm" ≤. "builtSectionWidthMm" &. .f "sampleWidthMm" ≤. "panelHeightMm")) &.
    (on "nearFreeEdge" =>. off "freeEdgeSupportedInTest"))), "", false⟩

def compositeRules : List DetailRule := [F_4_1_3, F_4_2_1, F_4_2_2, F_4_2_3, F_4_2_4, F_4_2_5, F_4_2_6, F_4_3_1, F_4_3_2, F_4_3_3, F_4_3_4, F_4_4_1, F_4_4_2, F_4_4_3,
  F_7_1_1, F_7_1_2, F_7_1_3, F_7_1_4, F_7_1_5, F_7_1_6, F_7_1_7, F_7_2_1, F_7_2_2, F_7_2_3, F_7_3_1, F_7_3_2, F_7_3_3, F_7_4_1, F_7_4_2, F_7_4_3, F_7_4_4,
  F_7_5_1, F_7_5_2, F_7_5_3, F_7_5_4, F_7_5_5, F_7_6_1, F_7_6_2, F_7_7, F_7_8_1, F_7_8_2, F_7_8_3, F_7_8_4, F_7_8_5, F_7_8_6, F_7_8_7, F_7_8_8, F_7_8_9, F_7_9_1, F_7_9_2]

end Fsae.Detail
