import Fsae.Rules.Details.Basic

/-! # Impact attenuator and Anti Intrusion Plate: F.8 -/

namespace Fsae.Detail

def attenuatorRear : Expr := carNum "rear of the attenuator box" (fun d => (boxes d .impactAttenuator).map (·.min.x)) least
def plateRear : Expr := carNum "rear of the plate box" (fun d => (boxes d .antiIntrusionPlate).map (·.min.x)) least
def plateFront : Expr := carNum "front of the plate box" (fun d => (boxes d .antiIntrusionPlate).map (·.max.x)) most
def bulkheadFront : Expr := carNum "foremost point of the Front Bulkhead" (fun d => (ends d .frontBulkhead).map (·.x)) most
def bulkheadRear : Expr := carNum "rearmost point of the Front Bulkhead" (fun d => (ends d .frontBulkhead).map (·.x)) least

/-- `impactAttenuator.type`. -/
def customIA : Cond := w "type" ["custom"] ["standardFoam", "standardHoneycomb"]
def standardIA : Cond := w "type" ["standardFoam", "standardHoneycomb"] ["custom"]
def ia (c : Cond) : Cond := one "impactAttenuator" c
/-- True for a standard attenuator, else `c`. -/
def ifCustom (c : Cond) : Cond := ia (standardIA |. c)
def attached (how : String) : Cond := w "attachment" [how] (["bonded", "welded", "bolted"].filter (· != how))
def steelOrAluminumPlate : Cond := .all "antiIntrusionPlate" (w "material" ["steel", "aluminum"] ["composite"])

def F_8_1_1 : DetailRule := ⟨"F.8.1.1", "an attenuator box and an Anti Intrusion Plate box are drawn: the attenuator starts at the front of the plate, and the plate is at or ahead of the Front Bulkhead's centreline",
  1 ≤. carCount "attenuator boxes" (fun d => (boxes d .impactAttenuator).length) &. 1 ≤. carCount "plate boxes" (fun d => (boxes d .antiIntrusionPlate).length) &.
    plateFront ≤. attenuatorRear &. bulkheadRear ≤. plateRear &. bulkheadFront ≤. plateFront, "", false⟩
def F_8_1_2 : DetailRule := ⟨"F.8.1.2", "both joints, attenuator to plate and plate to bulkhead, carry the sideways and vertical loads of an off-axis impact",
  2 ≤. .count "frontImpactJoints" &. .all "frontImpactJoints" (0 <. "transverseLoadN" &. .f "transverseLoadN" ≤. "transverseStrengthN" &. 0 <. "verticalLoadN" &. .f "verticalLoadN" ≤. "verticalStrengthN") &.
    .any "frontImpactJoints" (w "joint" ["attenuatorToPlate"] ["plateToBulkhead"]) &. .any "frontImpactJoints" (w "joint" ["plateToBulkhead"] ["attenuatorToPlate"]), "", false⟩
def F_8_3_1 : DetailRule := ⟨"F.8.3.1", "the plate is steel or aluminum; or a composite plate holds at least 120 kN over an area of 200 x 100 mm, and more than the attenuator's peak force",
  steelOrAluminumPlate |. one "antiIntrusionPlate" (120000 ≤. "strengthN" &. 200 ≤. "loadedWidthMm" &. 100 ≤. "loadedHeightMm" &. .at_ "impactAttenuator" "peakForceN" <. "strengthN"), "", false⟩
def F_8_3_2 : DetailRule := ⟨"F.8.3.2", "the plate is steel or aluminum; or a composite plate's strength is proven by a physical test this year on a section at least as strong and stiff as a baseline bulkhead, or the first 50 mm of the chassis; or by laminate tests with 3 point bending and perimeter shear calculations",
  steelOrAluminumPlate |. one "antiIntrusionPlate"
    ((w "strengthFrom" ["physicalTest"] ["laminateTests", "datasheet"] &. eq "testYear" 2027 &. ((.f "baselineStrengthN" ≤. "fixtureStrengthN" &. .f "baselineStiffnessNPerMm" ≤. "fixtureStiffnessNPerMm") |. 50 ≤. "chassisSectionTestedMm")) |.
      (w "strengthFrom" ["laminateTests"] ["physicalTest", "datasheet"] &. 120000 ≤. "bendingStrengthN" &. 120000 ≤. "perimeterShearStrengthN")), "", false⟩
def F_8_4_1 : DetailRule := ⟨"F.8.4.1", "the attenuator is an approved Standard Impact Attenuator, not modified, or a custom one of the team's design that has been tested",
  ia ((standardIA &. off "modified") |. (customIA &. 1 ≤. "testsPassed")), "", false⟩
def F_8_4_2 : DetailRule := ⟨"F.8.4.2", "a custom attenuator is at least 200 mm long along the car, and at least 100 mm high and 200 mm wide for the 200 mm ahead of the bulkhead; foam segments are bonded together, and honeycomb segments have a continuous panel between them",
  ifCustom (200 ≤. "lengthMm" &. 100 ≤. "leastHeightInFirst200Mm" &. 200 ≤. "leastWidthInFirst200Mm" &.
    (eq "segments" 1 |. (w "core" ["foam"] ["honeycomb", "other"] &. on "allSegmentsBonded") |. (w "core" ["honeycomb"] ["foam", "other"] &. .f "segments" ≤. .f "panelsBetweenSegments" + 1))), "", false⟩
def F_8_5_4 : DetailRule := ⟨"F.8.5.4", "a welded attenuator has welds longer than 25 mm, with no gap longer than the welds beside it",
  ia (w "attachment" ["bonded", "bolted"] ["welded"] |. (25 <. "shortestWeldMm" &. .f "longestWeldGapMm" ≤. "shortestWeldMm")), "", false⟩
def F_8_5_5 : DetailRule := ⟨"F.8.5.5", "a bolted attenuator is bolted straight to the Primary Structure with at least eight Critical Fasteners of 8 mm or 5/16 inch, 50 mm or more apart, each good for 15 kN in pullout, tearout and bending",
  ia (w "attachment" ["bonded", "welded"] ["bolted"] |. (8 ≤. "bolts" &. critical8 &. 50 ≤. "leastBoltSpacingMm" &. 15000 ≤. "pulloutN" &. 15000 ≤. "tearoutN" &. 15000 ≤. "boltBendingN" &.
    w "boltedTo" ["primaryStructure"] ["antiIntrusionPlate", "bracket"])), "", false⟩
def F_8_6_2 : DetailRule := ⟨"F.8.6.2", "there is no front wing; every bodywork mount near the front is aft of the Anti Intrusion Plate, and its tab reaches no more than 25 mm ahead of it",
  carCount "Aerodynamic Device boxes" (fun d => (boxes d .aeroDevice).length) ≤. 0 &. .all "frontBodyworkMounts" (.f "mountAheadOfPlateMm" ≤. 0 &. .f "tabAheadOfPlateMm" ≤. 25), "", false⟩

/-- `objectsAheadOfPlate`: things ahead of the plate that do not crush, but for light bodywork and outboard wheel assemblies. -/
def F_8_7_3 : DetailRule := ⟨"F.8.7.3", "the force of every other object ahead of the plate comes from the test method or the calculation method, and with the attenuator's peak it stays within 40 g on 300 kg (117.72 kN). An empty list means there is none",
  .all "objectsAheadOfPlate" (w "forceFrom" ["test", "calculation"] ["estimate", "none"] &. .f "forceN" + .at_ "impactAttenuator" "peakForceN" ≤. .q 117720), "", false⟩
def F_8_7_4 : DetailRule := ⟨"F.8.7.4", "a force from the test method was measured together with the attenuator, or without it and then added to the attenuator's peak",
  .all "objectsAheadOfPlate" (w "forceFrom" ["test"] ["calculation", "estimate", "none"] =>. (w "testedWith" ["attenuatorAttached"] ["attenuatorNotAttached"] |.
    (w "testedWith" ["attenuatorNotAttached"] ["attenuatorAttached"] &. eq "totalForceN" (.f "forceN" + .at_ "impactAttenuator" "peakForceN")))), "", false⟩
def F_8_7_5 : DetailRule := ⟨"F.8.7.5", "a force from the calculation method is the least of the mount's fastener shear, tearout and link buckling loads, added to the attenuator's peak",
  .all "objectsAheadOfPlate" (w "forceFrom" ["calculation"] ["test", "estimate", "none"] =>.
    (.f "forceN" ≤. "fastenerShearN" &. .f "forceN" ≤. "tearoutN" &. .f "forceN" ≤. "linkBucklingN" &.
      (.f "fastenerShearN" ≤. "forceN" |. .f "tearoutN" ≤. "forceN" |. .f "linkBucklingN" ≤. "forceN") &.
      eq "totalForceN" (.f "forceN" + .at_ "impactAttenuator" "peakForceN"))), "", false⟩

/-! F.8.8.2: the Standard Impact Attenuators are approved to it. A custom one is read from its test. -/

def F_8_8_2 : DetailRule := ⟨"F.8.8.2", "the attenuator is an approved standard one, not modified; or stops 300 kg from 7.0 m/s at no more than 20 g on average and 40 g at the peak, and absorbs more than 7350 J",
  ia ((standardIA &. off "modified") |. (eq "testMassKg" 300 &. eq "testSpeedMPerS" 7 &. .f "averageG" ≤. 20 &. .f "peakG" ≤. 40 &. 7350 <. "energyJ")), "", false⟩
def F_8_8_5 : DetailRule := ⟨"F.8.8.5", "a custom attenuator's test was made for the 2027 competition", ifCustom (eq "testYear" 2027), "", false⟩
def F_8_8_6 : DetailRule := ⟨"F.8.8.6", "a custom attenuator was tested on the plate with the car's own attachment, on a section at least as strong and stiff as a baseline bulkhead and not a solid block, with 50 mm or more clear behind the plate, and the plate bent no more than 25 mm for good",
  ifCustom (on "testedWithCarAttachment" &. w "testFixture" ["representativeSection"] ["solidBlock", "flatPlate"] &. .f "baselineStrengthN" ≤. "fixtureStrengthN" &. .f "baselineStiffnessNPerMm" ≤. "fixtureStiffnessNPerMm" &.
    50 ≤. "clearanceBehindPlateMm" &. .f "platePermanentDeflectionMm" ≤. 25), "", false⟩
def F_8_8_7 : DetailRule := ⟨"F.8.8.7", "a custom composite attenuator was tested dynamically, any other dynamically or quasi-statically; a dynamic test was made at a dedicated facility run by professional staff or faculty, on apparatus the team did not build",
  ifCustom ((w "testType" ["dynamic"] ["quasiStatic"] &. w "testPlace" ["dedicatedFacility"] ["teamBuiltRig", "teamWorkshop"] &. w "supervisedBy" ["professionalStaff", "faculty"] ["students", "nobody"]) |.
    (w "testType" ["quasiStatic"] ["dynamic"] &. w "core" ["foam", "honeycomb", "other"] ["composite"])), "the care advised in c", false⟩
def F_8_8_8 : DetailRule := ⟨"F.8.8.8", "with acceleration data from a dynamic test, the average deceleration comes from the raw data, and only a CFC 60 or a 100 Hz third order low pass Butterworth filter is used, and only for peaks above 40 g",
  ifCustom (w "testType" ["quasiStatic"] ["dynamic"] |. (w "averageFrom" ["rawData"] ["filteredData"] &. (w "peakFilter" ["none"] ["CFC60", "butterworth100Hz3rdOrder", "other"] |.
    (w "peakFilter" ["CFC60", "butterworth100Hz3rdOrder"] ["none", "other"] &. 40 <. "rawPeakG")))), "", false⟩

def frontImpactRules : List DetailRule := [F_8_1_1, F_8_1_2, F_8_3_1, F_8_3_2, F_8_4_1, F_8_4_2, F_8_5_4, F_8_5_5, F_8_6_2, F_8_7_3, F_8_7_4, F_8_7_5, F_8_8_2, F_8_8_5, F_8_8_6, F_8_8_7, F_8_8_8]

end Fsae.Detail
