import Fsae.Rules.BrakeSystem
import Fsae.Rules.Envelope

/-!
# Harness, head restraint, cockpit, steering, suspension travel, wheels and tyres (`systems.json`)

`sysEntry` decides a stated condition. `declaredEntry` never passes: its rule needs evidence, and it fails when the data
declare the opposite. A yes/no field that only repeats a rule is read by `declaredEntry` alone.
-/

namespace Fsae

/-- The value is given and `p` holds of it. -/
def Given {α : Type} (o : Option α) (p : α → Prop) : Prop := ∃ v, o = some v ∧ p v
instance {α : Type} (o : Option α) (p : α → Prop) [DecidablePred p] : Decidable (Given o p) :=
  match o with
  | some v => decidable_of_iff (p v) ⟨fun h => ⟨v, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
  | none => .isFalse fun ⟨_, e, _⟩ => nomatch e

def sysEntry (id stmt what : String) (P Q : Design → Prop) [DecidablePred P] [DecidablePred Q] (detail : Design → String) :
    CheckEntry where
  id := id
  statement := stmt
  decide d := propTri (P d) (Q d)
  explain d := [{ subject := what, verdict := propTri (P d) (Q d), detail := detail d }]

def declaredEntry (id stmt what : String) (Bad : Design → Prop) [DecidablePred Bad] : CheckEntry :=
  sysEntry id stmt what (fun _ => False) Bad fun d => if Bad d then "the data declare otherwise" else "needs evidence"

def yn : Option Bool → String
  | some true => "yes" | some false => "no" | none => "not given"

abbrev harnessOf (d : Design) : HarnessSpec := (sys d).harness
abbrev restraintOf (d : Design) : HeadRestraintSpec := (sys d).headRestraint
abbrev steeringOf (d : Design) : SteeringSpec := (sys d).steering
abbrev wheelSpec (d : Design) : WheelSpec := (sys d).wheelSpec
abbrev tyresOf (d : Design) : TyreSpec := (sys d).tyres
abbrev cockpitOf (d : Design) : CockpitSpec := (sys d).cockpit

/-! ## T.1.3 and T.1.4 cockpit -/

def L_T_1_3_1 : CheckEntry := evidenceEntry "T.1.3.1" "the driver's hips are completely inside the Major Structure: evidence"
def L_T_1_3_2 : CheckEntry := evidenceEntry "T.1.3.2"
  "with the feet on the pedals, no part of the feet and legs ahead of the Front Hoop is above or outside the structural tubing: evidence"
def L_T_1_3_3 : CheckEntry := evidenceEntry "T.1.3.3"
  "moving suspension and steering parts and sharp edges between the Front Hoop and 100 mm behind the pedals have solid shields: evidence"
def L_T_1_3_4 : CheckEntry := declaredEntry "T.1.3.4"
  "the covers over suspension and steering parts are not declared fixed (movingPartsShielded.shieldsRemovable false)" "covers"
  fun d => (cockpitOf d).shieldsRemovable = some false
def L_T_1_4_1 : CheckEntry := declaredEntry "T.1.4.1"
  "the accelerator is not declared without return to 0% or without a positive stop (returnsToZero or positiveStop false)"
  "accelerator pedal" fun d => (cockpitOf d).pedalReturns = some false ∨ (cockpitOf d).pedalStop = some false
def L_T_1_4_2 : CheckEntry := declaredEntry "T.1.4.2"
  "a throttle mechanism that could jam is not declared uncovered (jammableMechanismCovered false)" "throttle mechanism"
  fun d => (cockpitOf d).mechanismCovered = some false
def L_T_1_4_3 : CheckEntry := evidenceEntry "T.1.4.3"
  "every Vehicle Control is worked with the whole driver inside the Side Impact Structure and its side planes: evidence"

/-! ## T.2.2 to T.2.7 harness -/

def PointsOk (d : Design) : Prop := (harnessOf d).points ∈ [some 5, some 6, some 7]
instance : DecidablePred PointsOk := fun d => by unfold PointsOk; infer_instance

def L_T_2_2_1 : CheckEntry := sysEntry "T.2.2.1"
  "the harness has 5, 6 or 7 points and its specification is SFI 16.1, SFI 16.5 or FIA 8853/2016" "harness"
  (fun d => PointsOk d ∧ (harnessOf d).standard ∈ [some .sfi16_1, some .sfi16_5, some .fia8853_2016])
  (fun d => (harnessOf d).points ≠ none ∧ ¬PointsOk d)
  fun d => s!"{optStr (harnessOf d).points} points"
def L_T_2_2_2 : CheckEntry := declaredEntry "T.2.2.2" "the belts are not declared unlabelled (labelled false)" "belt labels"
  fun d => (harnessOf d).labelled = some false
def L_T_2_2_3 : CheckEntry := sysEntry "T.2.2.3" "expiryYear is 2027 (the competition year) or later" "harness expiry"
  (fun d => Given (harnessOf d).expiryYear fun y => 2027 ≤ y) (fun d => Given (harnessOf d).expiryYear fun y => ¬2027 ≤ y)
  fun d => s!"expires {optStr (harnessOf d).expiryYear}"
def L_T_2_2_4 : CheckEntry := evidenceEntry "T.2.2.4" "the harness is new or like new: evidence"
def L_T_2_2_5 : CheckEntry := evidenceEntry "T.2.2.5" "harness hardware is installed and threaded to the maker's instructions: evidence"
def L_T_2_2_6 : CheckEntry := declaredEntry "T.2.2.6" "harness hardware is not declared modified (modified true)" "harness hardware"
  fun d => (harnessOf d).modified = some true

/-- The template's back line (F.5.6.6) is given, and at most 30° from vertical. -/
def Upright (d : Design) : Prop := Given d.driverTemplate fun t => nondegenerate (backVec t) = true ∧ isUpright t = true
def Reclined (d : Design) : Prop := Given d.driverTemplate fun t => nondegenerate (backVec t) = true ∧ isUpright t = false
instance : DecidablePred Upright := fun d => by unfold Upright; infer_instance
instance : DecidablePred Reclined := fun d => by unfold Reclined; infer_instance

def SixOrSeven (d : Design) : Prop := (harnessOf d).points ∈ [some 6, some 7]
instance : DecidablePred SixOrSeven := fun d => by unfold SixOrSeven; infer_instance

def L_T_2_3_1 : CheckEntry := sysEntry "T.2.3.1"
  ("the driver template's back line is at most 30° from vertical (upright, so the rule does not apply), or the harness has 6 " ++
   "or 7 points and its anti-submarine belts have tilt lock adjusters (antiSubmarineAdjuster) or are two sets (antiSubmarineSets)")
  "driving position"
  (fun d => Upright d ∨ (Reclined d ∧ SixOrSeven d ∧
    ((harnessOf d).antiSubmarineAdjuster = some .tiltLock ∨ (harnessOf d).antiSubmarineSets = some 2)))
  (fun d => Reclined d ∧ (harnessOf d).points ≠ none ∧ ¬SixOrSeven d)
  fun d => if Upright d then "upright" else if Reclined d then "reclined" else "no driver template"
def L_T_2_3_2 : CheckEntry := sysEntry "T.2.3.2" "the lap belts have tilt lock adjusters (lapAdjuster is tiltLock)" "lap belts"
  (fun d => (harnessOf d).lapAdjuster = some .tiltLock) (fun _ => False)
  fun d => if (harnessOf d).lapAdjuster = some .tiltLock then "tilt lock" else "not declared tilt lock"
def L_T_2_3_3 : CheckEntry := sysEntry "T.2.3.3" "the shoulder belts are separate straps or H type; Y type fails" "shoulder belts"
  (fun d => (harnessOf d).shoulderType ∈ [some .separateStraps, some .hType]) (fun d => (harnessOf d).shoulderType = some .yType)
  fun d => match (harnessOf d).shoulderType with
    | some .separateStraps => "separate straps" | some .hType => "H type" | some .yType => "Y type" | _ => "not given"
def L_T_2_4_2 : CheckEntry := evidenceEntry "T.2.4.2" "any belt guide or support is material meeting F.3.2.1.j: evidence"

/-- Every belt attachment is given, and none is by an eye or through an insert (which may take an eyebolt). -/
def NoEyes (d : Design) : Prop :=
  ∀ a ∈ [(sys d).lapAttachment, (sys d).shoulderAttachment, (sys d).antiSubmarineAttachment],
    a ∈ [some .boltToTab, some .wrapAroundBar, some .wrapAroundTube]
instance : DecidablePred NoEyes := fun d => by unfold NoEyes; infer_instance
def eyeDetail (d : Design) : String := if NoEyes d then "no belt is attached by an eye" else "an eye or insert is used, or an attachment is not given"

def L_T_2_4_5 : CheckEntry := sysEntry "T.2.4.5"
  "every belt is bolted to a tab or wrapped around a tube, so no eyebolt or weld eye is used; otherwise evidence" "eyebolts and weld eyes"
  NoEyes (fun _ => False) eyeDetail
def L_T_2_4_6 : CheckEntry := sysEntry "T.2.4.6"
  "every belt is bolted to a tab or wrapped around a tube, so no eyebolt is locked by its belt; otherwise evidence" "eyebolts"
  NoEyes (fun _ => False) eyeDetail

def L_T_2_5_1 : CheckEntry := evidenceEntry "T.2.5.1" "the lap belts pass around the pelvis below the hip bones: evidence"
def L_T_2_5_2 : CheckEntry := declaredEntry "T.2.5.2"
  "the lap belts are not declared to touch the seat or structure before the driver (touchesSeatOrStructure true)" "lap belts"
  fun d => (harnessOf d).touchesSeatOrStructure = some true
def L_T_2_5_3 : CheckEntry := declaredEntry "T.2.5.3"
  "the seat's belt openings are not declared unrolled (seatOpeningsRolled false)" "seat openings"
  fun d => (harnessOf d).seatOpeningsRolled = some false

def attachStr : Option BeltAttachment → String
  | some .boltToTab => "bolted to a tab" | some .boltThroughInsert => "bolted through an insert" | some .clipToEye => "clipped to an eye"
  | some .wrapAroundBar => "wrapped around the bar" | some .wrapAroundTube => "wrapped around a tube" | _ => "not given"

def L_T_2_5_6 : CheckEntry := sysEntry "T.2.5.6"
  "the lap belts are bolted to a tab, bolted through an insert or clipped to an eye; wrapping fails" "lap belts"
  (fun d => (sys d).lapAttachment ∈ [some .boltToTab, some .boltThroughInsert, some .clipToEye])
  (fun d => (sys d).lapAttachment ∈ [some .wrapAroundBar, some .wrapAroundTube]) fun d => attachStr (sys d).lapAttachment
def L_T_2_5_7 : CheckEntry := declaredEntry "T.2.5.7" "the lap belts are not declared unable to pivot (lapPivotsFreely false)" "lap belts"
  fun d => (harnessOf d).lapPivotsFreely = some false
def L_T_2_6_3 : CheckEntry := sysEntry "T.2.6.3"
  "the shoulder belts wrap around the bar or bolt through an insert; a tab or an eye needs evidence of its gussets and loading" "shoulder belts"
  (fun d => (sys d).shoulderAttachment ∈ [some .wrapAroundBar, some .boltThroughInsert]) (fun _ => False)
  fun d => attachStr (sys d).shoulderAttachment
def L_T_2_7_1 : CheckEntry := sysEntry "T.2.7.1"
  "the harness has 6 or 7 points, so the 5 point mounting does not apply; otherwise evidence" "anti-submarine belt"
  SixOrSeven (fun _ => False) fun d => s!"{optStr (harnessOf d).points} points"
def L_T_2_7_3 : CheckEntry := declaredEntry "T.2.7.3"
  "the anti-submarine belts are not declared to touch the seat or structure before the driver (touchesSeatOrStructure true)"
  "anti-submarine belts" fun d => (harnessOf d).touchesSeatOrStructure = some true

/-- `p` is within `onTol` of a straight centreline piece of `m`. -/
def OnTube (d : Design) (m : Member) (p : Vec3) : Prop :=
  ∃ s ∈ m.segments, s = .line s.start s.stop ∧ segDist2 (d.pos s.start) (d.pos s.stop) p ≤ onTol ^ 2
instance (d : Design) (m : Member) (p : Vec3) : Decidable (OnTube d m p) := by unfold OnTube; infer_instance

/-- The named tube is steel with role harnessAttachment (its size is F.3.2.1's check), and joins two Lower Side Impact tubes. -/
def JoinsLowerTubes (d : Design) (name : String) : Prop :=
  ∃ m ∈ d.members, m.id = name ∧ m.role = .harnessAttachment ∧ (∀ p ∈ m.ends d, ∃ l ∈ d.withRole .sideImpactLower, OnTube d l p) ∧
    ∀ l ∈ d.withRole .sideImpactLower, ∃ p ∈ m.ends d, ¬OnTube d l p
instance (d : Design) (n : String) : Decidable (JoinsLowerTubes d n) := by unfold JoinsLowerTubes; infer_instance

def L_T_2_7_4 : CheckEntry := sysEntry "T.2.7.4"
  ("the anti-submarine belts are bolted to a tab, bolted through an insert, clipped to an eye, or wrapped around the frame " ++
   "member named antiSubmarineTube, which has role harnessAttachment and ends on two different Lower Side Impact tubes. It fails " ++
   "if they wrap the shoulder bar, or if antiSubmarineBeltCanTouchGround is true; ground contact otherwise needs evidence")
  "anti-submarine belts"
  (fun d => (harnessOf d).beltCanTouchGround ≠ some true ∧
    ((sys d).antiSubmarineAttachment ∈ [some .boltToTab, some .boltThroughInsert, some .clipToEye] ∨
     ((sys d).antiSubmarineAttachment = some .wrapAroundTube ∧ Given (harnessOf d).antiSubmarineTube (JoinsLowerTubes d))))
  (fun d => (sys d).antiSubmarineAttachment = some .wrapAroundBar ∨
    ((sys d).antiSubmarineAttachment = some .wrapAroundTube ∧ (harnessOf d).beltCanTouchGround = some true))
  fun d => s!"{attachStr (sys d).antiSubmarineAttachment}, tube {(harnessOf d).antiSubmarineTube.getD "not given"}"

/-! ## T.2.8 head restraint -/

def restraints (d : Design) : List Part := partsWith d .headRestraint
def L_T_2_8_1 : CheckEntry := sysEntry "T.2.8.1" "the layout has a box tagged headRestraint" "head restraint"
  (fun d => restraints d ≠ []) (fun _ => False) fun d => s!"{(restraints d).length} listed"
def L_T_2_8_2 : CheckEntry := declaredEntry "T.2.8.2" "the Head Restraint is not declared far from vertical (nearVertical false)" "head restraint"
  fun d => (restraintOf d).nearVertical = some false

/-- Points of the Rollover Protection Envelope: hoops and Main Hoop Braces in side view, the Main Hoop in front view. The
envelope contains their convex hulls. -/
def rolloverSide (d : Design) : List P2 :=
  (d.withRole .mainHoop ++ d.withRole .frontHoop ++ d.withRole .mainHoopBrace).flatMap fun m => (solidPts d m).map sideP2
def rolloverFront (d : Design) : List P2 := (d.withRole .mainHoop).flatMap fun m => (solidPts d m).map frontP2

/-- `p` is in a triangle of the given points. -/
def inHull (pts : List P2) (p : P2) : Bool :=
  match findTri (hullOf pts) p with
  | some (a, b, c) => inTri a b c p && pts.contains a && pts.contains b && pts.contains c
  | none => false

def InRollover (d : Design) (b : Part) : Prop :=
  (∀ q ∈ rectCorners (sideP2 b.min) (sideP2 b.max), inHull (rolloverSide d) q = true) ∧
    ∀ q ∈ rectCorners (frontP2 b.min) (frontP2 b.max), inHull (rolloverFront d) q = true
instance (d : Design) (b : Part) : Decidable (InRollover d b) := by unfold InRollover; infer_instance

def L_T_2_8_3 : CheckEntry := sysEntry "T.2.8.3"
  ("every headRestraint box is inside the Rollover Protection Envelope: in side view the convex hull of the hoops and Main Hoop " ++
   "Braces, in front view that of the Main Hoop; outside it is undetermined, as Head Restraint Protection may hold it. " ++
   "The mounting's own parts need evidence") "head restraint"
  (fun d => restraints d ≠ [] ∧ ∀ b ∈ restraints d, InRollover d b) (fun _ => False)
  fun d => if (restraints d).isEmpty then "none listed" else if ∀ b ∈ restraints d, InRollover d b then "inside" else "not shown inside"

/-- Every other listed box is more than 25 mm away. -/
def closeItems (d : Design) : List Part :=
  d.parts.filter fun p => p.role != .headRestraint && (restraints d).any fun r => decide (boxDist2 (pedalBoxOf r) (pedalBoxOf p) ≤ 625)
def L_T_2_8_4 : CheckEntry := sysEntry "T.2.8.4"
  ("every other box in the layout is more than 25 mm from the headRestraint boxes, and itemsAttached is not true; lines and " ++
   "undrawn items need evidence") "items near the head restraint"
  (fun d => restraints d ≠ [] ∧ closeItems d = [] ∧ (restraintOf d).itemsAttached ≠ some true)
  (fun d => closeItems d ≠ [] ∨ (restraintOf d).itemsAttached = some true)
  fun d => if (closeItems d).isEmpty then "no box within 25 mm" else "within 25 mm: " ++ ", ".intercalate ((closeItems d).map (·.name))

/-- The frame members named as struts. -/
def struts (d : Design) : List Member := d.members.filter fun m => (restraintOf d).strutMembers.contains m.id
/-- Second moment of area (mm⁴) with 3.14 for π, so never too large. -/
def tubeI (p : Section) : Rat := 157 / 50 / 64 * (p.od ^ 4 - (p.od - 2 * p.wall) ^ 4)
/-- Squared length of a straight one-piece member, or none. -/
def straightLen2 (d : Design) (m : Member) : Option Rat :=
  match m.segments with
  | [.line a b] => some (dist2 (d.pos a) (d.pos b))
  | _ => none
/-- Square of the bending stress with 900 N at mid span on one strut, simply supported: (F L / 4) (D / 2) / I. -/
def strutStress2 (d : Design) (m : Member) (l2 : Rat) : Rat := (900 / 4 * (m.profile.od / 2) / tubeI m.profile) ^ 2 * l2
/-- Least sideways distance between two struts' ends. -/
def FarApart (d : Design) (s : Rat) : Prop :=
  ∀ m ∈ struts d, ∀ n ∈ struts d, m.id ≠ n.id → ∀ p ∈ m.ends d, ∀ q ∈ n.ends d, s ≤ p.y - q.y ∨ s ≤ q.y - p.y
instance (d : Design) (s : Rat) : Decidable (FarApart d s) := by unfold FarApart; infer_instance

/-- The headRestraint boxes lie between two or more round steel struts, each of which alone holds 900 N at mid span at no more than 180 MPa; and the padding
stands off them by `e` at most twice their spacing and 3/4 of their length, so 300 N sideways or upward (300 N plus its
couple 300 e / spacing; the moment 300 e) loads a strut less than that. -/
def StrutsHold (d : Design) : Prop :=
  2 ≤ (struts d).length ∧
    (∀ m ∈ struts d, m.material = .steel ∧ m.profile.shape = .round ∧ 0 < tubeI m.profile ∧
      Given (straightLen2 d m) fun l2 => strutStress2 d m l2 ≤ 180 ^ 2 ∧
        Given (restraintOf d).eccentricityMm fun e => 0 ≤ e ∧ (4 / 3 * e) ^ 2 ≤ l2) ∧
    (Given (restraintOf d).eccentricityMm fun e => FarApart d (e / 2)) ∧
    restraints d ≠ [] ∧ ∀ b ∈ restraints d, (∃ m ∈ struts d, ∃ p ∈ m.ends d, p.y ≤ b.min.y) ∧ ∃ m ∈ struts d, ∃ p ∈ m.ends d, b.max.y ≤ p.y
instance : DecidablePred StrutsHold := fun d => by unfold StrutsHold; infer_instance

/-- A strut is over 300 MPa even with built-in ends (half the moment), carrying only its share of the 900 N. -/
def StrutsBreak (d : Design) : Prop :=
  ∃ m ∈ struts d, 0 < tubeI m.profile ∧ Given (straightLen2 d m) fun l2 =>
    (2 * 300 * ((struts d).length : Rat)) ^ 2 < strutStress2 d m l2
instance : DecidablePred StrutsBreak := fun d => by unfold StrutsBreak; infer_instance

def L_T_2_8_5 : CheckEntry := sysEntry "T.2.8.5"
  ("calculated for the frame members named in headRestraint.struts.members (two or more round steel tubes, the padding between them): 900 N at mid span on " ++
   "one strut, simply supported, gives at most 180 MPa (as-welded yield, F.3.4.1), and 300 N sideways or vertical at the padding " ++
   "face, lateralLoadEccentricityMm in front, loads a strut less. It fails above 300 MPa with built-in ends and the load shared. " ++
   "The padding's plate, its fasteners and the strut welds need evidence") "head restraint struts"
  StrutsHold StrutsBreak
  fun d => if (struts d).isEmpty then "no struts named" else "; ".intercalate ((struts d).map fun m =>
    match straightLen2 d m with
    | some l2 => s!"{m.id} {fmtF3 (Float.sqrt (ratF (if tubeI m.profile = 0 then 0 else strutStress2 d m l2)))} MPa (at most 180)"
    | none => s!"{m.id} is not one straight tube")
def L_T_2_8_7_a : CheckEntry := sysEntry "T.2.8.7.a" "the foam is CONFOR CF45 or CF45M, or meets SFI 45.2" "head restraint foam"
  (fun d => (restraintOf d).foam ∈ [some .conforCF45, some .conforCF45M, some .sfi45_2]) (fun _ => False)
  fun d => match (restraintOf d).foam with
    | some .conforCF45 => "CONFOR CF45" | some .conforCF45M => "CONFOR CF45M" | some .sfi45_2 => "SFI 45.2" | _ => "not one of these, or not given"
def L_T_2_8_7_e : CheckEntry := evidenceEntry "T.2.8.7.e"
  "the padding has a thin, flexible cover with an inspection hole of about 20 mm, not in the front surface: evidence"

/-! ## V.3.1 suspension -/

/-- Static sag at the wheel (mm): the corner's sprung weight over the wheel rate, less the preload. -/
def sagMm (s : AxleSpring) : Rat :=
  (s.axleMassKg / 2 - s.unsprungPerCornerKg) * (981 / 100) / (s.rateNPerMm * s.motionRatio ^ 2) - s.preloadMm / s.motionRatio
/-- Usable travel at one corner: bump from ride height, and droop limited by the sag. -/
def usableTravel (s : AxleSpring) (t : WheelTravel) (static : Rat) : Rat := t.bump - static + min (sagMm s) (static - t.droop)

def isFrontWheel (p : WheelPosition) : Bool := p == .FL || p == .FR
/-- Each corner's position, with its axle's springs and travel where given. -/
def corners (d : Design) : List (Wheel × List (AxleSpring × WheelTravel)) := d.wheels.map fun w =>
  (w, ((sys d).springs.filter (·.front == isFrontWheel w.position)).flatMap fun s =>
    (d.wheelTravel.filter (·.id == w.position.toString)).map fun t => (s, t))
/-- All four wheels have springs and travel, and at each at least 50 mm is usable, with `static` its height in the layout. -/
def Travels (d : Design) : Prop :=
  (∀ p ∈ allWheels, ∃ w ∈ d.wheels, w.position = p) ∧
    ∀ c ∈ corners d, c.2 ≠ [] ∧ ∀ x ∈ c.2, 0 ≤ sagMm x.1 ∧ 50 ≤ usableTravel x.1 x.2 c.1.center.z
def TravelsShort (d : Design) : Prop := ∃ c ∈ corners d, ∃ x ∈ c.2, usableTravel x.1 x.2 c.1.center.z < 50
instance : DecidablePred Travels := fun d => by unfold Travels; infer_instance
instance : DecidablePred TravelsShort := fun d => by unfold TravelsShort; infer_instance

def L_V_3_1_1 : CheckEntry := sysEntry "V.3.1.1"
  ("calculated at each corner: bump travel from ride height, plus the lesser of the droop travel and the static sag, is at least " ++
   "50 mm. The sag is (axleMassWithDriverKg / 2 - unsprungPerCornerKg) x 9.81 / (springRateNPerMm x motionRatio²) - preloadMm / " ++
   "motionRatio; travel is from suspension.json and ride height from the layout's wheels. The dampers, masses and rates need evidence")
  "usable wheel travel" Travels TravelsShort
  fun d => "; ".intercalate ((corners d).flatMap fun c => if c.2.isEmpty then [s!"{c.1.position.toString} not given"] else c.2.map fun x =>
    s!"{c.1.position.toString} {fmt3 (usableTravel x.1 x.2 c.1.center.z)} mm (sag {fmt3 (sagMm x.1)})")
def L_V_3_1_3 : CheckEntry := declaredEntry "V.3.1.3"
  "the suspension mounting points are not declared hidden (mountingPointsVisible and coversRemovable both false)" "mounting points"
  fun d => (sys d).mountingPointsVisible = some false ∧ (sys d).coversRemovable = some false

/-! ## V.3.2 and V.3.3 steering -/

def L_V_3_2_1 : CheckEntry := declaredEntry "V.3.2.1" "the steering is not declared other than mechanical (actuation)" "steering"
  fun d => (steeringOf d).actuation = some .other
def L_V_3_2_2 : CheckEntry := declaredEntry "V.3.2.2" "the front wheels are not declared electrically steered" "steering"
  fun d => (steeringOf d).electric = some true
def L_V_3_2_3 : CheckEntry := declaredEntry "V.3.2.3" "the steering linkage is not declared other than rigid" "steering linkage"
  fun d => (steeringOf d).rigidLinkage = some false
def L_V_3_2_6 : CheckEntry := evidenceEntry "V.3.2.6" "the steering rack is mechanically attached to the Chassis per F.5.14: evidence"
def L_V_3_2_7 : CheckEntry := declaredEntry "V.3.2.7"
  "the joints from the Steering Wheel to the rack are not declared bonded or hidden (bondedJoints true, jointsVisible false)" "steering joints"
  fun d => (steeringOf d).bondedJoints = some true ∨ (steeringOf d).jointsVisible = some false
def L_V_3_2_9 : CheckEntry where
  id := "V.3.2.9"
  statement := "every rod end and spherical bearing of the listed steering links meets V.3.1.5; joints not listed need evidence"
  decide d := onRows (sphericals (linksFor d .steering)) fun e => propTri (Captured e.2) (NotCaptured e.2)
  explain d := rowFindings "steering links" (sphericals (linksFor d .steering)) fun e =>
    { subject := e.1, verdict := propTri (Captured e.2) (NotCaptured e.2), detail := mountingStr e.2.mounting }
def L_V_3_2_10 : CheckEntry := sysEntry "V.3.2.10"
  "the car has no rear wheel steering (rearWheelSteering false); otherwise its stops and 6° limit need evidence" "rear wheel steering"
  (fun d => (steeringOf d).rearWheelSteering = some false) (fun _ => False) fun d => yn (steeringOf d).rearWheelSteering
def L_V_3_3_2 : CheckEntry := declaredEntry "V.3.3.2" "the Steering Wheel is not declared without a quick disconnect" "quick disconnect"
  fun d => (steeringOf d).quickDisconnect = some false
def L_V_3_3_3 : CheckEntry := declaredEntry "V.3.3.3" "the quick disconnect is not declared unusable with gloves" "quick disconnect"
  fun d => (steeringOf d).gloves = some false
def L_V_3_3_4 : CheckEntry := declaredEntry "V.3.3.4"
  "the Steering Wheel's perimeter is not declared concave, broken, or other than near round or near oval" "steering wheel perimeter"
  fun d => (steeringOf d).rimShape = some .other ∨ (steeringOf d).concave = some true ∨ (steeringOf d).continuous = some false

/-! ## V.4 wheels and tyres -/

def L_V_4_1 : CheckEntry := sysEntry "V.4.1" "rimDiameterMm is at least 203.2" "wheels"
  (fun d => Given (wheelSpec d).rimDiameterMm fun x => 1016 / 5 ≤ x) (fun d => Given (wheelSpec d).rimDiameterMm fun x => ¬1016 / 5 ≤ x)
  fun d => s!"{optStr (wheelSpec d).rimDiameterMm} mm"
def L_V_4_2_1 : CheckEntry := sysEntry "V.4.2.1"
  "each wheel has two or more lug nuts (lugsPerWheel), so there is no single retaining nut; otherwise its retainer needs evidence" "wheel nuts"
  (fun d => Given (wheelSpec d).lugsPerWheel fun n => 2 ≤ n) (fun _ => False) fun d => s!"{optStr (wheelSpec d).lugsPerWheel} per wheel"
def L_V_4_2_2 : CheckEntry := sysEntry "V.4.2.2" "customLugBolts is false; modified or custom designs need evidence" "lug bolts"
  (fun d => (wheelSpec d).customLugBolts = some false) (fun _ => False) fun d => s!"custom: {yn (wheelSpec d).customLugBolts}"
def L_V_4_2_3 : CheckEntry := sysEntry "V.4.2.3" "the wheel nuts are steel (lugNutMaterial); aluminum ones need evidence of hard anodizing"
  "wheel nuts" (fun d => (wheelSpec d).nutMaterial = some .steel) (fun _ => False)
  fun d => if (wheelSpec d).nutMaterial = some .steel then "steel" else "not declared steel"
def ShallowTread : WetTyres → Prop
  | .set (some x) => x < 12 / 5
  | _ => False
instance : DecidablePred ShallowTread := fun w => by unfold ShallowTread; split <;> infer_instance
def L_V_4_3_2 : CheckEntry := sysEntry "V.4.3.2"
  "there is no wet set (tyres.wet is null), otherwise how its grooves were made needs evidence; a treadDepthMm below 2.4 fails" "wet tyres"
  (fun d => (tyresOf d).wet = some .noSet) (fun d => Given (tyresOf d).wet ShallowTread)
  fun d => match (tyresOf d).wet with
    | some .noSet => "none" | some (.set x) => s!"tread {optStr x} mm" | none => "not given"
def L_V_4_3_4 : CheckEntry := sysEntry "V.4.3.4" "pressureKPa is between the maker's pressureMinKPa and pressureMaxKPa" "tyre pressure"
  (fun d => Given (tyresOf d).pressureKPa fun p => (Given (tyresOf d).pressureMinKPa fun a => a ≤ p) ∧ Given (tyresOf d).pressureMaxKPa fun b => p ≤ b)
  (fun d => Given (tyresOf d).pressureKPa fun p => (Given (tyresOf d).pressureMinKPa fun a => p < a) ∨ Given (tyresOf d).pressureMaxKPa fun b => b < p)
  fun d => s!"{optStr (tyresOf d).pressureKPa} kPa, range {optStr (tyresOf d).pressureMinKPa} to {optStr (tyresOf d).pressureMaxKPa}"
def L_V_4_3_5 : CheckEntry := declaredEntry "V.4.3.5"
  "the tyres are not declared cut or modified, warmed, or treated with a traction enhancer" "tyres"
  fun d => (tyresOf d).modified = some true ∨ (tyresOf d).warmers = some true ∨ (tyresOf d).enhancers = some true

def driverChecks : List CheckEntry := [
  L_T_1_3_1, L_T_1_3_2, L_T_1_3_3, L_T_1_3_4, L_T_1_4_1, L_T_1_4_2, L_T_1_4_3,
  L_T_2_2_1, L_T_2_2_2, L_T_2_2_3, L_T_2_2_4, L_T_2_2_5, L_T_2_2_6, L_T_2_3_1, L_T_2_3_2, L_T_2_3_3, L_T_2_4_2, L_T_2_4_5, L_T_2_4_6,
  L_T_2_5_1, L_T_2_5_2, L_T_2_5_3, L_T_2_5_6, L_T_2_5_7, L_T_2_6_3, L_T_2_7_1, L_T_2_7_3, L_T_2_7_4,
  L_T_2_8_1, L_T_2_8_2, L_T_2_8_3, L_T_2_8_4, L_T_2_8_5, L_T_2_8_7_a, L_T_2_8_7_e,
  L_V_3_1_1, L_V_3_1_3, L_V_3_2_1, L_V_3_2_2, L_V_3_2_3, L_V_3_2_6, L_V_3_2_7, L_V_3_2_9, L_V_3_2_10, L_V_3_3_2, L_V_3_3_3, L_V_3_3_4,
  L_V_4_1, L_V_4_2_1, L_V_4_2_2, L_V_4_2_3, L_V_4_3_2, L_V_4_3_4, L_V_4_3_5]

/-- Every check `systems-check` runs. Each has a proof (`FsaeProofs/Verified.lean`, `systems_checks_verified`). -/
def systemsChecks : List CheckEntry := lineChecks ++ fastenerChecks ++ brakeSpecChecks ++ driverChecks

end Fsae
