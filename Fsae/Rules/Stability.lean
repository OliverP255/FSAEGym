import Fsae.Rules.SightLines
import Fsae.Rules.Jacking
import Fsae.Rules.GroundContact
import Fsae.Rules.Tilt

/-!
# Tilt test, Anti Intrusion Plate outline, fuel tank protection, field of vision

The mechanics of the tilt test are in `Fsae/Rules/Tilt.lean`. Here the car's data are put into its terms.
-/

namespace Fsae

def massOf (d : Design) : MassSpec := (sys d).mass

/-- The masses are for the car as tested: 95th percentile driver aboard and full fuel. -/
def MassReady (d : Design) : Prop :=
  (massOf d).driverAboard = some "95th" ∧ (massOf d).fuelFull = some true ∧ (massOf d).items ≠ []
instance : DecidablePred MassReady := fun d => by unfold MassReady; infer_instance

def totalKg (l : List MassItem) : Rat := (l.map (·.kg)).sum
def momentOn (l : List MassItem) (k : Coord) : Rat := (l.map fun i => i.kg * i.at_.on k).sum
def cgOf (l : List MassItem) : Vec3 :=
  let t := totalKg l
  ⟨momentOn l .x / t, momentOn l .y / t, momentOn l .z / t⟩

/-- From ride height down to the droop stop, and up to the bump stop. -/
def droopMm (d : Design) (w : Wheel) : Option Rat :=
  (d.wheelTravel.find? (·.id == w.position.toString)).map fun t => max 0 (w.center.z - t.droop)
def bumpMm (d : Design) (w : Wheel) : Option Rat :=
  (d.wheelTravel.find? (·.id == w.position.toString)).map fun t => max 0 (t.bump - w.center.z)

/-- One axle, seen along the car: `a` its downhill wheel, `u` its uphill one, `y` the CG's place, `load` its weight (N) and `s` the
sign of y on the downhill side. The roll centre at height `rc` moves a wheel sideways by `2 rc / track` for each mm of travel. -/
def tiltAxle (d : Design) (a u : Wheel) (sp : AxleSpring) (y load s : Rat) : Option Tilt.Axle := do
  let lo ← sp.rollCentreMinMm
  let hi ← sp.rollCentreMaxMm
  let track := s * (a.center.y - u.center.y)
  some { track, a := s * (a.center.y - y), load, unsprung := sp.unsprungPerCornerKg * (981 / 100),
         kw := sp.rateNPerMm * sp.motionRatio ^ 2, kb := ← sp.antiRollNPerMm, jLo := 2 * lo / track, jHi := 2 * hi / track,
         droopD := ← droopMm d a, bumpD := ← bumpMm d a, droopU := ← droopMm d u, bumpU := ← bumpMm d u }

/-- The car as the tilt sees it, tilted to the left or to the right. -/
def tiltCar (d : Design) (left : Bool) : Option Tilt.Car := do
  let a ← wheelAt d (if left then .FL else .FR)
  let b ← wheelAt d (if left then .RL else .RR)
  let u ← wheelAt d (if left then .FR else .FL)
  let v ← wheelAt d (if left then .RR else .RL)
  let kt ← (sys d).tyres.verticalNPerMm
  let kl ← (sys d).tyres.lateralNPerMm
  let sf ← (sys d).springs.find? (·.front)
  let sr ← (sys d).springs.find? (!·.front)
  let c := cgOf (massOf d).items
  let w := totalKg (massOf d).items * (981 / 100)
  let s : Rat := if left then 1 else -1
  let wf := (c.x - b.center.x) / (a.center.x - b.center.x)
  let front ← tiltAxle d a u sf c.y (w * wf) s
  let rear ← tiltAxle d b v sr c.y (w * (1 - wf)) s
  let pLo := (sys d).tyres.loadShiftMinMm.getD 0
  let pHi := (sys d).tyres.loadShiftMaxMm.getD (max a.width b.width / 2)
  let car : Tilt.Car := { front, rear, wf, h := c.z, kt, kl, pLo, pHi }
  if car.Good then some car else none

/-- For a car whose springs or tyres are not given: the distance across from the CG to the line that joins the downhill tyres' outer edges
(or the greatest load shift, if given), and the CG's height. -/
def tiltLine (d : Design) (left : Bool) : Option (Rat × Rat) := do
  let a ← wheelAt d (if left then .FL else .FR)
  let b ← wheelAt d (if left then .RL else .RR)
  let c := cgOf (massOf d).items
  let s : Rat := if left then 1 else -1
  let wf := (c.x - b.center.x) / (a.center.x - b.center.x)
  let m := s * (wf * a.center.y + (1 - wf) * b.center.y - c.y) + (sys d).tyres.loadShiftMaxMm.getD (max a.width b.width / 2)
  if 0 < wf ∧ wf < 1 ∧ 0 < m ∧ 0 < c.z then some (m, c.z) else none

/-- The weight passes outside that line at 60° even if nothing gives. -/
def RigidRolls (d : Design) (left : Bool) : Prop := tiltCar d left = none ∧ Given (tiltLine d left) fun t => t.1 ^ 2 ≤ 3 * t.2 ^ 2
instance (d : Design) (left : Bool) : Decidable (RigidRolls d left) := by unfold RigidRolls; infer_instance

def TiltOk (d : Design) : Prop := MassReady d ∧ ∀ left ∈ [true, false], Given (tiltCar d left) fun C => C.stands = true
def TiltRolls (d : Design) : Prop := MassReady d ∧ ∃ left ∈ [true, false], (Given (tiltCar d left) fun C => C.rolls = true) ∨ RigidRolls d left
instance : DecidablePred TiltOk := fun d => by unfold TiltOk; infer_instance
instance : DecidablePred TiltRolls := fun d => by unfold TiltRolls; infer_instance

/-- For the report only. -/
def tiltDetail (d : Design) (left : Bool) : String :=
  let side := if left then "to the left" else "to the right"
  let mm (x : Float) : String := fmt3 (((x * 1000).round.toInt64.toInt : Rat) / 1000)
  match tiltCar d left with
  | none => s!"{side}: needs four wheels with the CG between them, wheel travel (--suspension), tyres.verticalStiffnessNPerMm and " ++
      "lateralStiffnessNPerMm, and each axle's springs with rollCentreMinMm, rollCentreMaxMm and antiRollNPerMm" ++
      (if RigidRolls d left then "; whatever they are, at 60° the weight passes outside the tyres" else "")
  | some C => match C.best true (1 / 2) with
    | none => s!"{side}: the uphill tyres carry load at every lean up to 30°"
    | some (m, s, xf, xr) =>
      let place := if m > 0 then s!"{mm (2 * m)} mm inside the downhill tyres' contact line" else s!"{mm (-2 * m)} mm past the downhill tyres' contact line"
      s!"{side} at 60°: when the uphill tyres carry {mm (100 * xf)}% (front) and {mm (100 * xr)}% (rear) of their axles' load the body " ++
        s!"leans {mm (s.asin * 57.29577951308232)}° and the weight passes {place}"

def tiltEntry (id : String) : CheckEntry := sysEntry id
  ("calculated: with the 95th percentile driver and full fuel, tilted slowly to the left and to the right, the car comes to rest at every " ++
   "tilt from 0 to 60° with its weight still turning it back uphill. The weight and CG are from massProperties.items; the body leans on " ++
   "its springs, anti-roll bars, links (roll centres) and stops, and the tyres squash, give sideways and carry their load off centre as " ++
   "declared. It fails when at 60° the weight turns the car over at every lean up to 30°, or, with springs or tyres not given, when it passes outside " ++
   "the tyres' edges even if nothing gives. Where a value is given as a range, a yes holds " ++
   "for all of it and a no for all of it; without a load shift, the range is from the middle of the tyre to its edge. The masses and " ++
   "stiffnesses need evidence from weighing and tests") "tilt at 60°"
  TiltOk TiltRolls fun d =>
    if MassReady d then
      let c := cgOf (massOf d).items
      s!"{fmt3 (totalKg (massOf d).items)} kg, CG {vecStr c}; {tiltDetail d true}; {tiltDetail d false}"
    else "massProperties not given with driverAboard 95th, fuelFull true and items"

def L_V_1_3_1 : CheckEntry := tiltEntry "V.1.3.1"
def L_IN_11_2_2 : CheckEntry := tiltEntry "IN.11.2.2"

/-! ## F.8.2.2.a outline of a welded Anti Intrusion Plate -/

/-- Every end of the Front Bulkhead tubes' centrelines is within the plate's box in front view, to `onTol`. -/
def PlateCovers (d : Design) (p : Part) : Prop := ∀ i ∈ bulkheadNodes d,
  p.min.y - onTol ≤ (d.pos i).y ∧ (d.pos i).y ≤ p.max.y + onTol ∧ p.min.z - onTol ≤ (d.pos i).z ∧ (d.pos i).z ≤ p.max.z + onTol
instance (d : Design) (p : Part) : Decidable (PlateCovers d p) := by unfold PlateCovers; infer_instance

/-- A welded plate on a Front Bulkhead of straight tubes: the case this check decides. -/
def WeldedPlate (d : Design) : Prop := (sys d).attenuator.plateFixing = some .welded ∧ bulkheadNodes d ≠ [] ∧ bulkheadBent d = false ∧
  partsWith d .antiIntrusionPlate ≠ []
instance : DecidablePred WeldedPlate := fun d => by unfold WeldedPlate; infer_instance

def boxYZ (p : Part) : String := s!"y {fmt3 p.min.y}..{fmt3 p.max.y}, z {fmt3 p.min.z}..{fmt3 p.max.z}"

def L_F_8_2_2_a : CheckEntry := sysEntry "F.8.2.2.a"
  ("the Anti Intrusion Plate is welded (plateAttachment) and its box reaches, in front view, at least the centreline of every Front " ++
   "Bulkhead tube on all sides; a box that stops short fails. Another attachment, or a bent bulkhead tube, is undetermined; that " ++
   "the plate fills its box needs evidence") "Anti Intrusion Plate"
  (fun d => WeldedPlate d ∧ ∃ p ∈ partsWith d .antiIntrusionPlate, PlateCovers d p)
  (fun d => WeldedPlate d ∧ ∀ p ∈ partsWith d .antiIntrusionPlate, ¬PlateCovers d p)
  fun d =>
    if WeldedPlate d then
      let is := bulkheadNodes d
      s!"plate {"; ".intercalate ((partsWith d .antiIntrusionPlate).map boxYZ)}; tube centrelines y {fmt3 (lmin (ysOf d is))}..{fmt3 (lmax (ysOf d is))}, " ++
        s!"z {fmt3 (lmin (zsOf d is))}..{fmt3 (lmax (zsOf d is))}"
    else "needs a plate declared welded, its box, and a Front Bulkhead of straight tubes"

/-! ## F.9.2 fuel tanks shielded from side and rear impact -/

/-- In side view behind the side impact tubes: inside the bay, and no higher than the upper tubes' top. -/
def SideShielded (d : Design) (p : Part) : Prop := Given (sis? d) fun s => inBay s p = true ∧ p.max.z ≤ s.topMin
/-- The whole Main Hoop is behind the tank. -/
def RearShielded (d : Design) (p : Part) : Prop :=
  d.withRole .mainHoop ≠ [] ∧ ∀ m ∈ d.withRole .mainHoop, ∀ b ∈ tubeBoxes d m, b.hi.x ≤ p.min.x

def structureBoxes (d : Design) : List Box := (d.members.filter (·.isStructural)).flatMap (tubeBoxes d)
/-- The tank reaches past every structural tube, to one side or to the rear. -/
def TankExposed (d : Design) (p : Part) : Prop := structureBoxes d ≠ [] ∧
  ((∀ b ∈ structureBoxes d, b.hi.y < p.max.y) ∨ (∀ b ∈ structureBoxes d, p.min.y < b.lo.y) ∨ ∀ b ∈ structureBoxes d, p.min.x < b.lo.x)
instance (d : Design) (p : Part) : Decidable (SideShielded d p) := by unfold SideShielded; infer_instance
instance (d : Design) (p : Part) : Decidable (RearShielded d p) := by unfold RearShielded; infer_instance
instance (d : Design) (p : Part) : Decidable (TankExposed d p) := by unfold TankExposed; infer_instance

def L_F_9_2 : CheckEntry := sysEntry "F.9.2"
  ("every fuel tank box is shielded from the side by the Side Impact Structure (inside its bay, no higher than the upper tubes' top) and " ++
   "from the rear by the Main Hoop and the structure behind it (wholly ahead of the Main Hoop's tubes). A tank that reaches past " ++
   "every structural tube to one side or to the rear fails; anything else is undetermined. The shield's strength needs evidence") "fuel tank"
  (fun d => fuelOf d .tank ≠ [] ∧ ∀ p ∈ fuelOf d .tank, SideShielded d p ∧ RearShielded d p)
  (fun d => ∃ p ∈ fuelOf d .tank, TankExposed d p)
  fun d => if (fuelOf d .tank).isEmpty then "no fuel tank box" else "; ".intercalate ((fuelOf d .tank).map fun p =>
    s!"{p.name}: " ++ (if SideShielded d p then "side shielded" else "side not shown shielded") ++
      (if RearShielded d p then ", ahead of the Main Hoop" else ", not wholly ahead of the Main Hoop") ++
      (if TankExposed d p then ", reaches past the structure" else ""))

/-! ## V.2.2 visibility -/

def L_V_2_2_a : CheckEntry := evidenceEntry "V.2.2.a" "the driver sees enough to the front and sides: evidence"
def L_V_2_2_b : CheckEntry := evidenceEntry "V.2.2.b" "the seated driver's field of vision reaches 100° to each side: evidence"
def L_V_2_2_c : CheckEntry := evidenceEntry "V.2.2.c" "mirrors, if the field of vision needs them, stay adjusted: evidence"

def stabilityChecks : List CheckEntry := [L_V_1_3_1, L_V_1_4_3, L_IN_11_2_2, L_F_8_2_2_a, L_F_9_2, L_V_2_2_a, L_V_2_2_b, L_V_2_2_c]

end Fsae
