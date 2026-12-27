import Fsae.Rules.SightLines
import Fsae.Rules.Jacking

/-!
# Tilt test, Anti Intrusion Plate outline, fuel tank protection, field of vision

At a tilt of 60° the resultant of the car's weight through the CG leaves the ground, seen along the car, `h * tan 60°`
towards the downhill side of the CG, with `h` the CG's height. The car stands while that is short of the line joining the two
downhill contact centres. `tan 60° = √3`, so with `m` the distance to the line the test is `0 < m` and `3 h² < m²`.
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

/-- One tilt direction. `m`: from the CG across to the line of the downhill contact centres. `h`: the CG's height.
`lean`: the sine of the body's roll with the uphill wheels at full droop. -/
structure TiltCase where
  m : Rat
  h : Rat
  lean : Option Rat

/-- From ride height down to the droop stop. -/
def droopMm (d : Design) (w : Wheel) : Option Rat :=
  (d.wheelTravel.find? (·.id == w.position.toString)).map fun t => max 0 (w.center.z - t.droop)

def tiltCase (d : Design) (left : Bool) : Option TiltCase := do
  let a ← wheelAt d (if left then .FL else .FR)
  let b ← wheelAt d (if left then .RL else .RR)
  let u ← wheelAt d (if left then .FR else .FL)
  let v ← wheelAt d (if left then .RR else .RL)
  let c := cgOf (massOf d).items
  let s : Rat := if left then 1 else -1
  let tf := s * (a.center.y - u.center.y)
  let tr := s * (b.center.y - v.center.y)
  if b.center.x < a.center.x ∧ b.center.x ≤ c.x ∧ c.x ≤ a.center.x ∧ 0 ≤ c.z ∧ 0 < tf ∧ 0 < tr then
    let y := a.center.y + (b.center.y - a.center.y) / (b.center.x - a.center.x) * (c.x - a.center.x)
    let lean := match droopMm d u, droopMm d v with
      | some p, some q => some (max (p / tf) (q / tr))
      | _, _ => none
    some ⟨s * (y - c.y), c.z, lean⟩
  else none

/-- `√3 h < m`, for `h ≥ 0`. -/
def Inside (m h : Rat) : Prop := 0 < m ∧ 3 * h ^ 2 < m ^ 2
instance (m h : Rat) : Decidable (Inside m h) := by unfold Inside; infer_instance

/-- Bounds for the CG after the body rolls about the downhill contact line by an angle of sine `s`:
`1 - s²` is at most the cosine, and 1 is at least it. -/
def leanM (t : TiltCase) (s : Rat) : Rat := t.m * (1 - s ^ 2) - t.h * s
def leanH (t : TiltCase) (s : Rat) : Rat := t.h + t.m * s

def TiltOk (d : Design) : Prop := MassReady d ∧ ∀ left ∈ [true, false], Given (tiltCase d left) fun t =>
  Inside t.m t.h ∧ Given t.lean fun s => 0 ≤ s ∧ s ≤ 1 ∧ Inside (leanM t s) (leanH t s)
def TiltRolls (d : Design) : Prop := MassReady d ∧ ∃ left ∈ [true, false], Given (tiltCase d left) fun t => ¬Inside t.m t.h
instance : DecidablePred TiltOk := fun d => by unfold TiltOk; infer_instance
instance : DecidablePred TiltRolls := fun d => by unfold TiltRolls; infer_instance

/-- √3, for the report only. -/
def root3 : Rat := 173205 / 100000
def tiltDetail (d : Design) (left : Bool) : String :=
  let side := if left then "to the left" else "to the right"
  match tiltCase d left with
  | none => s!"{side}: needs four wheels, a track at each axle and the CG between the axles"
  | some t =>
    let rigid := s!"{side}: {fmt3 t.m} mm from the CG to the downhill contact line, needs over about {fmt3 (root3 * t.h)}"
    match t.lean with
    | none => s!"{rigid} as a rigid body; droop travel not given (--suspension)"
    | some s => s!"{rigid} as a rigid body; at full droop {fmt3 (leanM t s)} mm, needs over about {fmt3 (root3 * leanH t s)}"

def tiltEntry (id : String) : CheckEntry := sysEntry id
  ("calculated: tilted 60° to the left and to the right, with the 95th percentile driver and full fuel, the resultant of the weight " ++
   "through the CG of massProperties.items passes inside the line that joins the two downhill tyres' contact centres (wheel centres, " ++
   "at the ground), both as a rigid body and with the body rolled about that line until the uphill wheels are at full droop " ++
   "(suspension.json). It fails when the rigid body already rolls over, and is undetermined between the two. Tyre width, which " ++
   "helps, and tyre deflection and lift from the links' angles are not modelled; masses need evidence from weighing") "tilt at 60°"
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

def stabilityChecks : List CheckEntry := [L_V_1_3_1, L_IN_11_2_2, L_F_8_2_2_a, L_F_9_2, L_V_2_2_a, L_V_2_2_b, L_V_2_2_c]

end Fsae
