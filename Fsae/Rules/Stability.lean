import Fsae.Rules.SightLines
import Fsae.Rules.Jacking
import Fsae.Rules.GroundContact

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

/-- How far the car can move from its ride height pose by the time the uphill tyres carry nothing, at any tilt up to 60°.
Each number is an upper bound, except `track` and `sprung`, which are lower bounds. -/
structure TiltBounds where
  /-- Sine of the body's roll with both uphill wheels at full droop and their tyres back to their free shape. -/
  lean : Rat
  /-- Rise of the body on its downhill side (mm): lift from the links' angles, and load taken off that side. -/
  rise : Rat
  /-- Sink of the body on its downhill side (mm): all of the bump travel, and the whole axle's load on one tyre. -/
  sink : Rat
  /-- The smaller track (mm): a sink of `d` leans the body by `d / track` more. -/
  track : Rat
  /-- The least part of the mass that sinks with the body. -/
  sprung : Rat
  /-- Movement of the CG towards the downhill contact line (mm): the tyres' lateral deflection, and roll about a roll centre
  below the ground. -/
  shift : Rat

/-- One tilt direction. `m`: from the CG across to the line of the downhill contact centres. `h`: the CG's height. -/
structure TiltCase where
  m : Rat
  h : Rat
  bounds : Option TiltBounds

/-- From ride height down to the droop stop, and up to the bump stop. -/
def droopMm (d : Design) (w : Wheel) : Option Rat :=
  (d.wheelTravel.find? (·.id == w.position.toString)).map fun t => max 0 (w.center.z - t.droop)
def bumpMm (d : Design) (w : Wheel) : Option Rat :=
  (d.wheelTravel.find? (·.id == w.position.toString)).map fun t => max 0 (t.bump - w.center.z)

/-- Just above `√3 / 2 = sin 60°`. -/
def sin60Up : Rat := 8661 / 10000

/-- One axle's `(lean, rise, sink)`. `load`: the axle's weight (N). `up`: the part of it on the uphill wheel on level ground.
`droopUp`, `droopDown`, `bumpDown`: travels (mm). `kw`, `kt`: wheel rate and tyre stiffness (N/mm). `rc`: the highest roll centre.
The link of a wheel whose force line rises to `rc` at the car's middle carries `2 rc / track` of the lateral force vertically. -/
def axleBounds (load up track droopUp droopDown bumpDown kw kt rc : Rat) : Rat × Rat × Rat :=
  let off := load * max 0 (1 / 2 - up)
  ((droopUp + load * up / kt) / track,
   min droopDown ((sin60Up * load * (2 * max 0 rc / track) + off) / kw) + off / kt,
   bumpDown + load / kt)

/-- `front`: the part of the weight on the front axle. `mf`, `mr`: across from the CG to each axle's downhill contact centre. -/
def tiltBounds (d : Design) (a b u v : Wheel) (front mf mr tf tr : Rat) : Option TiltBounds := do
  let kt ← (sys d).tyres.verticalNPerMm
  let kl ← (sys d).tyres.lateralNPerMm
  let sf ← (sys d).springs.find? (·.front)
  let sr ← (sys d).springs.find? (!·.front)
  let loF ← sf.rollCentreMinMm
  let hiF ← sf.rollCentreMaxMm
  let loR ← sr.rollCentreMinMm
  let hiR ← sr.rollCentreMaxMm
  let kg := totalKg (massOf d).items
  let w := kg * (981 / 100)
  let F := axleBounds (w * front) (mf / tf) tf (← droopMm d u) (← droopMm d a) (← bumpMm d a) (sf.rateNPerMm * sf.motionRatio ^ 2) kt hiF
  let R := axleBounds (w * (1 - front)) (mr / tr) tr (← droopMm d v) (← droopMm d b) (← bumpMm d b) (sr.rateNPerMm * sr.motionRatio ^ 2) kt hiR
  let lean := max F.1 R.1
  let sink := max F.2.2 R.2.2
  let track := min tf tr
  some { lean, rise := max F.2.1 R.2.1, sink, track,
         sprung := max 0 (1 - 2 * (sf.unsprungPerCornerKg + sr.unsprungPerCornerKg) / kg),
         shift := sin60Up * w * (front ^ 2 + (1 - front) ^ 2) / kl + max 0 (-(min loF loR)) * (lean + sink / track) }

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
    let front := (c.x - b.center.x) / (a.center.x - b.center.x)
    let y := a.center.y + (b.center.y - a.center.y) / (b.center.x - a.center.x) * (c.x - a.center.x)
    some ⟨s * (y - c.y), c.z, tiltBounds d a b u v front (s * (a.center.y - c.y)) (s * (b.center.y - c.y)) tf tr⟩
  else none

/-- `√3 h < m`, for `h ≥ 0`. -/
def Inside (m h : Rat) : Prop := 0 < m ∧ 3 * h ^ 2 < m ^ 2
instance (m h : Rat) : Decidable (Inside m h) := by unfold Inside; infer_instance

/-- The CG after the body rolls about the downhill contact line by an angle of sine `s` and then rises by `r`: a lower bound of
its distance from the line and an upper bound of its height. `1 - s²` is at most the cosine, and 1 is at least it. -/
def leanM (t : TiltCase) (e s : Rat) : Rat := t.m * (1 - s ^ 2) - t.h * s - e
def leanH (t : TiltCase) (s r : Rat) : Rat := t.h + t.m * s + r

/-- The CG stands inside the line at a tilt of 0 and of 60°, so at every tilt between. -/
def CornerOk (t : TiltCase) (e s r : Rat) : Prop :=
  0 < leanM t e s ∧ (leanH t s r ≤ 0 ∨ Inside (leanM t e s) (leanH t s r))
instance (t : TiltCase) (e s r : Rat) : Decidable (CornerOk t e s r) := by unfold CornerOk; infer_instance

/-- The two worst poses: greatest lean and rise, and greatest sink with the lean it adds. `BoundsOk_sound` proves that no other
pose within the bounds is worse. -/
def BoundsOk (t : TiltCase) (b : TiltBounds) : Prop :=
  0 ≤ b.lean ∧ 0 ≤ b.rise ∧ 0 ≤ b.sink ∧ 0 < b.track ∧ 0 ≤ b.sprung ∧ 0 ≤ b.shift ∧ b.lean + b.sink / b.track ≤ 1 ∧
    CornerOk t b.shift b.lean b.rise ∧ CornerOk t b.shift (b.lean + b.sink / b.track) (-(b.sprung * b.sink))
instance (t : TiltCase) (b : TiltBounds) : Decidable (BoundsOk t b) := by unfold BoundsOk; infer_instance

def TiltOk (d : Design) : Prop := MassReady d ∧ ∀ left ∈ [true, false], Given (tiltCase d left) fun t =>
  Inside t.m t.h ∧ Given t.bounds (BoundsOk t)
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
    match t.bounds with
    | none => s!"{rigid} as a rigid body; for its movement, needs wheel travel (--suspension), tyres.verticalStiffnessNPerMm and " ++
        "lateralStiffnessNPerMm, and each axle's springs with rollCentreMinMm and rollCentreMaxMm"
    | some b => s!"{rigid} as a rigid body; at the most movement {fmt3 (leanM t b.shift b.lean)} mm, needs over about " ++
        s!"{fmt3 (root3 * leanH t b.lean b.rise)} (lean {fmt3 (b.lean * b.track)} mm across the track, rise {fmt3 b.rise}, tyre shift {fmt3 b.shift})"

def tiltEntry (id : String) : CheckEntry := sysEntry id
  ("calculated: with the 95th percentile driver and full fuel, at every tilt from 0 to 60° to the left and to the right, the " ++
   "resultant of the weight through the CG of massProperties.items passes inside the line that joins the two downhill tyres' " ++
   "contact centres (wheel centres, at the ground), in every pose the car can have as its uphill tyres come off the ground: " ++
   "uphill wheels up to full droop and tyres back to their free shape, the downhill side risen by the links' lift or sunk to the " ++
   "bump stop, and the downhill tyres deflected sideways. It fails when the car rolls over even as a rigid body, and is " ++
   "undetermined between the two, or without the tyres' stiffness, the springs, the roll centres and the wheel travel. Tyre " ++
   "width, which helps, is not counted; the masses and stiffnesses need evidence from weighing and tests") "tilt at 60°"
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
