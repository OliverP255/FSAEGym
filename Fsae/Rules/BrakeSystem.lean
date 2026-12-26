import Fsae.Rules.Fasteners

/-!
# Brake specification (`systems.json`, `brakes`)

T.3.1.2.c is a calculation: at the friction limit of all four tyres, the torque each axle's calipers give at the
declared pedal force is at least the torque that locks its wheels. π cancels in the hydraulic ratio.
-/

namespace Fsae

def brakeEntry (id stmt what : String) (P Q : Design → BrakeSpec → Prop) [∀ d b, Decidable (P d b)] [∀ d b, Decidable (Q d b)]
    (detail : Design → BrakeSpec → String) : CheckEntry where
  id := id
  statement := stmt
  decide d := match (sys d).brakes with
    | some b => propTri (P d b) (Q d b)
    | none => .unknown
  explain d := match (sys d).brakes with
    | some b => [{ subject := what, verdict := propTri (P d b) (Q d b), detail := detail d b }]
    | none => [{ subject := what, verdict := .unknown, detail := "no brakes section" }]

def allWheels : List WheelPosition := [.FL, .FR, .RL, .RR]
def circuitIds (b : BrakeSpec) : String := "; ".intercalate (b.circuits.map fun c =>
  s!"{c.id}: {", ".intercalate (c.wheels.map fun w => reprStr w |>.replace "Fsae.WheelPosition." "")}")

/-- Every wheel is on some circuit. -/
def ActsOnAll (b : BrakeSpec) : Prop := ∀ w ∈ allWheels, ∃ c ∈ b.circuits, w ∈ c.wheels
instance (b : BrakeSpec) : Decidable (ActsOnAll b) := by unfold ActsOnAll; infer_instance

def L_T_3_1_1 : CheckEntry := brakeEntry "T.3.1.1" "the brakes section lists at least one hydraulic circuit" "Brake System"
  (fun _ b => b.circuits ≠ []) (fun _ b => b.circuits = []) fun _ b => circuitIds b
def L_T_3_1_2_a : CheckEntry := brakeEntry "T.3.1.2.a" "each of the four wheels is on a listed circuit" "Brake System"
  (fun _ b => ActsOnAll b) (fun _ b => ¬ActsOnAll b) fun _ b => circuitIds b
def L_T_3_1_2_b : CheckEntry := brakeEntry "T.3.1.2.b" "the brakes are operated by one pedal (operatedBy is singlePedal)" "control"
  (fun _ b => b.operatedBy = .singlePedal) (fun _ _ => False)
  fun _ b => if b.operatedBy = .singlePedal then "one pedal" else "not declared as one pedal"

/-! ## T.3.1.2.c locking -/

/-- Force of one circuit's master cylinder (N) at the pedal force `F`. -/
def pushForce (b : BrakeSpec) (F : Rat) (c : HydraulicCircuit) : Rat := F * (b.pedal.padToPivotMm / b.pedal.pushrodToPivotMm) * c.balanceShare
/-- Torque (N mm) of one caliper on this circuit. -/
def caliperTorque (b : BrakeSpec) (F : Rat) (c : HydraulicCircuit) : Rat :=
  pushForce b F c * (b.pistonDiameterMm / c.boreMm) ^ 2 * b.pistonsPerPad * b.padsPerCaliper * b.padFriction * b.effectiveRadiusMm
def wheelTorque (b : BrakeSpec) (F : Rat) (w : WheelPosition) : Rat :=
  (b.circuits.filter fun c => c.wheels.contains w).foldl (fun s c => s + caliperTorque b F c) 0
/-- Load (N) on one wheel with all four tyres at the friction limit: static share, and transfer mu h / L to the front. -/
def lockLoad (b : BrakeSpec) (w : WheelPosition) : Rat :=
  let t := b.tyreFriction * b.cgHeightMm / b.wheelbaseMm
  b.massKg * (981 / 100) * (if w = .FL ∨ w = .FR then 1 - b.rearWeightFraction + t else b.rearWeightFraction - t) / 2
def lockTorque (b : BrakeSpec) (w : WheelPosition) : Rat := b.tyreFriction * lockLoad b w * b.tyreRadiusMm

def Within (e x : Rat) : Prop := -e ≤ x ∧ x ≤ e
instance (e x : Rat) : Decidable (Within e x) := by unfold Within; infer_instance

/-- The brake data agree with the layout: each tyre's radius, and the wheelbase on each side, within 1 mm. -/
def AgreesWithLayout (d : Design) (b : BrakeSpec) : Prop :=
  (d.wheels ≠ [] ∧ ∀ w ∈ d.wheels, Within 1 (w.radius - b.tyreRadiusMm)) ∧
    ∀ v ∈ d.wheels, ∀ w ∈ d.wheels, (v.position = .FL ∧ w.position = .RL) ∨ (v.position = .FR ∧ w.position = .RR) →
      Within 1 (v.center.x - w.center.x - b.wheelbaseMm)

instance (d : Design) (b : BrakeSpec) : Decidable (AgreesWithLayout d b) := by unfold AgreesWithLayout; infer_instance

/-- Every wheel's brake torque reaches its locking torque, at a pedal force no more than the 2000 N of T.3.2.2. -/
def Locks (b : BrakeSpec) : Prop :=
  b.pedal.driverForceN ≤ 2000 ∧ ∀ w ∈ allWheels, 0 < lockLoad b w ∧ lockTorque b w ≤ wheelTorque b b.pedal.driverForceN w
instance (b : BrakeSpec) : Decidable (Locks b) := by unfold Locks; infer_instance

def torqueStr (b : BrakeSpec) : String := "; ".intercalate (([("front", .FL), ("rear", .RL)] : List (String × WheelPosition)).map fun x =>
  s!"{x.1} wheel: brake {fmt3 (wheelTorque b b.pedal.driverForceN x.2 / 1000)} N m, locks at {fmt3 (lockTorque b x.2 / 1000)} N m")

def L_T_3_1_2_c : CheckEntry := brakeEntry "T.3.1.2.c"
  ("calculated: with pedal.driverForceN (at most 2000 N) on the pedal, each wheel's caliper torque is at least the torque " ++
   "that locks it when all four tyres are at frictionCoefficient, the load shifted forward by friction x cgHeightMm / " ++
   "wheelbaseMm; tyre radius and wheelbase agree with the layout within 1 mm, otherwise undetermined. The declared mass, " ++
   "friction and force, and the brake test, need evidence") "locking"
  (fun d b => AgreesWithLayout d b ∧ Locks b) (fun d b => AgreesWithLayout d b ∧ ¬Locks b)
  fun d b => torqueStr b ++ (if AgreesWithLayout d b then "" else "; tyre radius or wheelbase differs from the layout")

/-! ## T.3.1.3 and T.3.1.4 circuits -/

def inLayout (d : Design) (r : PartRole) (n : String) : Prop := ∃ p ∈ d.parts, p.name = n ∧ p.role = r
instance (d : Design) (r : PartRole) (n : String) : Decidable (inLayout d r n) := by unfold inLayout; infer_instance

/-- Without any one circuit, at least two wheels are still braked. -/
def SurvivesLoss (b : BrakeSpec) : Prop :=
  ∀ c ∈ b.circuits, 2 ≤ (allWheels.filter fun w => b.circuits.any fun e => e.id != c.id && e.wheels.contains w).length
instance (b : BrakeSpec) : Decidable (SurvivesLoss b) := by unfold SurvivesLoss; infer_instance

def Independent (b : BrakeSpec) : Prop :=
  (b.circuits.length = 2 ∧ (b.circuits.map (·.masterCylinder)).Nodup) ∧ SurvivesLoss b
instance (b : BrakeSpec) : Decidable (Independent b) := by unfold Independent; infer_instance

def OwnReservoirs (b : BrakeSpec) : Prop := b.circuits ≠ [] ∧ (b.circuits.map (·.reservoir)).Nodup
instance (b : BrakeSpec) : Decidable (OwnReservoirs b) := by unfold OwnReservoirs; infer_instance

def L_T_3_1_3 : CheckEntry := brakeEntry "T.3.1.3"
  ("there are two circuits, their masterCylinder names are different boxes tagged brakeMasterCylinder, and without either " ++
   "circuit at least two wheels are still braked") "circuits"
  (fun d b => Independent b ∧ ∀ c ∈ b.circuits, inLayout d .brakeMasterCylinder c.masterCylinder) (fun _ b => ¬Independent b)
  fun _ b => circuitIds b ++ "; " ++ ", ".intercalate (b.circuits.map (·.masterCylinder))
def L_T_3_1_4 : CheckEntry := brakeEntry "T.3.1.4"
  ("the circuits' reservoir names are different boxes tagged brakeReservoir; a shared reservoir is undetermined, as an OEM " ++
   "style reservoir may serve both") "reservoirs"
  (fun d b => OwnReservoirs b ∧ ∀ c ∈ b.circuits, inLayout d .brakeReservoir c.reservoir) (fun _ _ => False)
  fun _ b => ", ".intercalate (b.circuits.map (·.reservoir))
def L_T_3_1_6 : CheckEntry := brakeEntry "T.3.1.6" "brakeByWire is not declared true; that the pedal acts hydraulically throughout needs evidence" "Brake System"
  (fun _ _ => False) (fun _ b => b.byWire = some true) fun _ b => if b.byWire = some true then "declared brake by wire" else "not declared brake by wire"

/-! ## T.3.2 pedal -/

def PedalMade (p : BrakePedal) : Prop :=
  (p.construction = .fabricated ∧ (p.material = .steel ∨ p.material = .aluminum)) ∨
    (p.construction = .machined ∧ (p.material = .steel ∨ p.material = .aluminum ∨ p.material = .titanium))
def PedalNotMade (p : BrakePedal) : Prop := p.construction = .cast ∨ (p.construction = .fabricated ∧ p.material = .titanium)
instance (p : BrakePedal) : Decidable (PedalMade p) := by unfold PedalMade; infer_instance
instance (p : BrakePedal) : Decidable (PedalNotMade p) := by unfold PedalNotMade; infer_instance

/-- Bending stress (MPa) of the pedal at the pushrod with 2000 N on the pad: plates of a rectangular section. -/
def pedalStress (p : BrakePedal) : Rat :=
  2000 * (p.padToPivotMm - p.pushrodToPivotMm) * 6 / (p.plates * p.plateThicknessMm * p.plateDepthMm ^ 2)
/-- The declared yield, or the 180 MPa of welded steel (F.3.4.1). -/
def pedalYield (p : BrakePedal) : Option Rat :=
  match p.yieldMPa with
  | some y => some y
  | none => if p.material = .steel then some 180 else none
/-- Pressure (MPa) in a circuit with 2000 N on the pad, π taken as `pi`. -/
def pressureAt (b : BrakeSpec) (pi : Rat) (c : HydraulicCircuit) : Rat := pushForce b 2000 c * 4 / (pi * c.boreMm ^ 2)
def burst (b : BrakeSpec) : Rat := min b.lineBurstMPa b.hoseBurstMPa

/-- The pedal stays below yield in bending and every circuit's pressure (π ≥ 3.14) below the lines' burst pressure. -/
def Holds2000 (b : BrakeSpec) : Prop :=
  (∃ y ∈ pedalYield b.pedal, pedalStress b.pedal ≤ y) ∧ ∀ c ∈ b.circuits, pressureAt b (157 / 50) c < burst b
/-- Some line bursts even with π ≤ 3.15. -/
def Bursts2000 (b : BrakeSpec) : Prop := ∃ c ∈ b.circuits, burst b < pressureAt b (63 / 20) c
instance (b : BrakeSpec) : Decidable (Holds2000 b) :=
  match h : pedalYield b.pedal with
  | some y => decidable_of_iff (pedalStress b.pedal ≤ y ∧ ∀ c ∈ b.circuits, pressureAt b (157 / 50) c < burst b) (by simp [Holds2000, h])
  | none => .isFalse (by simp [Holds2000, h])
instance (b : BrakeSpec) : Decidable (Bursts2000 b) := by unfold Bursts2000; infer_instance

def L_T_3_2_1 : CheckEntry := brakeEntry "T.3.2.1"
  "the pedal is fabricated from steel or aluminum, or machined from steel, aluminum or titanium" "brake pedal"
  (fun _ b => PedalMade b.pedal) (fun _ b => PedalNotMade b.pedal)
  fun _ b => if PedalMade b.pedal then "accepted material and construction" else "material and construction not accepted"
def L_T_3_2_2 : CheckEntry := brakeEntry "T.3.2.2"
  ("calculated with 2000 N on the pad: the pedal's bending stress at the pushrod (plates of plateThicknessMm x " ++
   "plateDepthMm, pivot at one end) is at most yieldMPa, or 180 MPa for steel when that is not given (F.3.4.1, welded), " ++
   "and each circuit's pressure is below lineBurstMPa and hoseBurstMPa. It fails if a line bursts. The pivot, balance bar, " ++
   "master cylinders, pedal box, mounting and adjustment need evidence") "2000 N on the pedal"
  (fun _ b => Holds2000 b) (fun _ b => Bursts2000 b)
  fun _ b => s!"pedal {fmt3 (pedalStress b.pedal)} MPa (yield {optStr (pedalYield b.pedal)}); " ++
    ", ".intercalate (b.circuits.map fun c => s!"{c.id} {fmt3 (pressureAt b (157 / 50) c)} MPa") ++ s!" (burst {fmt3 (burst b)})"
def L_T_3_2_3 : CheckEntry := evidenceEntry "T.3.2.3" "failure of parts that carry no load does not interfere with the pedal or brakes: evidence"
def L_T_3_3_1 : CheckEntry := evidenceEntry "T.3.3.1"
  "a Brake Over Travel Switch that more than the usual pedal travel operates: evidence (its type, reset and circuit are in layout-check)"

/-! ## T.3.4 light -/

def LightRed (l : BrakeLight) : Prop := l.colour = .red ∧ l.background = .black
/-- Shape and at least 15 cm², no more than the light's outline has. -/
def LightBig (l : BrakeLight) : Prop :=
  (l.shape = .rectangular ∨ l.shape = .triangular ∨ l.shape = .round) ∧ 15 ≤ l.shiningAreaCm2 ∧
    l.shiningAreaCm2 ≤ (if l.shape = .triangular then 1 / 2 else 1) * l.widthMm * l.heightMm / 100
def LedsClose (l : BrakeLight) : Prop := l.diffuser = some true ∨ ∃ s ∈ l.ledSpacingMm, s ≤ 20
def LedsFar (l : BrakeLight) : Prop := l.diffuser = some false ∧ ∃ s ∈ l.ledSpacingMm, 20 < s
def LineLong (l : BrakeLight) : Prop := ∃ n ∈ l.ledRows, 2 ≤ n ∨ 150 ≤ l.widthMm
def LineShort (l : BrakeLight) : Prop := l.ledRows = some 1 ∧ l.widthMm < 150
instance (l : BrakeLight) : Decidable (LightRed l) := by unfold LightRed; infer_instance
instance (l : BrakeLight) : Decidable (LightBig l) := by unfold LightBig; infer_instance
instance (l : BrakeLight) : Decidable (LedsClose l) :=
  match h : l.ledSpacingMm with
  | some s => decidable_of_iff (l.diffuser = some true ∨ s ≤ 20) (by simp [LedsClose, h])
  | none => decidable_of_iff (l.diffuser = some true) (by simp [LedsClose, h])
instance (l : BrakeLight) : Decidable (LedsFar l) :=
  match h : l.ledSpacingMm with
  | some s => decidable_of_iff (l.diffuser = some false ∧ 20 < s) (by simp [LedsFar, h])
  | none => .isFalse (by simp [LedsFar, h])
instance (l : BrakeLight) : Decidable (LineLong l) :=
  match h : l.ledRows with
  | some n => decidable_of_iff (2 ≤ n ∨ 150 ≤ l.widthMm) (by simp [LineLong, h])
  | none => .isFalse (by simp [LineLong, h])
instance (l : BrakeLight) : Decidable (LineShort l) := by unfold LineShort; infer_instance

def lightEntry (id stmt : String) (P Q : BrakeLight → Prop) [DecidablePred P] [DecidablePred Q] : CheckEntry where
  id := id
  statement := stmt
  decide d := match (sys d).brakes.bind (·.light) with
    | some l => propTri (P l) (Q l)
    | none => .unknown
  explain d := match (sys d).brakes.bind (·.light) with
    | some l => [{ subject := "Brake Light", verdict := propTri (P l) (Q l),
                   detail := s!"{fmt3 l.widthMm} x {fmt3 l.heightMm} mm, shining {fmt3 l.shiningAreaCm2} cm², LED spacing " ++
                     s!"{optStr l.ledSpacingMm} mm, rows {optStr l.ledRows}" }]
    | none => [{ subject := "Brake Light", verdict := .unknown, detail := "no brakes.light" }]

def L_T_3_4_1 : CheckEntry := evidenceEntry "T.3.4.1" "the Brake Light is clearly visible from the rear in very bright sunlight: evidence"
def L_T_3_4_2_a : CheckEntry := lightEntry "T.3.4.2.a" "the light's colour is red and its background black" LightRed fun l => ¬LightRed l
def L_T_3_4_2_b : CheckEntry := lightEntry "T.3.4.2.b"
  "the light is rectangular, triangular or round, and shines over at least 15 cm², no more than its outline holds"
  LightBig fun l => l.shiningAreaCm2 < 15
def L_T_3_4_3 : CheckEntry := lightEntry "T.3.4.3" "the LEDs are at most 20 mm apart, or have a diffuser" LedsClose LedsFar
def L_T_3_4_4 : CheckEntry := lightEntry "T.3.4.4" "a light with a single row of LEDs is at least 150 mm wide" LineLong LineShort

def brakeSpecChecks : List CheckEntry := [
  L_T_3_1_1, L_T_3_1_2_a, L_T_3_1_2_b, L_T_3_1_2_c, L_T_3_1_3, L_T_3_1_4, L_T_3_1_6, L_T_3_2_1, L_T_3_2_2, L_T_3_2_3,
  L_T_3_3_1, L_T_3_4_1, L_T_3_4_2_a, L_T_3_4_2_b, L_T_3_4_3, L_T_3_4_4]

/-- Every check `systems-check` runs. Each has a proof (`FsaeProofs/Verified.lean`, `systems_checks_verified`). -/
def systemsChecks : List CheckEntry := lineChecks ++ fastenerChecks ++ brakeSpecChecks

end Fsae
