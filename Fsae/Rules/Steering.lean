import Fsae.Rules.CockpitTemplates

/-!
# V.3.2 Steering: tyre clearance at the stops (V.3.2.4.a) and free play (V.3.2.5)

Reading of V.3.2.4.a (the stops must keep the wheels and tyres off suspension,
bodywork and Chassis): for each front wheel, with the wheel turned to any angle
between its stops about its steering axis (the line through the lower and upper
ball joints, `suspension.json`) and at any height between full droop and full
bump, the tyre meets no frame tube, drawn part or drawn point (other than on the
steering wheel). The tyre is the layout's wheel: a solid cylinder of its radius
and width with its axle along y. Over the travel the wheel and its steering axis
move straight up and down (A-VERTICAL-TRAVEL, the model of the travel data).

Exact method. A rotation by θ about direction k is written with u = tan(θ/2)/|k|:
cos θ = (1 − u²K)/(1 + u²K) and sin θ/|k| = 2u/(1 + u²K), K = |k|², all rational
in u. The stop angles give rational bounds on u (from sin x ≤ x, cos x ≥ 1 − x²/2
and π < 3.1416). The u range is cut into steps; over a step u₁..u₂ every point of
the tyre stays in the triangle of its positions at u₁ and u₂ and the meeting point
of the circle's tangents there, which is again a rational linear map of the point.
So the swept tyre over a step lies in the convex hull of three images of the
cylinder (each also raised over the travel), and an obstacle is shown clear by a
plane: the cylinder's largest n·p is n·c + (W/2)|n_y| + R·√(n_x² + n_z²), with
the square root bounded above by a rational.
-/

namespace Fsae

/-! ## Rational rotations -/

def parV (k v : Vec3) : Vec3 := Vec3.smul (k.dot v / k.normSq) k

/-- The linear map v ↦ par + ((1 − abK)·perp + (a + b)·(k × v)) / (1 + abK). With a = b = u it is
the rotation with half-angle tangent u·|k| about k; with a ≠ b it sends a point to the meeting
point of its circle's tangents at the rotations by a and by b. Its transpose is `arcLin k (-a) (-b)`. -/
def arcLin (k : Vec3) (a b : Rat) (v : Vec3) : Vec3 :=
  let D := 1 + a * b * k.normSq
  parV k v + Vec3.smul ((1 - a * b * k.normSq) / D) (v - parV k v) + Vec3.smul ((a + b) / D) (Vec3.cross k v)

/-- A rational at or above √X (√X is 0 for X < 0). -/
def sqrtUp (X : Rat) : Rat :=
  let N := (X * 2 ^ 20).ceil.toNat
  let s : Rat := ((Nat.sqrt N + 1 : Nat) : Rat) / 2 ^ 10
  if X ≤ s ^ 2 ∧ 0 ≤ s then s else max X 0 + 1

/-! ## A front corner -/

structure SteerCorner where
  /-- A point on the steering axis (the lower ball joint) and the axis direction. -/
  o : Vec3
  k : Vec3
  /-- Wheel centre, tyre radius and width (axle along y). -/
  c : Vec3
  R : Rat
  W : Rat
  /-- Vertical offsets of full droop and full bump from static. -/
  hlo : Rat
  hhi : Rat
  /-- Stop angles (degrees). -/
  aL : Rat
  aR : Rat

/-- Largest n·v over the cylinder (centre 0, axle y). -/
def cylSup (R W : Rat) (m : Vec3) : Rat := W / 2 * max m.y (-m.y) + R * sqrtUp (m.x ^ 2 + m.z ^ 2)

/-- At or above n·p for every p of the tyre's image under `arcLin k a b` about o. -/
def sweptOne (sc : SteerCorner) (n : Vec3) (a b : Rat) : Rat :=
  n.dot (sc.o + arcLin sc.k a b (sc.c - sc.o)) + cylSup sc.R sc.W (arcLin sc.k (-a) (-b) n)

/-- At or above n·p for every p of the tyre turned between u₁ and u₂ and raised over the travel. -/
def sweptSup (sc : SteerCorner) (u1 u2 : Rat) (n : Vec3) : Rat :=
  max (max (sweptOne sc n u1 u1) (sweptOne sc n u2 u2)) (sweptOne sc n u1 u2) + max (sc.hlo * n.z) (sc.hhi * n.z)


/-- Candidate planes (any normal is sound; these are the likely ones). -/
def steerCands (sc : SteerCorner) (u1 u2 : Rat) (o : Obs) : List Vec3 :=
  let um := (u1 + u2) / 2
  let cm := sc.o + arcLin sc.k um um (sc.c - sc.o) + ⟨0, 0, (sc.hlo + sc.hhi) / 2⟩
  let ax := arcLin sc.k um um ey3
  let inPlane (g : Vec3) : Vec3 := g - Vec3.smul (g.dot ax / ax.normSq) ax
  let base := [ax, negV ax, ex3, negV ex3, ey3, negV ey3, ez3, negV ez3]
  match o with
  | .ball _ a b _ =>
    let d := b - a
    let t := if d.normSq = 0 then 0 else clampQ 0 1 ((cm - a).dot d / d.normSq)
    let g := a + Vec3.smul t d - cm
    let off (v : Vec3) : Vec3 := if d.normSq = 0 then v else v - Vec3.smul (v.dot d / d.normSq) d
    [g, off g, inPlane g, off (inPlane g), Vec3.cross d ax, negV (Vec3.cross d ax),
      Vec3.cross d sc.k, negV (Vec3.cross d sc.k)] ++ base
  | .box _ lo hi =>
    let g := (⟨clampQ lo.x hi.x cm.x, clampQ lo.y hi.y cm.y, clampQ lo.z hi.z cm.z⟩ : Vec3) - cm
    [g, inPlane g] ++ base

def axes6 : List Vec3 := [ex3, negV ex3, ey3, negV ey3, ez3, negV ez3]

/-- Every obstacle is clear of the tyre over the step u₁..u₂: first by the axis planes against
its bounding box, then by some candidate plane. -/
def stepClear (sc : SteerCorner) (obs : List Obs) (u1 u2 : Rat) : Bool :=
  let ax := axes6.map fun n => (n, sweptSup sc u1 u2 n)
  obs.all fun o =>
    let b := o.bounds
    ax.any (fun p => (Obs.box "" b.1 b.2).beyond p.1 p.2) ||
      (steerCands sc u1 u2 o).any fun n => o.beyond n (sweptSup sc u1 u2 n)

/-- The obstacles `stepClear` does not clear, for the report. -/
def stepBlockers (sc : SteerCorner) (obs : List Obs) (u1 u2 : Rat) : List String :=
  let ax := axes6.map fun n => (n, sweptSup sc u1 u2 n)
  (obs.filter fun o =>
    let b := o.bounds
    !(ax.any (fun p => (Obs.box "" b.1 b.2).beyond p.1 p.2) ||
      (steerCands sc u1 u2 o).any fun n => o.beyond n (sweptSup sc u1 u2 n))).map Obs.name

/-- Rational bound on tan of half the angle α (degrees, 0 ≤ α ≤ 90): x/(1 − x²/2) with x at or
above απ/360. -/
def tanHalfUp (a : Rat) : Rat :=
  let x := a * (31416 / 10000) / 360
  x / (1 - x ^ 2 / 2)

/-- a, a + s, …, a + n·s. -/
def gridQ (a s : Rat) : Nat → List Rat
  | 0 => [a]
  | n + 1 => a :: gridQ (a + s) s n

def uLeft (sc : SteerCorner) : Rat := tanHalfUp sc.aL * sqrtUp (1 / sc.k.normSq)
def uRight (sc : SteerCorner) : Rat := tanHalfUp sc.aR * sqrtUp (1 / sc.k.normSq)

/-- The u range [−uR, uL] covering the stops, cut into 16 steps. -/
def steerUs (sc : SteerCorner) : List Rat :=
  gridQ (-uRight sc) ((uLeft sc + uRight sc) / 16) 16

/-- Consecutive steps: increasing, each under a half turn, each clear. -/
def stepsClear (sc : SteerCorner) (obs : List Obs) : List Rat → Bool
  | u1 :: u2 :: rest =>
    decide (u1 < u2 ∧ 0 < 1 + u1 * u2 * sc.k.normSq) && stepClear sc obs u1 u2 && stepsClear sc obs (u2 :: rest)
  | _ => true

/-! ## Data -/

def steerCorner? (d : Design) (w : Wheel) : Option SteerCorner := do
  let wt ← d.wheelTravel.find? (·.id == w.position.toString)
  let kl ← wt.kingpinLower
  let ku ← wt.kingpinUpper
  let aL ← wt.maxLeftDeg
  let aR ← wt.maxRightDeg
  let sc : SteerCorner := ⟨kl, ku - kl, w.center, w.radius, w.width, wt.droop - w.center.z,
    wt.bump - w.center.z, aL, aR⟩
  if w.axis.x = 0 ∧ w.axis.z = 0 ∧ 0 < sc.k.z ∧ 0 ≤ sc.R ∧ 0 ≤ sc.W ∧ sc.hlo ≤ sc.hhi ∧
      0 ≤ aL ∧ aL ≤ 90 ∧ 0 ≤ aR ∧ aR ≤ 90 then some sc else none

def steerObs (d : Design) : List Obs := memberObs d ++ partObs (fun _ => true) d

def cornerClear (d : Design) (w : Wheel) : Tri :=
  match steerCorner? d w with
  | some sc => if stepsClear sc (steerObs d) (steerUs sc) then .yes else .unknown
  | none => .unknown

def V_3_2_4_a : CheckEntry where
  id := "V.3.2.4.a"
  statement := "each front tyre (solid cylinder, axle along y), turned to any angle between its stops about the " ++
    "steering axis through its ball joints and at any height between full droop and full bump (wheel and axis " ++
    "moving straight up and down, A-VERTICAL-TRAVEL), meets no frame " ++
    "tube, drawn part or drawn point; only passes are claimed"
  decide d := match d.wheels.filter isFront with
    | [] => .unknown
    | ws => if ws.all (fun w => cornerClear d w == .yes) then .yes else .unknown
  explain d := match d.wheels.filter isFront with
    | [] => [{ subject := "front wheels", verdict := .unknown, detail := "no front wheels" }]
    | ws => ws.map fun w =>
      match steerCorner? d w with
      | none => { subject := s!"tyre {w.position.toString}", verdict := .unknown,
                  detail := "needs kingpinLower, kingpinUpper, maxSteerLeftDeg and maxSteerRightDeg (0..90) in " ++
                    "suspension.json, the upper joint above the lower, the wheel axle along y, and droop ≤ bump" }
      | some sc =>
        let obs := steerObs d
        let us := steerUs sc
        let pairs := us.zip (us.drop 1)
        let bad := pairs.filter fun (u1, u2) => !stepClear sc obs u1 u2
        let blockers := bad.foldl (fun ns (u1, u2) =>
          ns ++ (stepBlockers sc (obs.filter fun o => !ns.contains o.name) u1 u2).eraseDups) []
        if bad.isEmpty && stepsClear sc obs us then
          { subject := s!"tyre {w.position.toString}", verdict := .yes,
            detail := s!"clear from {fmt3 sc.aR}° right to {fmt3 sc.aL}° left over droop {fmt3 sc.hlo} to " ++
              s!"bump {fmt3 sc.hhi} mm" }
        else
          { subject := s!"tyre {w.position.toString}", verdict := .unknown,
            detail := s!"not shown clear in {bad.length} of {pairs.length} steps between {fmt3 sc.aR}° right and " ++
              s!"{fmt3 sc.aL}° left; nearest obstacles: " ++ ", ".intercalate blockers }

/-! ## V.3.2.5 free play (declared) -/

def freePlays (d : Design) : List Rat := d.wheelTravel.filterMap (·.freePlayDeg)

def V_3_2_5 : CheckEntry where
  id := "V.3.2.5"
  statement := "the declared steering free play (steeringFreePlayDeg in suspension.json) is less than 7 degrees"
  decide d := match freePlays d with
    | [] => .unknown
    | fs => Tri.ofBool (fs.all (· < 7))
  explain d := match freePlays d with
    | [] => [{ subject := "free play", verdict := .unknown, detail := "no steeringFreePlayDeg in suspension.json" }]
    | fs => fs.map fun f => { subject := "free play", verdict := Tri.ofBool (f < 7),
                               detail := s!"{fmt3 f}° declared (limit < 7°)" }

end Fsae
