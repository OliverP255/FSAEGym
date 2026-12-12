import Chassis.Rules.Intake

/-!
# V.1.4 Ground clearance

The ground is the plane under the tyres at static ride height (every wheel's lowest point at the
same height). V.1.4.2 is the frame checker's check (`V_1_4_2`, ground z = 0).

V.1.4.1 (only passes are claimed): with A-RIGID-BODY-TRAVEL, the car body moves as a rigid body
over the wheels, each wheel centre moving relative to the body between full droop and full bump;
tyres do not deflect, and the body's angles are small, so a body point at (x, y) drops by
Δ(x, y) = a + b·x + c·y. Every such Δ whose value at each wheel centre lies within that wheel's
travel must leave every frame tube, drawn part and drawn point above the ground.

A point's drop is bounded through any three wheels: Δ(s) = Σ λᵢ·Δ(wheelᵢ) with the barycentric
coordinates λ of s, and λᵢ·Δᵢ ≤ max(λᵢ·hiᵢ, λᵢ·loᵢ). Over an obstacle's bounding box Δ is largest
at a corner.
-/

namespace Chassis

/-! ## The ground -/

/-- The height of every wheel's lowest point, if they agree. -/
def ground? (d : Design) : Option Rat :=
  match d.wheels with
  | [] => none
  | w :: ws => if ws.all (fun v => v.center.z - v.radius == w.center.z - w.radius) then some (w.center.z - w.radius)
    else none

/-! ## V.1.4.2.a (V.1.4.2 itself is the frame checker's `V_1_4_2`) -/

def V_1_4_2_a : CheckEntry where
  id := "V.1.4.2.a"
  statement := "an opening for measuring the ride height at the Lower Side Impact Structure's lowest point " ++
    "without removing aerodynamic devices (needs evidence)"
  decide _ := .unknown
  explain _ := [{ subject := "ride height opening", verdict := .unknown, detail := "needs evidence" }]

/-! ## V.1.4.1 -/

/-- A wheel centre in plan view and the body's drop there at full droop (lo, negative) and full
bump (hi). -/
structure TravelCorner where
  x : Rat
  y : Rat
  lo : Rat
  hi : Rat
  deriving Repr, Inhabited

def travelCorners? (d : Design) : Option (List TravelCorner) :=
  if d.wheels.length < 3 then none else
  match d.wheels.mapM fun w => (d.wheelTravel.find? (·.id == w.position.toString)).map fun wt =>
      ({ x := w.center.x, y := w.center.y, lo := wt.droop - w.center.z, hi := wt.bump - w.center.z } :
        TravelCorner) with
  | some cs => if cs.all (fun c => c.lo ≤ c.hi) then some cs else none
  | none => none

def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ pairsOf rest

def triplesOf {α : Type} : List α → List (α × α × α)
  | [] => []
  | a :: rest => (pairsOf rest).map (fun (b, c) => (a, b, c)) ++ triplesOf rest

def cr2 (ux uy vx vy : Rat) : Rat := ux * vy - uy * vx

def lamMax (l : Rat) (c : TravelCorner) : Rat := max (l * c.hi) (l * c.lo)

/-- Upper bound on the drop at (sx, sy) through the wheels p, q, r (none if they are collinear). -/
def dropBound (t : TravelCorner × TravelCorner × TravelCorner) (sx sy : Rat) : Option Rat :=
  let (p, q, r) := t
  let D := cr2 (q.x - p.x) (q.y - p.y) (r.x - p.x) (r.y - p.y)
  if D = 0 then none else
  let lq := cr2 (sx - p.x) (sy - p.y) (r.x - p.x) (r.y - p.y) / D
  let lr := cr2 (q.x - p.x) (q.y - p.y) (sx - p.x) (sy - p.y) / D
  some (lamMax (1 - lq - lr) p + lamMax lq q + lamMax lr r)

def bestDrop (cs : List TravelCorner) (sx sy : Rat) : Option Rat :=
  match (triplesOf cs).filterMap (fun t => dropBound t sx sy) with
  | [] => none
  | u :: us => some (listMin u us)

/-- Upper bound on the drop anywhere over the box's plan. -/
def boxDrop (cs : List TravelCorner) (lo hi : Vec3) : Option Rat := do
  let a ← bestDrop cs lo.x lo.y
  let b ← bestDrop cs lo.x hi.y
  let c ← bestDrop cs hi.x lo.y
  let e ← bestDrop cs hi.x hi.y
  pure (max (max a b) (max c e))

/-- The box of a ball: centre ± s on every axis. -/
def ballLo (p : Vec3) (s : Rat) : Vec3 := ⟨p.x - s, p.y - s, p.z - s⟩
def ballHi (p : Vec3) (s : Rat) : Vec3 := ⟨p.x + s, p.y + s, p.z + s⟩

/-- A lower bound on the obstacle's height above the ground after the largest drop. A tube is the
hull of its two end balls and height minus drop is affine, so the lowest is in an end ball, each
bounded through its box; a box is bounded by its bottom and the largest drop over its plan. -/
def obsClearance (cs : List TravelCorner) (g : Rat) (o : Obs) : Option Rat :=
  match o with
  | .ball _ a b r =>
    let s := max r (-r)
    match boxDrop cs (ballLo a s) (ballHi a s), boxDrop cs (ballLo b s) (ballHi b s) with
    | some ua, some ub => some (min (a.z - s - ua) (b.z - s - ub) - g)
    | _, _ => none
  | .box _ lo hi => (boxDrop cs lo hi).map fun u => lo.z - u - g

def obsAbove (cs : List TravelCorner) (g : Rat) (o : Obs) : Bool :=
  match obsClearance cs g o with
  | some c => decide (0 < c)
  | none => false

def V_1_4_1 : CheckEntry where
  id := "V.1.4.1"
  statement := "with the body moving rigidly over the wheels (A-RIGID-BODY-TRAVEL: each wheel centre between full " ++
    "droop and full bump relative to the body, any heave, pitch and roll that allows, small angles, rigid tyres), " ++
    "every frame tube, drawn part and drawn point stays above the ground; only passes are claimed"
  decide d := match ground? d, travelCorners? d with
    | some g, some cs => if (steerObs d).all (obsAbove cs g) then .yes else .unknown
    | _, _ => .unknown
  explain d := match ground? d, travelCorners? d with
    | some g, some cs =>
      let rows := (steerObs d).map fun o => (o, obsClearance cs g o)
      let low := (rows.mergeSort fun a b => decide ((a.2.getD (-1000000)) ≤ (b.2.getD (-1000000)))).take 3
      low.map fun (o, c) =>
        { subject := o.name, verdict := if obsAbove cs g o then .yes else .unknown,
          detail := match c with
            | some c => s!"lowest point at least {fmt3 c} mm above the ground at the worst body position"
            | none => "no three wheel centres off one line",
          value := c.map ratF, bound := some (.atLeast 0), unit := "mm" }
    | none, _ => [{ subject := "ground", verdict := .unknown,
                    detail := "needs wheels whose lowest points are at one height" }]
    | _, none => [{ subject := "wheel travel", verdict := .unknown,
                    detail := "needs wheelZFullBump and wheelZFullDroop for every wheel in suspension.json" }]

end Chassis
