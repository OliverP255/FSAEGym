import Fsae.Rules.Details.Basic

/-!
# Inside the frame's hull: V.2.1.2 and T.1.3.1

A flat ground that meets the car from any side reaches the frame first, at every point of a ball, exactly when the ball lies in the
convex hull of the frame's points. A yes finds, for 48 points placed round the ball so that their hull covers it, four frame points whose
tetrahedron holds each one. A no finds one direction in which the ball sticks out past everything drawn. Otherwise the answer is open.
-/

namespace Fsae.Detail

def vdot (a b : Vec3) : Rat := a.x * b.x + a.y * b.y + a.z * b.z
def vsub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def det3 (a b c : Vec3) : Rat := a.x * (b.y * c.z - b.z * c.y) - a.y * (b.x * c.z - b.z * c.x) + a.z * (b.x * c.y - b.y * c.x)

/-- Weights of `p` in the tetrahedron `a b c d`. -/
def weights (a b c d p : Vec3) : Rat × Rat × Rat × Rat :=
  let D := det3 (vsub b a) (vsub c a) (vsub d a)
  let wb := det3 (vsub p a) (vsub c a) (vsub d a) / D
  let wc := det3 (vsub b a) (vsub p a) (vsub d a) / D
  let wd := det3 (vsub b a) (vsub c a) (vsub p a) / D
  (1 - wb - wc - wd, wb, wc, wd)

/-- The weights are checked, not trusted: none negative, sum 1, and they give `p`. -/
def inTetra (a b c d p : Vec3) : Bool :=
  let (i, j, k, l) := weights a b c d p
  decide (0 ≤ i) && decide (0 ≤ j) && decide (0 ≤ k) && decide (0 ≤ l) && decide (i + j + k + l = 1) &&
    decide (i * a.x + j * b.x + k * c.x + l * d.x = p.x) && decide (i * a.y + j * b.y + k * c.y + l * d.y = p.y) &&
    decide (i * a.z + j * b.z + k * c.z + l * d.z = p.z)

/-! The search runs in floating point. Only its find is checked, exactly, so an error in it can make an answer open but never wrong. -/

structure FPoint where
  v : Vec3
  x : Float
  y : Float
  z : Float

def fpoint (v : Vec3) : FPoint := ⟨v, ratToFloat v.x, ratToFloat v.y, ratToFloat v.z⟩

/-- Signed volume (six times) of the tetrahedron. -/
def vol (a b c d : FPoint) : Float :=
  let (bx, by_, bz) := (b.x - a.x, b.y - a.y, b.z - a.z)
  let (cx, cy, cz) := (c.x - a.x, c.y - a.y, c.z - a.z)
  let (dx, dy, dz) := (d.x - a.x, d.y - a.y, d.z - a.z)
  bx * (cy * dz - cz * dy) - by_ * (cx * dz - cz * dx) + bz * (cx * dy - cy * dx)

/-- `p` looks well inside, or on the skin of, a tetrahedron that is not flat. -/
def looksInside (a b c d p : FPoint) : Bool :=
  let v := vol a b c d
  let s := if v < 0 then -1 else 1
  let e := -1e-9 * s * v
  s * v > 1 && s * vol p b c d ≥ e && s * vol a p c d ≥ e && s * vol a b p d ≥ e && s * vol a b c p ≥ e

def pairsIn : List FPoint → List (FPoint × FPoint)
  | [] => []
  | a :: l => l.map (a, ·) ++ pairsIn l
/-- Some tetrahedron of the points holds `p`: two pairs of them, taken in any order. -/
def inHull (ps : List Vec3) (p : Vec3) : Bool :=
  let fp := fpoint p
  let qs := pairsIn (ps.map fpoint)
  qs.any fun (a, b) => qs.any fun (c, d) => looksInside a b c d fp && ps.contains a.v && ps.contains b.v && ps.contains c.v && ps.contains d.v && inTetra a.v b.v c.v d.v p

/-- Offsets round the unit ball: every order and sign of (1, 0.4143, 0.3179). Their hull holds the ball. -/
def ring : List Vec3 :=
  let a : Rat := 1; let b : Rat := 4143/10000; let c : Rat := 3179/10000
  [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)].flatMap fun (x, y, z) =>
    [x, -x].flatMap fun x => [y, -y].flatMap fun y => [z, -z].map fun z => ⟨x, y, z⟩

structure Ball where
  name : String
  centre : Vec3
  r : Rat
  deriving Repr, Inhabited

def Ball.at_ (b : Ball) (k : Vec3) : Vec3 := ⟨b.centre.x + b.r * k.x, b.centre.y + b.r * k.y, b.centre.z + b.r * k.z⟩

/-- Unit vectors with rational coordinates: the axes, and all orders and signs of (3/5, 4/5, 0) and (1/3, 2/3, 2/3). -/
def units : List Vec3 :=
  let signs (v : Rat × Rat × Rat) : List Vec3 :=
    [v.1, -v.1].flatMap fun x => [v.2.1, -v.2.1].flatMap fun y => [v.2.2, -v.2.2].map fun z => ⟨x, y, z⟩
  ([(1, 0, 0), (0, 1, 0), (0, 0, 1), (3/5, 4/5, 0), (4/5, 3/5, 0), (3/5, 0, 4/5), (4/5, 0, 3/5), (0, 3/5, 4/5), (0, 4/5, 3/5), (1/3, 2/3, 2/3), (2/3, 1/3, 2/3),
    (2/3, 2/3, 1/3)].flatMap signs).eraseDups

/-- Unit vectors all round, about 7° apart, from the rational points of the sphere. -/
def directions : List Vec3 :=
  let grid : List Rat := (List.range 17).map fun (n : Nat) => ((n : Rat) - 8) / 8
  units ++ grid.flatMap fun s => grid.flatMap fun t =>
    let n := 1 + s * s + t * t
    [1, -1].map fun (k : Rat) => ⟨2 * s / n, 2 * t / n, k * (1 - s * s - t * t) / n⟩

def fdot (u p : FPoint) : Float := u.x * p.x + u.y * p.y + u.z * p.z

/-- A few points that reach furthest: enough corners for the tetrahedra. -/
def corners (ps : List Vec3) : List Vec3 :=
  let fs := ps.map fpoint
  ((units.map fpoint).filterMap fun u => (fs.foldl (fun (best : Option (FPoint × Float)) p => match best with
    | none => some (p, fdot u p)
    | some (q, h) => let k := fdot u p; if h < k then some (p, k) else some (q, h)) none).map (·.1.v)).eraseDups

/-- The direction in which the ball reaches past every ball of `all`, if one of `directions` does. -/
def sticksOut (all : List (Vec3 × Rat)) (b : Ball) : Option Vec3 :=
  let fs := all.map fun (q, r) => (fpoint q, ratToFloat r)
  let c := fpoint b.centre
  let r := ratToFloat b.r
  ((directions.map fpoint).find? fun u =>
    (let h := fdot u c + r; fs.all fun (q, s) => fdot u q + s < h) &&
      decide (vdot u.v u.v = 1) && all.all fun (q, s) => decide (0 ≤ s) && decide (vdot u.v q + s < vdot u.v b.centre + b.r)).map (·.v)

/-- `p` is past all of `ps` in some direction, so no tetrahedron holds it: saves the search. -/
def outside (dirs fs : List FPoint) (p : Vec3) : Bool :=
  let fp := fpoint p
  dirs.any fun u => let h := fdot u fp - 1e-6; fs.all fun q => fdot u q < h

def ballTri (ps : List Vec3) (all : List (Vec3 × Rat)) (b : Ball) : Tri :=
  if b.r < 0 then .unknown
  else if ps.all (fun q => all.any fun (p, r) => decide (p = q) && decide (0 ≤ r)) && (sticksOut all b).isSome then .no
  else let c := (corners ps).filter ps.contains
    let fs := c.map fpoint
    let dirs := directions.map fpoint
    if ring.all (fun k => !outside dirs fs (b.at_ k)) && ring.all (fun k => inHull c (b.at_ k)) then .yes else .unknown

def ballFinding (ps : List Vec3) (all : List (Vec3 × Rat)) (b : Ball) : Finding :=
  let v := ballTri ps all b
  { subject := b.name, verdict := v
    detail := s!"ball of {fmt3 b.r} mm about ({fmt3 b.centre.x}, {fmt3 b.centre.y}, {fmt3 b.centre.z}): " ++ match v with
    | .yes => "inside the hull of the frame points"
    | .no => match sticksOut all b with
      | some u => s!"reaches past everything drawn in direction ({fmt3 u.x}, {fmt3 u.y}, {fmt3 u.z})"
      | none => ""
    | .unknown => "neither shown inside the hull nor past everything drawn" }

/-! ## V.2.1.2 -/

def memberPoints (ms : List Member) (d : Design) : List (Vec3 × Rat) :=
  ms.flatMap fun m => m.segments.flatMap fun s => [(d.pos s.start, m.profile.od), (d.pos s.stop, m.profile.od)]
/-- Everything drawn, as balls: tube ends (with a square tube's corner covered), box corners and wheels. -/
def drawn (d : Design) : List (Vec3 × Rat) :=
  memberPoints d.members d ++ (d.parts.flatMap fun p => [p.min.x, p.max.x].flatMap fun x => [p.min.y, p.max.y].flatMap fun y => [p.min.z, p.max.z].map fun z => (⟨x, y, z⟩, 0)) ++
    d.wheels.map fun w => (w.center, w.radius + w.width)

/-- The helmet circle of the template as a ball, and the steering wheel with 50 mm more for the hands. -/
def headAndHands (d : Design) : Option (List Ball) := match d.driverTemplate, d.steeringWheel with
  | some t, some s => some [⟨"head", t.head, 150⟩, ⟨"hands on the steering wheel", s.center, s.outerRadius + 50⟩]
  | _, _ => none
def framePoints (d : Design) : List Vec3 := (memberPoints d.members d).map (·.1)

def V_2_1_2 : CheckEntry where
  id := "V.2.1.2"
  statement := "whichever way the car lies, flat ground reaches the frame before the driver's head or hands: a ball of 150 mm about the head circle of the Driver Template, and one about " ++
    "the steering wheel's centre that reaches 50 mm past its rim, lie in the convex hull of the frame's tube ends. It fails where one reaches past everything drawn in some direction. " ++
    "The head and hands are those of the 95th percentile template in the driving position, held there by the harness and arm restraints"
  decide d := match headAndHands d with
    | none => .unknown
    | some bs => Tri.all bs (ballTri (framePoints d) (drawn d))
  explain d := match headAndHands d with
    | none => [{ subject := "driver", verdict := .unknown, detail := "needs driverTemplate and steeringWheel in the frame file" }]
    | some bs => bs.map (ballFinding (framePoints d) (drawn d))

/-! ## T.1.3.1 -/

def topOfSide (d : Design) : Option Rat := most ((d.withRole .sideImpactUpper).flatMap fun m => m.segments.flatMap fun s => [(d.pos s.start).z, (d.pos s.stop).z])
/-- F.1.12: the Primary Structure without the Main Hoop bracing and the Main Hoop above the upper side impact members. -/
def majorPoints (d : Design) : List (Vec3 × Rat) :=
  let rs : List Role := [.frontBulkhead, .frontBulkheadSupport, .frontHoop, .frontHoopBrace, .sideImpactUpper, .sideImpactLower, .sideImpactDiagonal, .mainHoop]
  let top := (topOfSide d).getD 0
  memberPoints (d.withRoles rs) d |>.filter fun (p, _) => d.withRole .mainHoop |>.all fun m => m.segments.all fun s => !(p == d.pos s.start || p == d.pos s.stop) || decide (p.z ≤ top)
/-- The hips as two balls of the template's hip circle, at the driver's hip width. -/
def hips (d : Design) : Option (List Ball) :=
  match d.driverTemplate, (d.details.lookup "driverSizes").bind (fun l => l.find? fun i => wordOf i "driver" == some "95thMale") with
  | some t, some i => (numOf i "hipWidthMm").bind fun h => if h < 200 then none else
    some [⟨"right hip", ⟨t.hip.x, t.hip.y - (h / 2 - 100), t.hip.z⟩, 100⟩, ⟨"left hip", ⟨t.hip.x, t.hip.y + (h / 2 - 100), t.hip.z⟩, 100⟩]
  | _, _ => none

def T_1_3_1 : CheckEntry where
  id := "T.1.3.1"
  statement := "the hips of the 95th percentile driver, as balls of the template's 200 mm hip circle at each end of their width (driverSizes.hipWidthMm), lie in the convex hull of the Major " ++
    "Structure's tube ends: the Primary Structure without the Main Hoop bracing and the Main Hoop above the upper side impact members (F.1.12). It fails where one reaches past all of those in some direction"
  decide d := match hips d with
    | none => .unknown
    | some bs => Tri.all bs (ballTri ((majorPoints d).map (·.1)) (majorPoints d))
  explain d := match hips d with
    | none => [{ subject := "driver", verdict := .unknown, detail := "needs driverTemplate in the frame file and a 95thMale item with hipWidthMm in driverSizes" }]
    | some bs => bs.map (ballFinding ((majorPoints d).map (·.1)) (majorPoints d))

end Fsae.Detail
