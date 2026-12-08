import Chassis.Rules.LayoutFrame

/-!
# IC.1.2: the engine air system and fuel system inside the Tire Surface Envelope

F.1.14: the Tire Surface Envelope is "the volume enclosed by tangent lines
between the Main Hoop and the outside edge of each of the four tires". The
reading agreed with the team is two 2D checks, both of which must hold:

* side view (x, z): the item's side-view rectangle lies in the convex hull of
  the Main Hoop's side view and the four tyres' side views (discs);
* front view (y, z): the item's front-view rectangle lies in the convex hull of
  the Main Hoop's front view and the four tyres' front views (rectangles).

Tyres are cylinders with axle along y (a layout's wheels always are; any other
axle gives "undetermined"). The Main Hoop is its solid tube: every point within
`od/2` of its centreline, in the plane normal to it.

A pass is certified per rectangle corner by a triangle of points known to lie
in the envelope (rational points on the tyre circles, tyre rectangle corners,
and points of the hoop's solid), with exact barycentric coordinates. A fail is
certified by a line separating a corner from an outer bound of the envelope
(tyre discs bounded with exact rational norms, the hoop by its proved surface
extremes). Anything in between is undetermined. Statements and proofs are in
`ChassisProofs/Rules/Envelope.lean`.
-/

namespace Chassis

/-- A point of a view: side view (x, z) or front view (y, z). -/
structure P2 where
  u : Rat
  v : Rat
  deriving DecidableEq, Repr, Inhabited

def cross2 (o a b : P2) : Rat := (a.u - o.u) * (b.v - o.v) - (a.v - o.v) * (b.u - o.u)

/-- Barycentric certificate: `p` is in triangle `a b c`. -/
def inTri (a b c p : P2) : Bool :=
  let det := cross2 a b c
  if det = 0 then false
  else
    let lb := cross2 a p c / det
    let lc := cross2 a b p / det
    decide (0 ≤ lb ∧ 0 ≤ lc ∧ lb + lc ≤ 1)

/-- Convex hull vertices (Andrew's monotone chain). Only used to find
triangles; the triangle found is checked by `inTri`. -/
def hullOf (ps : List P2) : List P2 :=
  let sorted := ps.mergeSort (fun a b => a.u < b.u || (a.u == b.u && a.v ≤ b.v))
  let step (acc : List P2) (p : P2) : List P2 :=
    let rec pop : List P2 → List P2
      | b :: a :: rest => if cross2 a b p ≤ 0 then pop (a :: rest) else b :: a :: rest
      | l => l
    p :: pop acc
  let lower := sorted.foldl step []
  let upper := sorted.reverse.foldl step []
  (lower.drop 1).reverse ++ (upper.drop 1).reverse

/-- A triangle of envelope points containing `p`, from a fan of the hull. -/
def findTri (hull : List P2) (p : P2) : Option (P2 × P2 × P2) :=
  match hull with
  | h0 :: rest => (rest.zip rest.tail).findSome? fun (a, b) => if inTri h0 a b p then some (h0, a, b) else none
  | [] => none

/-! ## Inner points: known to lie in the envelope -/

/-- `t ↦ ((1 − t²), 2t) / (1 + t²)` gives rational points on the unit circle. -/
def unitPts (n : Nat) : List (Rat × Rat) :=
  (List.range (n + 1)).flatMap fun (k : Nat) =>
    let t : Rat := (k : Rat) / (n : Rat)
    let c := (1 - t ^ 2) / (1 + t ^ 2)
    let s := 2 * t / (1 + t ^ 2)
    [(c, s), (-c, s), (c, -s), (-c, -s)]

def circleN : Nat := 24

def discPts (cu cv r : Rat) : List P2 := (unitPts circleN).map fun (c, s) => ⟨cu + r * c, cv + r * s⟩

def axes : List Vec3 := [⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, -1⟩]

/-- Points of a tube's solid: each segment end, and each end moved by the radius
along an axis normal to the centreline there. -/
def solidPts (d : Design) (m : Member) : List Vec3 :=
  if m.profile.od < 0 then [] else
  m.segments.flatMap fun s =>
    [s.a d, s.b d].flatMap fun p =>
      p :: (axes.filter (fun u => u.dot (s.tangentAt d p) = 0)).map fun u => p + Vec3.smul m.r u

def mainHoops (d : Design) : List Member := d.withRole .mainHoop

def sideP2 (p : Vec3) : P2 := ⟨p.x, p.z⟩
def frontP2 (p : Vec3) : P2 := ⟨p.y, p.z⟩

def sideInner (d : Design) : List P2 :=
  d.wheels.flatMap (fun w => discPts w.center.x w.center.z w.radius) ++
  (mainHoops d).flatMap fun m => (solidPts d m).map sideP2

def frontInner (d : Design) : List P2 :=
  d.wheels.flatMap (fun w =>
    let hw := w.width / 2
    [⟨w.center.y - hw, w.center.z - w.radius⟩, ⟨w.center.y + hw, w.center.z - w.radius⟩,
     ⟨w.center.y - hw, w.center.z + w.radius⟩, ⟨w.center.y + hw, w.center.z + w.radius⟩]) ++
  (mainHoops d).flatMap fun m => (solidPts d m).map frontP2

/-! ## Outer bounds: separating lines -/

/-- Directions with exact rational length: `(1 − t², 2t)` has length `1 + t²`. -/
def dirs : List (P2 × Rat) :=
  (unitPts 32).map fun (c, s) => (⟨c, s⟩, 1)

/-- A box bound of the hoops' solid, from their proved surface extremes. -/
structure Bounds where
  lo : P2
  hi : P2

def hoopBounds (d : Design) (horiz : Dir) (horizNeg : Dir) : Bounds :=
  let ps := membersPairs 1 (mainHoops d)
  ⟨⟨-(pairsSupI d horizNeg ps).hi, -(pairsSupI d .down ps).hi⟩,
   ⟨(pairsSupI d horiz ps).hi, (pairsSupI d .up ps).hi⟩⟩

def dot2 (w p : P2) : Rat := w.u * p.u + w.v * p.v

def boxMax (w : P2) (b : Bounds) : Rat := max (w.u * b.lo.u) (w.u * b.hi.u) + max (w.v * b.lo.v) (w.v * b.hi.v)

def rabsQ (q : Rat) : Rat := if q < 0 then -q else q

/-- Largest value of `w · q` over the side-view envelope's outer bound. -/
def sideMax (d : Design) (w : P2) (n : Rat) : Rat :=
  let tyres := d.wheels.map fun wh => dot2 w ⟨wh.center.x, wh.center.z⟩ + n * rabsQ wh.radius
  tyres.foldl max (boxMax w (hoopBounds d .fwd .back))

def frontMax (d : Design) (w : P2) : Rat :=
  let tyres := d.wheels.map fun wh =>
    boxMax w ⟨⟨wh.center.y - wh.width / 2, wh.center.z - wh.radius⟩, ⟨wh.center.y + wh.width / 2, wh.center.z + wh.radius⟩⟩
  tyres.foldl max (boxMax w (hoopBounds d ⟨.y, false⟩ ⟨.y, true⟩))

def separatedBy (bound : P2 → Rat → Rat) (p : P2) : Bool :=
  dirs.any fun (w, n) => decide (0 ≤ n ∧ n ^ 2 = w.u ^ 2 + w.v ^ 2) && decide (bound w n < dot2 w p)

/-! ## The check -/

/-- Yes: a triangle of envelope points (checked to be in `inner`) contains `p`.
No: a line separates `p` from the envelope's outer bound. -/
def cornerTri (inner hull : List P2) (bound : P2 → Rat → Rat) (p : P2) : Tri :=
  match findTri hull p with
  | some (a, b, c) => if inTri a b c p && inner.contains a && inner.contains b && inner.contains c then .yes else .unknown
  | none => if separatedBy bound p then .no else .unknown

def rectCorners (lo hi : P2) : List P2 := [lo, ⟨hi.u, lo.v⟩, ⟨lo.u, hi.v⟩, hi]

def wheelsAlongY (d : Design) : Bool :=
  d.wheels.all fun w => w.axis.x = 0 && w.axis.z = 0 && w.axis.y ≠ 0 && decide (0 ≤ w.radius ∧ 0 ≤ w.width)

def envelopeItems (d : Design) : List Part := d.parts.filter fun p => p.role == .airIntake || p.role == .fuelSystem

def sideTri (d : Design) (p : Part) : Tri :=
  Tri.all (rectCorners ⟨p.min.x, p.min.z⟩ ⟨p.max.x, p.max.z⟩) (cornerTri (sideInner d) (hullOf (sideInner d)) (sideMax d))

def frontTri (d : Design) (p : Part) : Tri :=
  Tri.all (rectCorners ⟨p.min.y, p.min.z⟩ ⟨p.max.y, p.max.z⟩)
    (cornerTri (frontInner d) (hullOf (frontInner d)) (fun w _ => frontMax d w))

def itemTri (d : Design) (p : Part) : Tri :=
  if decide (p.min.x ≤ p.max.x ∧ p.min.y ≤ p.max.y ∧ p.min.z ≤ p.max.z) then (sideTri d p).and (frontTri d p) else .yes

def IC_1_2 : CheckEntry where
  id := "IC.1.2"
  statement := "every part tagged airIntake or fuelSystem lies in the Tire Surface Envelope in side view (inside " ++
    "the convex hull of the Main Hoop's solid tube and the four tyres' discs) and in front view (inside the hull " ++
    "of the Main Hoop and the tyres' rectangles)"
  decide d :=
    if (mainHoops d).isEmpty || d.wheels.isEmpty || !wheelsAlongY d || (envelopeItems d).isEmpty then .unknown
    else Tri.all (envelopeItems d) (itemTri d)
  explain d :=
    if (mainHoops d).isEmpty then [{ subject := "Main Hoop", verdict := .unknown, detail := "the design has no Main Hoop" }]
    else if d.wheels.isEmpty || !wheelsAlongY d then
      [{ subject := "wheels", verdict := .unknown, detail := "needs four wheels with axles along y" }]
    else if (envelopeItems d).isEmpty then
      [{ subject := "intake", verdict := .unknown, detail := "no part is tagged airIntake or fuelSystem" }]
    else (envelopeItems d).map fun p =>
      let sh := hullOf (sideInner d)
      let fh := hullOf (frontInner d)
      let bad (inner h : List P2) (b : P2 → Rat → Rat) (lo hi : P2) : List String :=
        (rectCorners lo hi).filterMap fun c => match cornerTri inner h b c with
          | .yes => none
          | .no => some s!"({fmt3 c.u}, {fmt3 c.v}) outside"
          | .unknown => some s!"({fmt3 c.u}, {fmt3 c.v}) at the boundary (undetermined)"
      let sb := bad (sideInner d) sh (sideMax d) ⟨p.min.x, p.min.z⟩ ⟨p.max.x, p.max.z⟩
      let fb := bad (frontInner d) fh (fun w _ => frontMax d w) ⟨p.min.y, p.min.z⟩ ⟨p.max.y, p.max.z⟩
      { subject := p.name, verdict := itemTri d p,
        detail := (if sb.isEmpty then "side view inside" else "side view (x, z): " ++ ", ".intercalate sb) ++ "; " ++
          (if fb.isEmpty then "front view inside" else "front view (y, z): " ++ ", ".intercalate fb) }

/-! ## T.9.3.1.b master switch in proximity to the Main Hoop (reported, not decided) -/

/-- Squared distance from `p` to the straight centreline `a b`. -/
def segDist2 (a b p : Vec3) : Rat := dist2 p (lerp a b (projT a b p))

def T_9_3_1_b : CheckEntry where
  id := "T.9.3.1.b"
  statement := "the distance from the primary master switch to the Main Hoop's surface is reported; \"in " ++
    "proximity\" has no number in the rule, so the verdict is left to technical inspection (needs evidence)"
  decide _ := .unknown
  explain d := match d.point? .primaryMasterSwitch with
    | some sw =>
      let ds := (mainHoops d).flatMap fun m => m.segments.filterMap fun s => match s with
        | .line i j => some ((Interval.sqrt (segDist2 (d.pos i) (d.pos j) sw.at_)).mid - m.r)
        | .arc .. => some ((Interval.sqrt (dist2 sw.at_ (s.a d))).mid - m.r)
      if ds.isEmpty then [{ subject := sw.name, verdict := .unknown, detail := "the design has no Main Hoop" }]
      else
        let dmin := ds.foldl min (ds.headD 0)
        [{ subject := sw.name, verdict := .unknown,
           detail := s!"about {fmt3 dmin} mm from the Main Hoop's surface (no limit in the rule)",
           value := some (ratF dmin), unit := "mm" }]
    | none => [{ subject := "master switch", verdict := .unknown,
                 detail := "the layout has no point with role primaryMasterSwitch" }]

end Chassis
