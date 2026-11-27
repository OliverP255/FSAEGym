import Chassis.Design
import Chassis.WellFormed
import Chassis.Exact.Interval

/-!
# Exact geometry kit

Rational computations behind the geometric rules. Each function here has a
real counterpart in `ChassisProofs/Real/Geometry.lean` and a lemma linking the
two, so a rule proof only has to combine them.

Modelling (see `docs/formal-model.md`):
* A member's centreline is its line and arc segments. A line segment is every
  point between its two nodes; an arc is the circular arc from its start node
  through `via` to its end node.
* A round tube's surface is the union of its cross-section circles: radius
  od/2, centred on a centreline point, normal to the centreline there. The
  extreme of that circle in a unit axis direction `e` is `e·p + (od/2)·k`, with
  `k = √(1 − (t·e)²/|t|²)` for tangent `t`.
-/

namespace Chassis

/-- Tolerance for "a point lies on a tube's centreline" (mm). Same as the
exporter's merge tolerance (`Limits.mergeTol`). -/
def onTol : Rat := Limits.mergeTol

/-! ## Axis directions -/

inductive Axis where
  | x | y | z
  deriving DecidableEq, Repr, Inhabited

/-- A unit axis direction: `+axis` or `−axis`. -/
structure Dir where
  axis : Axis
  neg : Bool := false
  deriving DecidableEq, Repr, Inhabited

def Vec3.get (v : Vec3) : Axis → Rat
  | .x => v.x
  | .y => v.y
  | .z => v.z

/-- `e · v` for the unit direction `e`. -/
def Dir.dot (e : Dir) (v : Vec3) : Rat := if e.neg then -(v.get e.axis) else v.get e.axis

def Dir.up : Dir := ⟨.z, false⟩
def Dir.down : Dir := ⟨.z, true⟩
def Dir.fwd : Dir := ⟨.x, false⟩
def Dir.back : Dir := ⟨.x, true⟩

/-! ## Segment data -/

namespace Segment

def a (d : Design) (s : Segment) : Vec3 := d.pos s.start
def b (d : Design) (s : Segment) : Vec3 := d.pos s.stop

def via? : Segment → Option Vec3
  | .line _ _ => none
  | .arc _ v _ => some v

def isArc : Segment → Bool
  | .arc .. => true
  | _ => false

/-- Arc centre (for a line, the start node; unused). -/
def center (d : Design) (s : Segment) : Vec3 :=
  match s with
  | .line _ _ => s.a d
  | .arc _ v _ => circumcentre (s.a d) v (s.b d)

/-- Arc rotation axis `(v − a) × (b − a)` (for a line, zero; unused). -/
def axisN (d : Design) (s : Segment) : Vec3 :=
  match s with
  | .line _ _ => Vec3.zero
  | .arc _ v _ => arcAxis (s.a d) v (s.b d)

/-- Squared arc radius |a − c|². -/
def radius2 (d : Design) (s : Segment) : Rat := (s.a d - s.center d).normSq

/-- Tangent at a point of the segment: `b − a` on a line, `n × (p − c)` on an arc. -/
def tangentAt (d : Design) (s : Segment) (p : Vec3) : Vec3 :=
  match s with
  | .line _ _ => s.b d - s.a d
  | .arc _ _ _ => Vec3.cross (s.axisN d) (p - s.center d)

end Segment

/-! ## Point to centreline -/

/-- Absolute value of a rational. -/
def rabs (q : Rat) : Rat := if q < 0 then -q else q

def clamp01 (t : Rat) : Rat := if t < 0 then 0 else if 1 < t then 1 else t

/-- Squared distance from `p` to the segment `a b` (exact). -/
def lineDist2 (p a b : Vec3) : Rat :=
  let u := b - a
  let w := p - a
  let uu := u.normSq
  if uu = 0 then w.normSq else
    let t := clamp01 (Vec3.dot w u / uu)
    (w - Vec3.smul t u).normSq

/-- Does `p` lie on the segment (within `onTol`)? Lines are decided exactly.
On an arc: yes within `onTol` of an end node; no if `p` is more than `onTol`
from both end nodes and from the whole circle; otherwise unknown. -/
def onPieceTri (d : Design) (p : Vec3) (s : Segment) : Tri :=
  let a := s.a d
  let b := s.b d
  match s with
  | .line _ _ => Tri.ofBool (decide (lineDist2 p a b ≤ onTol * onTol))
  | .arc _ _ _ =>
    if (p - a).normSq ≤ onTol * onTol ∨ (p - b).normSq ≤ onTol * onTol then .yes
    else
      let D := Interval.sqrt (p - s.center d).normSq
      let R := Interval.sqrt (s.radius2 d)
      if onTol < D.lo - R.hi ∨ onTol < R.lo - D.hi then .no else .unknown

/-- Does `p` lie on member `m`'s centreline (within `onTol`)? -/
def onMemberTri (d : Design) (p : Vec3) (m : Member) : Tri := Tri.any m.segments (onPieceTri d p)

/-! ## Tube surface extremes -/

/-- `k = √(1 − (t·e)²/|t|²)`: how far (as a fraction of the radius) the
cross-section circle normal to `t` reaches in direction `e`. -/
def crossK (e : Dir) (t : Vec3) : Interval :=
  let tt := t.normSq
  if tt = 0 then Interval.exact 1 else Interval.sqrt ((tt - (e.dot t) ^ 2) / tt)

/-- `e·p + ρ·k(e, t)`: the extreme in direction `e` of the circle of radius `ρ`
(either sign) centred at `p` and normal to `t`. -/
def edgeI (e : Dir) (ρ : Rat) (p t : Vec3) : Interval :=
  Interval.add (Interval.exact (e.dot p)) (Interval.scale ρ (crossK e t))

/-- Enclosure of `sup { e·p + ρ·k(e, tangent at p) | p on the segment }`. -/
def pieceSupI (d : Design) (e : Dir) (ρ : Rat) (s : Segment) : Interval :=
  let a := s.a d
  let b := s.b d
  match s with
  | .line _ _ =>
    Interval.add (Interval.exact (max (e.dot a) (e.dot b))) (Interval.scale ρ (crossK e (b - a)))
  | .arc _ _ _ =>
    let ea := edgeI e ρ a (s.tangentAt d a)
    let eb := edgeI e ρ b (s.tangentAt d b)
    let R := Interval.sqrt (s.radius2 d)
    -- The bend's circle reaches e·c + R·k(e, n) in direction e, where k(e, n) =
    -- √(1 − (e·n̂)²) is how much of e lies in the bend's plane (0 when the plane
    -- is normal to e); the tube adds at most |ρ|. `min` keeps this never wider
    -- than the plain e·c + R.
    let circleHi := e.dot (s.center d) + min R.hi (R.hi * (crossK e (s.axisN d)).hi) + rabs ρ
    ⟨max ea.lo eb.lo, max (max circleHi ea.hi) eb.hi⟩

/-- Max of a list of intervals (lo of maxima, hi of maxima). Empty: [0, 0],
matching `sSup ∅ = 0` in Mathlib. -/
def maxIs : List Interval → Interval
  | [] => Interval.exact 0
  | [I] => I
  | I :: Is => Interval.max I (maxIs Is)

/-- Enclosure of `sup { e·p + ρ·k(e, tangent) | (ρ, s) ∈ l, p on s }`: the
extreme over several pieces, each with its own tube radius `ρ`. -/
def pairsSupI (d : Design) (e : Dir) (l : List (Rat × Segment)) : Interval :=
  maxIs (l.map fun x => pieceSupI d e x.1 x.2)

/-- Tube radius (mm). -/
def Member.r (m : Member) : Rat := m.profile.od / 2

/-- A member's pieces paired with a radius-like weight. -/
def Member.pairs (ρ : Rat) (m : Member) : List (Rat × Segment) := m.segments.map (ρ, ·)

/-- All pieces of several members, each with that member's tube radius times `σ`. -/
def membersPairs (σ : Rat) (ms : List Member) : List (Rat × Segment) :=
  ms.flatMap fun m => m.pairs (σ * m.r)

/-- Highest point of the surfaces of `ms` (mm). -/
def topI (d : Design) (ms : List Member) : Interval := pairsSupI d .up (membersPairs 1 ms)

/-- Lowest point of the surfaces of `ms` (mm): −sup(−z·p + r·k). -/
def bottomI (d : Design) (ms : List Member) : Interval :=
  Interval.scale (-1) (pairsSupI d .down (membersPairs 1 ms))

/-- Lowest point of the top edges of `ms` (mm): −sup(−z·p − r·k). -/
def topEdgeMinI (d : Design) (ms : List Member) : Interval :=
  Interval.scale (-1) (pairsSupI d .down (membersPairs (-1) ms))

/-! ## Angles (exact tests; see `ChassisProofs/Bridge/Angle.lean`) -/

/-- Inclination from vertical of the side-view vector (dx, dz) is less than 10°. -/
def within10 (dx dz : Rat) : Bool :=
  let s := dx * dx + dz * dz
  decide (3 * (dx * dx) < dz * dz) && decide (3 * s ^ 3 < 4 * (dz * dz) * (dz * dz - 3 * (dx * dx)) ^ 2)

/-- Inclination from vertical of (dx, dz) is at most 10°. -/
def atMost10 (dx dz : Rat) : Bool :=
  let s := dx * dx + dz * dz
  decide (3 * (dx * dx) < dz * dz) && decide (3 * s ^ 3 ≤ 4 * (dz * dz) * (dz * dz - 3 * (dx * dx)) ^ 2)

/-- Inclination from vertical of (dx, dz) is less than 20°. -/
def within20 (dx dz : Rat) : Bool :=
  let s := dx * dx + dz * dz
  decide (3 * (dx * dx) < dz * dz) && decide (s ^ 3 < 4 * (dz * dz) * (dz * dz - 3 * (dx * dx)) ^ 2)

/-- The angle between two lines with directions `u`, `v` (non-zero) is at least 30°. -/
def lineAngleGe30 (u v : Vec3) : Bool :=
  decide (4 * (Vec3.dot u v) ^ 2 ≤ 3 * u.normSq * v.normSq)

/-- Inclination (degrees) of (dx, dz) from vertical, for messages only. -/
def inclinationDeg (dx dz : Rat) : Float :=
  Float.atan2 (Float.abs (ratToFloat dx)) (Float.abs (ratToFloat dz)) * 180 / 3.141592653589793

/-- Angle (degrees) between two lines, for messages only. -/
def lineAngleDeg (u v : Vec3) : Float :=
  let c := Float.abs (ratToFloat (Vec3.dot u v))
  let n := Float.sqrt (ratToFloat u.normSq * ratToFloat v.normSq)
  if n == 0 then 0 else Float.acos (if c / n > 1 then 1 else c / n) * 180 / 3.141592653589793

end Chassis
