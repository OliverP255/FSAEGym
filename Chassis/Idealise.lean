import Chassis.Design
import Chassis.WellFormed

/-!
# Input assumption A-LATERAL-PLANE

Fusion writes coordinates as shortest round-tripping decimals. A bend that, in
the CAD model, lies in a plane containing the lateral (y) direction, such as a
hoop's corner bend when the hoop leans, can arrive about 10⁻¹⁴ mm off that
plane. In side view the bend is then a very thin ellipse instead of a line.
Where the tube runs laterally, its side-view tangent is about 10⁻¹⁴ long and
points wherever the rounding put it. A side-view angle rule (F.5.8.3, F.5.7.6)
then cannot be decided for that bend, and under a literal reading it can even
fail.

`idealise` moves the via point of each such bend onto the plane through its two
end nodes that contains the lateral direction, but only if the via point is at
most `bendPlaneTol` (10⁻⁹ mm) off that plane. Nothing else changes: no node
moves, lines are untouched, and so is every other part of the design.
`ChassisProofs/Idealise.lean` proves:

* `idealise_close`: the idealised design differs from the exported one only in
  arc via points, each moved by at most `bendPlaneTol`;
* `idealiseSeg_lateral`: every moved bend's rotation axis has y = 0 exactly, so
  its plane contains the lateral direction;
* `bendMoves_moved2`: each recorded move's distance is the distance the via
  point actually moved.

What is *assumed* is that the moved geometry is the one the designer meant.
`chassis-check` uses the idealised design only for a rule whose verdict it
changes, and marks that rule as depending on A-LATERAL-PLANE. `--strict`
turns the idealisation off.
-/

namespace Chassis

/-- The largest via-point offset (mm) that A-LATERAL-PLANE removes. That is
about 10⁵ times the rounding seen in Fusion exports, and far below any
manufacturing tolerance. -/
def bendPlaneTol : Rat := 1 / 1000000000

def lateralPlaneId : String := "A-LATERAL-PLANE"

def lateralPlaneStatement : String :=
  "a bend whose via point is within 1e-9 mm of the plane through its two end nodes that contains " ++
  "the lateral (y) direction is taken to lie in that plane, and its via point is moved onto it"

/-- Normal of the plane through `a` and `b` that contains the lateral direction:
`(b − a) × ŷ`. It is zero when `b − a` is itself lateral, and then that plane is
not unique. -/
def lateralNormal (a b : Vec3) : Vec3 := ⟨-(b.z - a.z), 0, b.x - a.x⟩

/-- `(v − a) · n`: the via point's signed offset from that plane, times `|n|`.
It equals the y component of the arc axis `(v − a) × (b − a)`. -/
def lateralOffsetNum (a v b : Vec3) : Rat := Vec3.dot (v - a) (lateralNormal a b)

/-- Squared distance (mm²) from `v` to that plane; 0 when the plane is not unique. -/
def lateralOffset2 (a v b : Vec3) : Rat :=
  let n2 := (lateralNormal a b).normSq
  if n2 = 0 then 0 else lateralOffsetNum a v b * lateralOffsetNum a v b / n2

/-- Does A-LATERAL-PLANE move this bend? Yes when the plane is unique, the via
point is off it, and it is off by at most `bendPlaneTol` (exact comparison). -/
def snapsTo (a v b : Vec3) : Bool :=
  let n2 := (lateralNormal a b).normSq
  let k := lateralOffsetNum a v b
  decide (n2 ≠ 0) && decide (k ≠ 0) && decide (k * k ≤ bendPlaneTol * bendPlaneTol * n2)

/-- `v` projected onto the plane: `v − ((v − a)·n / |n|²) n`. -/
def snapVia (a v b : Vec3) : Vec3 :=
  let n := lateralNormal a b
  v - Vec3.smul (lateralOffsetNum a v b / n.normSq) n

def idealiseSeg (d : Design) : Segment → Segment
  | .line i j => .line i j
  | .arc i v j =>
    if snapsTo (d.pos i) v (d.pos j) then .arc i (snapVia (d.pos i) v (d.pos j)) j else .arc i v j

/-- The design with A-LATERAL-PLANE applied to every bend. -/
def idealise (d : Design) : Design :=
  { d with members := d.members.map fun m => { m with segments := m.segments.map (idealiseSeg d) } }

/-- One bend that A-LATERAL-PLANE moves. -/
structure BendMove where
  member : String
  segment : Nat
  fromNode : String
  toNode : String
  /-- Squared distance (mm²) the via point moves. -/
  moved2 : Rat
  deriving Repr, Inhabited

def segMove (d : Design) (m : Member) (j : Nat) : Segment → Option BendMove
  | .line _ _ => none
  | .arc i v k =>
    if snapsTo (d.pos i) v (d.pos k) then
      some { member := m.id, segment := j, fromNode := d.nodeName i, toNode := d.nodeName k,
             moved2 := lateralOffset2 (d.pos i) v (d.pos k) }
    else none

/-- Every bend `idealise` moves, in design order. -/
def bendMoves (d : Design) : List BendMove :=
  d.members.flatMap fun m => m.segments.zipIdx.filterMap fun p => segMove d m p.2 p.1

/-! ## Messages -/

def pow10 (e : Int) : Rat :=
  if 0 ≤ e then ((10 ^ e.toNat : Nat) : Rat) else 1 / ((10 ^ (-e).toNat : Nat) : Rat)

/-- The exponent `e` with `10^(2e) ≤ q < 10^(2e+2)`, for `q > 0`. -/
def sqrtExp10 (q : Rat) : Int := Id.run do
  let mut e : Int := 0
  for _ in [0:400] do
    if q < pow10 (2 * e) then e := e - 1
    else if pow10 (2 * e + 2) ≤ q then e := e + 1
  return e

/-- `√q ≈ s · 10^k` with `s` an integer of `p` digits (rounded down), for `q > 0`. -/
def sqrtSci (q : Rat) (p : Nat) : Nat × Int :=
  let e := sqrtExp10 q
  let s := Nat.sqrt (q * pow10 (2 * ((p : Int) - 1) - 2 * e)).floor.toNat
  (s, e - (p : Int) + 1)

/-- `√q` in scientific notation to two significant figures, rounded down, e.g.
"7.8e-15". For messages only. -/
def fmtSqrtSci (q : Rat) : String :=
  if q ≤ 0 then "0" else
    let (s, k) := sqrtSci q 2
    s!"{s / 10}.{s % 10}e{k + 1}"

def BendMove.label (b : BendMove) : String := s!"{b.member} {b.fromNode}->{b.toNode}"

end Chassis
