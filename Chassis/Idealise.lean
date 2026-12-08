import Chassis.Design
import Chassis.WellFormed
import Chassis.Rules.Basic

/-!
# Input assumptions A-LATERAL-PLANE and A-FRONT-PLANE

Fusion writes coordinates as shortest round-tripping decimals. A bend that, in
the CAD model, lies in a plane containing the lateral (y) direction, such as a
hoop's corner bend when the hoop leans, can arrive about 10⁻¹⁴ mm off that
plane. In side view the bend is then a very thin ellipse instead of a line.
Where the tube runs laterally, its side-view tangent is about 10⁻¹⁴ long and
points wherever the rounding put it. A side-view angle rule (F.5.8.3, F.5.7.6)
then cannot be decided for that bend, and under a literal reading it can even
fail.

`lateralSnap` (A-LATERAL-PLANE) moves the via point of each such bend onto the
plane through its two end nodes that contains the lateral direction, but only
if the via point is at most `bendPlaneTol` (10⁻⁹ mm) off that plane. No node
moves and lines are untouched.

The same rounding leaves a hoop that is vertical in side view with nodes a few
10⁻¹³ mm off its front-view plane x = x0 (node positions come from whichever
tube end the exporter merged first). The side-view position of a hoop's top
(F.5.6.4) is only formalised for a hoop exactly in such a plane. `frontSnap`
(A-FRONT-PLANE) moves a hoop's centreline points (segment end nodes and bend
via points) onto x = x0, x only, when all of them are within `bendPlaneTol` of
it. A moved node can be shared with other members, which then move too.

`idealise` applies A-FRONT-PLANE to the Main Hoop and the Front Hoop, then
A-LATERAL-PLANE. `ChassisProofs/Idealise.lean` proves that each step moves
points by at most `bendPlaneTol` and changes nothing else (`frontSnap_close`,
`lateralSnap_close`, `idealise_close`), that every bend A-LATERAL-PLANE moves
ends up exactly in a plane containing the lateral direction
(`idealiseSeg_lateral`), and that the reported distances are the real moves
(`bendMoves_moved2`).

What is *assumed* is that the moved geometry is the one the designer meant.
`chassis-check` uses the idealised design only for a rule whose verdict it
changes, and marks that rule with the assumptions that moved anything.
`--strict` turns the idealisation off.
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
def lateralSnap (d : Design) : Design :=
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

/-- Every bend `lateralSnap` moves, in design order. -/
def bendMoves (d : Design) : List BendMove :=
  d.members.flatMap fun m => m.segments.zipIdx.filterMap fun p => segMove d m p.2 p.1

/-! ## Input assumption A-FRONT-PLANE -/

def frontPlaneId : String := "A-FRONT-PLANE"

def frontPlaneStatement : String :=
  "a Main Hoop or Front Hoop whose centreline points (its segments' end nodes and bend via points) all lie " ++
  "within 1e-9 mm of one front-view plane x = x0 is taken to lie in that plane, and those points are moved " ++
  "onto it (x only); x0 is the x most of them already have"

/-- Node indices of the segment ends of the members with role `r`. -/
def roleNodeIdxs (d : Design) (r : Role) : List Nat :=
  (d.withRole r).flatMap fun m => m.segments.flatMap fun s => [s.start, s.stop]

/-- Via points of the bends of the members with role `r`. -/
def roleVias (d : Design) (r : Role) : List Vec3 :=
  (d.withRole r).flatMap fun m => m.segments.filterMap fun s => match s with
    | .arc _ v _ => some v
    | .line _ _ => none

/-- The x of every centreline point A-FRONT-PLANE looks at. -/
def roleXs (d : Design) (r : Role) : List Rat :=
  (roleNodeIdxs d r).map (fun i => (d.pos i).x) ++ (roleVias d r).map (·.x)

/-- The most common value; ties go to the smallest. -/
def modeRat (xs : List Rat) : Option Rat :=
  xs.foldl (fun best x => match best with
    | none => some x
    | some b =>
      let c := xs.count x
      let cb := xs.count b
      if cb < c ∨ (cb = c ∧ x < b) then some x else some b) none

def withinTol (x x0 : Rat) : Bool := decide ((x - x0) * (x - x0) ≤ bendPlaneTol * bendPlaneTol)

/-- The plane x = x0 that A-FRONT-PLANE moves role `r`'s points onto, when every
point is within `bendPlaneTol` of it and some point is not already on it. -/
def frontPlaneX? (d : Design) (r : Role) : Option Rat :=
  let xs := roleXs d r
  match modeRat xs with
  | none => none
  | some x0 => if xs.all (withinTol · x0) && xs.any (· != x0) then some x0 else none

def snapNode (idxs : List Nat) (x0 : Rat) (i : Nat) (n : Node) : Node :=
  if idxs.contains i then { n with pos := { n.pos with x := x0 } } else n

def snapSegX (x0 : Rat) : Segment → Segment
  | .line i j => .line i j
  | .arc i v j => .arc i { v with x := x0 } j

/-- A-FRONT-PLANE for the members with role `r`. -/
def frontSnap (d : Design) (r : Role) : Design :=
  match frontPlaneX? d r with
  | none => d
  | some x0 =>
    { d with nodes := d.nodes.mapIdx (snapNode (roleNodeIdxs d r) x0),
             members := d.members.map fun m =>
               if m.role == r then { m with segments := m.segments.map (snapSegX x0) } else m }

/-- What A-FRONT-PLANE did to one hoop. -/
structure FrontMove where
  role : Role
  x : Rat
  /-- Nodes and via points moved. -/
  points : Nat
  /-- Largest squared move (mm²). -/
  moved2 : Rat
  deriving Repr, Inhabited

def frontMove? (d : Design) (r : Role) : Option FrontMove :=
  (frontPlaneX? d r).map fun x0 =>
    let nodes := ((roleNodeIdxs d r).eraseDups.map (fun i => (d.pos i).x)).filter (· != x0)
    let vias := ((roleVias d r).map (·.x)).filter (· != x0)
    let moved := nodes ++ vias
    { role := r, x := x0, points := moved.length,
      moved2 := moved.foldl (fun acc x => if acc < (x - x0) * (x - x0) then (x - x0) * (x - x0) else acc) 0 }

/-- A-FRONT-PLANE for the Main Hoop, then the Front Hoop. -/
def frontSnapHoops (d : Design) : Design := frontSnap (frontSnap d .mainHoop) .frontHoop

def frontMoves (d : Design) : List FrontMove :=
  (frontMove? d .mainHoop).toList ++ (frontMove? (frontSnap d .mainHoop) .frontHoop).toList

/-! ## Input assumption A-LEVEL-TUBE -/

def levelTubeId : String := "A-LEVEL-TUBE"

def levelTubeStatement : String :=
  "a straight structural tube whose two ends differ in height by at most 1e-9 mm is taken to be level: its " ++
  "end nodes, with every node joined to them through such tubes, are moved to one height z0 (z only), when " ++
  "every one of them is within 1e-9 mm of it; z0 is the z most of them already have"

/-- Straight structural tube pieces whose two ends are within the tolerance in height. -/
def levelEdges (d : Design) : List (Nat × Nat) :=
  (d.members.filter (·.isStructural)).flatMap fun m => m.segments.filterMap fun s => match s with
    | .line i j => if withinTol (d.pos i).z (d.pos j).z then some (i, j) else none
    | .arc .. => none

def growLevel (es : List (Nat × Nat)) (c : List Nat) : List Nat :=
  (c ++ es.filterMap fun (i, j) => if c.contains i then some j else if c.contains j then some i else none).eraseDups

/-- The nodes joined to `c` through `es`. -/
def closeLevel (es : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, c => c
  | k + 1, c => let c' := growLevel es c; if c'.length = c.length then c else closeLevel es k c'

/-- The height A-LEVEL-TUBE moves node `i` to, if any. -/
def levelZ? (d : Design) (es : List (Nat × Nat)) (i : Nat) : Option Rat :=
  if !es.any (fun (a, b) => a == i || b == i) then none else
  let zs := (closeLevel es (2 * es.length + 1) [i]).map fun j => (d.pos j).z
  match modeRat zs with
  | none => none
  | some z0 => if zs.all (withinTol · z0) && zs.any (· != z0) then some z0 else none

/-- Move node `n` to height `z0`, only if it is within the tolerance of it. -/
def levelNode (z? : Option Rat) (n : Node) : Node :=
  match z? with
  | some z0 => if withinTol n.pos.z z0 then { n with pos := { n.pos with z := z0 } } else n
  | none => n

/-- A-LEVEL-TUBE: nodes move in z only; nothing else changes. -/
def levelSnap (d : Design) : Design :=
  let es := levelEdges d
  { d with nodes := d.nodes.mapIdx fun i n => levelNode (levelZ? d es i) n }

/-- What A-LEVEL-TUBE did at one height. -/
structure LevelMove where
  z : Rat
  /-- Nodes moved. -/
  nodes : Nat
  /-- Largest squared move (mm²). -/
  moved2 : Rat
  deriving Repr, Inhabited

def levelMoves (d : Design) : List LevelMove :=
  let es := levelEdges d
  let moved := (List.range d.nodes.length).filterMap fun i =>
    (levelZ? d es i).bind fun z0 =>
      if (d.pos i).z != z0 && withinTol (d.pos i).z z0 then some (z0, ((d.pos i).z - z0) * ((d.pos i).z - z0))
      else none
  (moved.map (·.1)).eraseDups.map fun z0 =>
    let at_ := moved.filter (·.1 == z0)
    { z := z0, nodes := at_.length, moved2 := at_.foldl (fun acc m => if acc < m.2 then m.2 else acc) 0 }

/-- The input assumptions in order: A-FRONT-PLANE, A-LEVEL-TUBE, A-LATERAL-PLANE. -/
def idealise (d : Design) : Design := lateralSnap (levelSnap (frontSnapHoops d))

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
