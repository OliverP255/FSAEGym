import Fsae.Rules.Steering

/-!
# V.3.2.4.a inside the rim: links and hoses that end at a front wheel

A link's outer end is inside the rim, so it is not clear of the solid cylinder of `Fsae.Rules.Steering`. Here the wheel is the boxes of its
rim and tyre, turned on the axle by any angle. Its hollow is the round space about the axle, open to the inboard side, that none of them
reaches into. The link moves
too (A-LINK-MOTION): with one end on the car and one on the wheel, each point moves by its share of what each end moves.

Method. Seen from the wheel, a point q of the link is at o + R⁻¹(v) + λ(P − o), where λ is its share, P the end at the wheel, R the turn
about the steering axis through o, and v = (q − o) − λ(P − o) − (1 − λ)(h·e_z − r·e_y) for the wheel raised by h and the rack moved by r.
This is affine in each of q.x, q.y, q.z, h and r, and over a step of the turn it stays in the triangle of three rational images. A
hollow is convex. So the corners show the whole box, over the whole step.
-/

namespace Fsae

/-! ## The hollow -/

/-- The points about the axle with s·y below `Y` and, unless `r2` is none, nearer the axle than √r2. -/
structure Hollow where
  Y : Rat
  r2 : Option Rat

def Hollow.has (c : Vec3) (s : Rat) (z : Hollow) (p : Vec3) : Bool :=
  decide (s * p.y < z.Y) && match z.r2 with
    | none => true
    | some r2 => decide ((p.x - c.x) ^ 2 + (p.z - c.z) ^ 2 < r2)

/-- 1 at the left wheel, −1 at the right: s·y grows outboard. -/
def outSide (c : Vec3) : Rat := if 0 ≤ c.y then 1 else -1

/-- Distance of m from the interval. -/
def gapTo (lo hi m : Rat) : Rat := max 0 (max (lo - m) (m - hi))

def innerY (s : Rat) (b : Box) : Rat := min (s * b.lo.y) (s * b.hi.y)
def axleGap2 (c : Vec3) (b : Box) : Rat := gapTo b.lo.x b.hi.x c.x ^ 2 + gapTo b.lo.z b.hi.z c.z ^ 2

/-- No point of the wheel is in the hollow, however far it has turned on its axle: every box of the rim and tyre is outside it. -/
def Hollow.free (c : Vec3) (s : Rat) (bs : List Box) (z : Hollow) : Bool :=
  bs.all fun b => decide (z.Y ≤ innerY s b) || match z.r2 with
    | none => false
    | some r2 => decide (r2 ≤ axleGap2 c b)

/-- `Hollow.free`, with each box's inner side and its distance from the axle already worked out. -/
def Hollow.freeOf (ds : List (Rat × Rat)) (z : Hollow) : Bool :=
  ds.all fun q => decide (z.Y ≤ q.1) || match z.r2 with
    | none => false
    | some r2 => decide (r2 ≤ q.2)

/-- The space inboard of the wheel the layout has, and for each depth at which the hollow gets narrower the hollow up to there. -/
def hollows (sc : SteerCorner) (bs : List Box) : List Hollow :=
  let s := outSide sc.c
  let ds := (bs.map fun b => (innerY s b, axleGap2 sc.c b)).mergeSort fun a b => decide (a.1 ≤ b.1)
  let go := ds.foldl (fun (acc : List Hollow × Option Rat) (y, g) => match acc.2 with
    | none => (acc.1, some g)
    | some m => if g < m then (⟨y, some m⟩ :: acc.1, some g) else acc) ([], none)
  (⟨s * sc.c.y - sc.W / 2, none⟩ :: go.1.reverse).filter (·.freeOf ds)

/-! ## The motion of a link -/

/-- How a part with one end on the car and one at the wheel moves: a point's share of the wheel end's motion is `g`·q + `g0`. -/
structure LinkMotion where
  g : Vec3
  g0 : Rat
  /-- The end at the wheel, or a point on the steering axis if the turn does not move that end. -/
  P : Vec3
  /-- The tie rod's end on the rack, which moves along y so that the rod keeps its length. -/
  rack : Option Vec3

def LinkMotion.share (m : LinkMotion) (q : Vec3) : Rat := m.g.dot q + m.g0

/-- To the nearest 2⁻²⁰ below, so that the arithmetic stays short: a share changes by less than 0.001 over a metre. -/
def _root_.Fsae.Vec3.rounded (v : Vec3) : Vec3 :=
  let f (x : Rat) : Rat := ((x * 2 ^ 20).floor : Rat) / 2 ^ 20
  ⟨f v.x, f v.y, f v.z⟩

/-- The motion of a part whose ends are at `fixed` (one pivot, or two on the axis it swings about) and at `B`. -/
def linkMotion (fixed : List Vec3) (B P : Vec3) (rack : Bool) : Option LinkMotion :=
  let mk (A d : Vec3) : Option LinkMotion :=
    if d.normSq = 0 then none
    else let g := (Vec3.smul (1 / d.normSq) d).rounded
         some ⟨g, -(g.dot A), P, if rack then some A else none⟩
  match fixed with
  | [A] => mk A (B - A)
  | [A, A'] => let e := A' - A
               if e.normSq = 0 || rack then none
               else mk A ((B - A) - Vec3.smul ((B - A).dot e / e.normSq) e)
  | _ => none

/-- The rows of the matrix that turns back by the image (a, b) of the turn (`turnBack_eq`). -/
structure Turn where
  x : Vec3
  y : Vec3
  z : Vec3

def turnBack (k : Vec3) (a b : Rat) : Turn := ⟨arcLin k a b ex3, arcLin k a b ey3, arcLin k a b ez3⟩
def Turn.app (t : Turn) (v : Vec3) : Vec3 := ⟨t.x.dot v, t.y.dot v, t.z.dot v⟩

/-- Where the wheel sees the point q, turned back by t. -/
def seenFrom (sc : SteerCorner) (m : LinkMotion) (t : Turn) (h r : Rat) (q : Vec3) : Vec3 :=
  let l := m.share q
  let w := Vec3.smul l (m.P - sc.o)
  sc.o + t.app (q - sc.o - w - Vec3.smul (1 - l) ⟨0, -r, h⟩) + w

/-! ## The rack -/

/-- At or below √X, for X ≥ 0. -/
def sqrtDown (X : Rat) : Rat :=
  let s := sqrtUp X - 1 / 2 ^ 9
  if 0 ≤ s ∧ s ^ 2 ≤ X then s else 0

/-- Largest and smallest square on the interval. -/
def sqHi (a b : Rat) : Rat := max (a ^ 2) (b ^ 2)
def sqLo (a b : Rat) : Rat := if 0 ≤ a then a ^ 2 else if b ≤ 0 then b ^ 2 else 0

def min3 (a b c : Rat) : Rat := min (min a b) c
def max3 (a b c : Rat) : Rat := max (max a b) c

/-- Bounds on the rack's place over a step: the rod's outer end is between the bounds of its three images, and the length is kept. -/
def rackRange (sc : SteerCorner) (m : LinkMotion) (u1 u2 : Rat) : Rat × Rat :=
  match m.rack with
  | none => (0, 0)
  | some A =>
    let s := if A.y ≤ m.P.y then (1 : Rat) else -1
    let D (a b : Rat) : Vec3 := sc.o + arcLin sc.k a b (m.P - sc.o) - A
    let D1 := D u1 u1
    let D2 := D u2 u2
    let D3 := D u1 u2
    let xl := min3 D1.x D2.x D3.x
    let xh := max3 D1.x D2.x D3.x
    let zl := min3 D1.z D2.z D3.z + sc.hlo
    let zh := max3 D1.z D2.z D3.z + sc.hhi
    let yl := min3 (s * D1.y) (s * D2.y) (s * D3.y)
    let yh := max3 (s * D1.y) (s * D2.y) (s * D3.y)
    let L := (m.P - A).normSq
    let tl := sqrtDown (L - sqHi xl xh - sqHi zl zh)
    let th := sqrtUp (L - sqLo xl xh - sqLo zl zh)
    let a := s * (yl - th)
    let b := s * (yh - tl)
    (min a b, max a b)

/-! ## The check -/

def boxCorners (b : Box) : List Vec3 :=
  [b.lo.x, b.hi.x].flatMap fun x => [b.lo.y, b.hi.y].flatMap fun y => [b.lo.z, b.hi.z].map fun z => ⟨x, y, z⟩

def turnsOf (sc : SteerCorner) (u1 u2 : Rat) : List Turn := [(u1, u1), (u2, u2), (u1, u2)].map fun (a, b) => turnBack sc.k a b

/-- The two ends, or the one. -/
def endsOf (a b : Rat) : List Rat := if a = b then [a] else [a, b]

/-- The greatest value of `f` on the points. -/
def mostOf (f : Vec3 → Rat) : List Vec3 → Rat
  | [] => 0
  | p :: ps => ps.foldl (fun m q => max m (f q)) (f p)

def axleDist2 (c p : Vec3) : Rat := (p.x - c.x) ^ 2 + (p.z - c.z) ^ 2

/-- Points at most this far outboard and this far from the axle are in the hollow. -/
def Hollow.holds (z : Hollow) (y d2 : Rat) : Bool :=
  decide (y < z.Y) && match z.r2 with
    | none => true
    | some r2 => decide (d2 < r2)

/-- Over the step the whole box, as it moves, is in one hollow. -/
def stepInside (sc : SteerCorner) (zs : List Hollow) (m : LinkMotion) (ts : List Turn) (rs : Rat × Rat) (b : Box) : Bool :=
  let s := outSide sc.c
  let hs := endsOf sc.hlo sc.hhi
  let rs := endsOf rs.1 rs.2
  let ps := (boxCorners b).flatMap fun q => hs.flatMap fun h => rs.flatMap fun r => ts.map fun t => seenFrom sc m t h r q
  let y := mostOf (fun p => s * p.y) ps
  let d2 := mostOf (axleDist2 sc.c) ps
  zs.any (·.holds y d2)

def joinTwo (a b : Box) : Box :=
  ⟨a.name, ⟨min a.lo.x b.lo.x, min a.lo.y b.lo.y, min a.lo.z b.lo.z⟩, ⟨max a.hi.x b.hi.x, max a.hi.y b.hi.y, max a.hi.z b.hi.z⟩⟩

/-- The boxes that `f` does not hold for. It is tried on the box round them all, then on the halves, down to single boxes. -/
def notHeld (f : Box → Bool) : Nat → List Box → List Box
  | _, [] => []
  | 0, bs => bs.filter fun b => !f b
  | n + 1, b :: bs =>
    if f (bs.foldl joinTwo b) then []
    else if bs.isEmpty then [b]
    else notHeld f n ((b :: bs).take ((bs.length + 1) / 2)) ++ notHeld f n ((b :: bs).drop ((bs.length + 1) / 2))

/-- Rounded outward to 2⁻²⁰, so that the arithmetic stays short. -/
def roundUp (x : Rat) : Rat := ((x * 2 ^ 20).ceil : Rat) / 2 ^ 20

/-- Steps that cover the turn between the stops: more for a tie rod, whose rack is bounded step by step. -/
def hollowSteps (m : LinkMotion) : Nat := if m.rack.isSome then 15 else 7

def hollowUs (sc : SteerCorner) (m : LinkMotion) : List Rat :=
  let n := hollowSteps m
  gridQ (-roundUp (uRight sc)) (roundUp ((roundUp (uLeft sc) + roundUp (uRight sc)) / (n + 1))) (n + 1)

def stepsInside (sc : SteerCorner) (zs : List Hollow) (m : LinkMotion) (bs : List Box) : List Rat → Bool
  | u1 :: u2 :: rest =>
    decide (u1 < u2 ∧ 0 < 1 + u1 * u2 * sc.k.normSq) &&
      (let rs := rackRange sc m u1 u2
       let ts := turnsOf sc u1 u2
       (notHeld (stepInside sc zs m ts rs) 13 bs).isEmpty) && stepsInside sc zs m bs (u2 :: rest)
  | _ => true

/-- From one end of the link to the other, so that neighbours are together. -/
def alongY (bs : List Box) : List Box := bs.mergeSort fun a b => decide (a.lo.y ≤ b.lo.y)

/-- `linkClear`, with the wheel's hollows given. -/
def linkClearIn (sc : SteerCorner) (zs : List Hollow) (m : LinkMotion) (bs : List Box) : Bool :=
  stepsInside sc zs m (alongY bs) (hollowUs sc m)

/-- The boxes `bs` of a part that moves as `m` stay clear of the wheel, whose rim and tyre are in the boxes `wheel`. -/
def linkClear (sc : SteerCorner) (wheel : List Box) (m : LinkMotion) (bs : List Box) : Bool :=
  linkClearIn sc (hollows sc wheel) m bs

/-- The boxes not shown clear in some step, for the report. -/
def linkBlocked (sc : SteerCorner) (zs : List Hollow) (m : LinkMotion) (bs : List Box) : List Box :=
  let us := hollowUs sc m
  let steps := (us.zip (us.drop 1)).map fun (a, b) => (turnsOf sc a b, rackRange sc m a b)
  steps.foldl (fun bad (ts, rs) => bad ++ notHeld (stepInside sc zs m ts rs) 13 ((alongY bs).filter fun b => !bad.any fun c => c.lo == b.lo && c.hi == b.hi)) []

end Fsae
