import Fsae.Rules.Details.Basic
import Fsae.Rules.CockpitTemplates
import Fsae.Rules.Ground

/-!
# Calculations that the remaining detail rules read

Each is a number worked out from the drawing and the details. The conditions compare it with the rule's limit, and `Cond.decides` covers
the comparison. What the number means is this file's definition of it.
-/

namespace Fsae.Detail

def num (s n : String) : FieldUse := ⟨s, n, .number⟩
def nums (s : String) (ns : List String) : List FieldUse := ns.map (num s)

/-- The total of one field over a section; not known if an item leaves it out. -/
def totalOf (s n : String) : Expr := .calc s!"total {n} of {s}" [num s n] fun e =>
  (e.sect s).bind fun l => l.foldlM (fun a i => (numOf i n).map (a + ·)) 0

/-! ## V.1.4.1 ground clearance in one load case -/

def meanOf (l : List Rat) : Option Rat := match l with | [] => none | _ => some (l.foldl (· + ·) 0 / l.length)
def axleX (d : Design) (ps : List WheelPosition) : Option Rat := meanOf ((d.wheels.filter fun v => ps.contains v.position).map (·.center.x))
/-- Half of the wider track. -/
def halfTrack (d : Design) : Option Rat := (most (d.wheels.map fun v => max v.center.y (-v.center.y))).filter (0 < ·)

/-- The least height above the ground of any drawn box or tube, when the body at the front axle is `front` lower than at rest, at the rear
axle `rear` lower, `roll` lower still over the outer wheels (either side), and every part hangs `flex` lower. A tube's surface is taken
up to 0.3 mm lower than it is: `r (1 + s²)` for `r √(1 + s²)`, and `memberObs` rounds outward. A bend is taken as the box it puts round it. -/
def caseClearance (d : Design) (front rear roll flex : Rat) : Option Rat := do
  let g ← ground? d
  let xf ← axleX d [.FL, .FR]
  let xr ← axleX d [.RL, .RR]
  let h ← halfTrack d
  if xf ≤ xr then none else
  let pitch := (front - rear) / (xf - xr)
  let side := roll / h
  let low (v : Vec3) (r : Rat) : List Rat := [side, -side].map fun s =>
    v.z - r * (1 + pitch * pitch + s * s) - (rear + pitch * (v.x - xr) + s * v.y) - flex - g
  least ((memberObs d ++ d.parts.map fun p => Obs.box p.name p.min p.max).flatMap fun (o : Obs) => match o with
    | .ball _ a b r => low a r ++ low b r
    | .box _ lo hi => [lo.x, hi.x].flatMap fun x => [lo.y, hi.y].flatMap fun y => low ⟨x, y, lo.z⟩ 0)
def groundGap : Expr := .calc "least height of any drawn part above the ground" (nums "" ["frontAxleDropMm", "rearAxleDropMm", "rollDropMm", "flexMm"]) fun e => do
  caseClearance e.car (← numOf e.item "frontAxleDropMm") (← numOf e.item "rearAxleDropMm") (← numOf e.item "rollDropMm") (← numOf e.item "flexMm")

/-! ## V.3.3.4 the rim of the steering wheel: points round its outside, anticlockwise -/

def rim (label : String) (m : List (Rat × Rat) → Option Rat) : Expr := .calc label (nums "steeringWheelRim" ["xMm", "yMm"]) fun e => do
  m (← (← e.sect "steeringWheelRim").mapM fun i => do return (← numOf i "xMm", ← numOf i "yMm"))
def sidesOf (l : List (Rat × Rat)) : List ((Rat × Rat) × (Rat × Rat)) := l.zip (l.drop 1 ++ l.take 1)
def crossOf (a b p : Rat × Rat) : Rat := (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)
/-- Not negative exactly when every point is on the left of, or on, every side: then no part of the rim is concave. -/
def rimLeastTurn : Expr := rim "least turn of the rim" fun l => least ((sidesOf l).flatMap fun (a, b) => l.map (crossOf a b))
def spanOf (l : List Rat) : Option Rat := both (· - ·) (most l) (least l)
def rimWidth : Expr := rim "width of the rim" fun l => spanOf (l.map (·.1))
def rimHeight : Expr := rim "height of the rim" fun l => spanOf (l.map (·.2))
def rimArea : Expr := rim "area inside the rim" fun l => some (((sidesOf l).map fun (a, b) => a.1 * b.2 - b.1 * a.2).foldl (· + ·) 0 / 2)

/-! ## F.5.9.4 and F.6.3.4: how far below its hoop's top bend a brace meets the hoop -/

/-- Height of the lower end of the hoop's topmost bend; of its highest point if it has no bend. With equal bends left and right, the higher end. -/
def topBendLowerEnd (d : Design) (hoop : Role) : Option Rat :=
  let bends := (d.withRole hoop).flatMap fun m => m.segments.filterMap fun s =>
    if s.isArc then some (max (d.pos s.start).z (d.pos s.stop).z, min (d.pos s.start).z (d.pos s.stop).z) else none
  match most (bends.map (·.1)) with
  | some top => most ((bends.filter fun b => b.1 = top).map (·.2))
  | none => most ((ends d hoop).map (·.z))
/-- The most, over the braces, of (depth of the brace's upper end below that bend) less (one brace diameter). -/
def braceBelowBend (hoop brace : Role) (label : String) : Expr := .car label fun d => do
  let z ← topBendLowerEnd d hoop
  most (← (d.withRole brace).mapM fun m => do
    let top ← most ((m.segments.flatMap fun s => [d.pos s.start, d.pos s.stop]).map (·.z))
    return z - top - m.profile.od)

/-! ## T.1.1 and T.1.2: how far the templates go

`cockpitObstacles` lists the solid things in and round the cockpit as boxes: from `rearMm` to `frontMm` along the car, `bottomMm` to `topMm`
in height, and `innerMm` to `outerMm` sideways from the centreline (0 for a thing that crosses it), on either side or both. The templates
stay on the centreline and level, as the rules let them move only up, down, forward and back. A template that just touches passes.

Along one direction (height for T.1.1, distance forward for T.1.2) each obstacle blocks one open interval of places across it (fore and
aft for T.1.1, height for T.1.2), because both templates are convex. The free places are the gaps. The template can go on into a gap exactly
when that gap meets one it could already be in. Between the obstacles' ends nothing changes, so the ends and one place between each two are
enough. -/

structure Block where
  /-- Where the obstacle begins and ends along the way. Open: at either end it does not block. -/
  lo : Rat
  hi : Rat
  /-- The places across that it blocks. Open. -/
  a : Rat
  b : Rat

/-- The gaps left between open intervals, from −10 m to 10 m. -/
def gapsOf (l : List (Rat × Rat)) : List (Rat × Rat) :=
  let (out, c) := (l.mergeSort fun p q => decide (p.1 ≤ q.1)).foldl (fun (acc : List (Rat × Rat) × Rat) p =>
    (if acc.2 ≤ p.1 then acc.1 ++ [(acc.2, p.1)] else acc.1, max acc.2 p.2)) ([], -10000)
  if c ≤ 10000 then out ++ [(c, 10000)] else out
def gapsAt (bs : List Block) (t : Rat) : List (Rat × Rat) := gapsOf ((bs.filter fun b => b.lo < t ∧ t < b.hi).map fun b => (b.a, b.b))
def meet (p q : Rat × Rat) : Bool := decide (max p.1 q.1 ≤ min p.2 q.2)

/-- The ends of the obstacles between `t0` and `t1`, with `t0`, `t1` and one place between each two, in order from `t0`. -/
def stopsBetween (bs : List Block) (t0 t1 : Rat) : List Rat :=
  let l := ((t0 :: t1 :: bs.flatMap fun b => [b.lo, b.hi]).filter fun t => min t0 t1 ≤ t ∧ t ≤ max t0 t1).mergeSort (fun p q => decide (p ≤ q)) |>.eraseDups
  let l := if t0 ≤ t1 then l else l.reverse
  (l.zip (l.drop 1)).flatMap (fun (p, q) => [p, (p + q) / 2]) ++ l.drop (l.length - 1)

/-- How far along the way from `t0` to `t1` the template gets; `t0` if it cannot even start. `entry t` says which gaps it may enter from
outside at `t`. -/
def reachFrom (bs : List Block) (t0 t1 : Rat) (entry : Rat → Rat × Rat → Bool) : Rat :=
  ((stopsBetween bs t0 t1).foldl (fun (acc : List (Rat × Rat) × Rat) t =>
    let now := (gapsAt bs t).filter fun g => acc.1.any (meet g) || entry t g
    (now, if now.isEmpty then acc.2 else t)) ([], t0)).2

def obstacleKinds : List String := ["structure", "bodywork", "firewall", "seat", "pedalBox", "shifter", "control", "cable", "hose", "steeringWheel", "steeringColumn", "padding", "floor"]
def obstacleReads : List FieldUse := nums "cockpitObstacles" ["rearMm", "frontMm", "innerMm", "outerMm", "bottomMm", "topMm"] ++
  [⟨"cockpitObstacles", "kind", .word obstacleKinds⟩, ⟨"cockpitObstacles", "comesOutWithSteeringWheel", .flag⟩, ⟨"cockpitObstacles", "comesOutByHandFromTheSeat", .flag⟩]

/-- T.1.1.4: the steering wheel, column, seat and padding may be out, and a shifter that is part of the steering wheel. -/
def outForT11 (i : Item) : Option Bool := match wordOf i "kind" with
  | none => none
  | some "shifter" => flagOf i "comesOutWithSteeringWheel"
  | some k => some (["steeringWheel", "steeringColumn", "seat", "padding"].contains k)
/-- T.1.2.3: the steering wheel may be out, and padding that comes out by hand with the driver in the seat. -/
def outForT12 (i : Item) : Option Bool := match wordOf i "kind" with
  | none => none
  | some "padding" => flagOf i "comesOutByHandFromTheSeat"
  | some k => some (k == "steeringWheel")

/-- T.1.1: the template's front edge at x covers from 600 mm behind it, and is 400 mm wide there, 550 mm at 500 mm behind, 350 mm at 600 mm. -/
def t11Block (i : Item) : Option (List Block) := do
  let y ← numOf i "innerMm"
  let b : Block := ⟨← numOf i "bottomMm", ← numOf i "topMm",
    (← numOf i "rearMm") + (if y < 200 then 0 else (y - 200) * 500 / 75), (← numOf i "frontMm") + (if y < 175 then 600 else 775 - y)⟩
  return if y < 275 then [b] else []
/-- T.1.2: the template's front face at x is 7 mm ahead of its rear face, and its centre is at the height across. Its middle 50 mm do not count. -/
def t12Block (i : Item) : Option (List Block) := do
  let y := max 25 (← numOf i "innerMm")
  let h := min 175 (300 - y)
  let b : Block := ⟨← numOf i "rearMm", (← numOf i "frontMm") + 7, (← numOf i "bottomMm") - h, (← numOf i "topMm") + h⟩
  return if y < 175 ∧ 25 < (← numOf i "outerMm") then [b] else []
def blocksOf (e : Env) (out : Item → Option Bool) (f : Item → Option (List Block)) : Option (List Block) := do
  return (← (← e.sect "cockpitObstacles").mapM fun i => do if ← out i then return [] else f i).flatten

/-- T.1.1.2: 25 mm below the lowest point of the top of the Side Impact Structure, and no more than 320 mm above the frame's lowest point. -/
def t11Depth (d : Design) : Option Rat := (t11Setup d).map (·.1)
def t11Needed : Expr := .car "height the T.1.1 template must get down to" t11Depth

/-- The Front Hoop where it is highest: its rearmost and foremost surface there, and the underside of the tube. -/
def frontHoopTop (d : Design) : Option (Rat × Rat × Rat) := do
  let ps := (d.withRole .frontHoop).flatMap fun m => m.segments.flatMap fun s => [(d.pos s.start, m.profile.od / 2), (d.pos s.stop, m.profile.od / 2)]
  let z ← most (ps.map (·.1.z))
  let top := ps.filter fun p => p.1.z = z
  return (← least (top.map fun p => p.1.x - p.2), ← most (top.map fun p => p.1.x + p.2), ← least (top.map fun p => z - p.2))
def rearOfMainHoop (d : Design) : Option Rat := least ((ends d .mainHoop).map (·.x))

/-- The underside of the frame's lowest tube. -/
def underFrame (d : Design) : Option Rat := least (d.members.flatMap fun m => m.segments.flatMap fun s => [d.pos s.start, d.pos s.stop].map (·.z - m.profile.od / 2))

/-- The templates must go through the cockpit, and not round the car: T.1.1's stays ahead of the Main Hoop, and behind the Front Hoop while it
is higher than the underside of that hoop's top, and never wholly ahead of it; T.1.2's passes under the Front Hoop's top and above the underside of the frame. All of this is read from the frame. -/
def t11Reached : Expr := .calc "height the T.1.1 template gets down to" obstacleReads fun e => do
  let bs ← blocksOf e outForT11 t11Block
  let z ← t11Depth e.car
  let (front, _, under) ← frontHoopTop e.car
  let top := max under (max z (← most (z :: bs.map (·.hi)))) + 1
  let walls : List Block := [⟨z - 1, top + 1, -20000, (← rearOfMainHoop e.car) + 600⟩, ⟨under, top + 1, front, 20000⟩, ⟨z - 1, top + 1, front + 600, 20000⟩]
  return reachFrom (walls ++ bs) top z fun t _ => decide (t = top)
def t12Reached : Expr := .calc "place forward that the T.1.2 template gets to" (obstacleReads ++ nums "cockpitTest" ["steeringColumnRearMm", "rearmostPedalFaceMm"]) fun e => do
  let bs ← blocksOf e outForT12 t12Block
  let column ← numOf (← e.only "cockpitTest") "steeringColumnRearMm"
  let pedal ← numOf (← e.only "cockpitTest") "rearmostPedalFaceMm"
  let (rear, front, under) ← frontHoopTop e.car
  -- lowered in from above anywhere between the Main Hoop and the steering column
  let start ← rearOfMainHoop e.car
  if column < start ∨ pedal - 100 ≤ start then none else
  let low ← underFrame e.car
  return reachFrom (⟨rear, front + 7, under - 175, 20000⟩ :: ⟨start - 1, pedal, -20000, low + 175⟩ :: bs) start (pedal - 100) fun t g => decide (t ≤ column ∧ g.2 = 10000)

end Fsae.Detail
