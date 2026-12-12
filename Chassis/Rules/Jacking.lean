import Chassis.Rules.Bodywork

/-!
# VE.2.1.2 Jacking Point; IC.7.2.2 Exhaust Outlet

Readings (recommended, stated in the report):

* The Jacking Point tube is the one frame member with a single straight segment
  whose envelope is the `jackingPoint` box: centreline at the box's x and z
  centre, OD equal to the box's x and z size, y range covering the box's.
* d: its centreline runs along y (lateral, perpendicular to the centreline).
* e: round, 25 ≤ OD ≤ 30 (steel or aluminium: the only materials in the model).
* h: its lowest point (centre z − OD/2) is at least 75 above the ground (z = 0).
* f: some 280 mm of its length has nothing below it: no drawn part or point, and
  no other frame tube (taken as its centreline swept by a ball of its radius,
  which contains the tube), meets the open region under the tube's x span
  (|x − x_c| < r, z < z_c) over those 280 mm. Only passes are claimed.
* g: some 300 mm of its length has nothing behind it: nothing meets the open
  region x < x_c, |z − z_c| < r over those 300 mm. Only passes are claimed.
* i: pivoting the car about the front tyres' contact line (front wheel centre x,
  z = 0) until the tube's bottom is 200 above the ground, every rear tyre at its
  full-droop centre height (suspension.json wheelZFullDroop, same x) stays above
  the ground. Decided exactly.
* IC.7.2.2.a: every exhaustOutlet point is at most 450 aft of every rear wheel
  centre (x ≥ x_rear − 450); b: at most 600 above the ground.
-/

namespace Chassis

/-! ## The Jacking Point tube -/

structure JackTube where
  m : Member
  x : Rat
  z : Rat
  ya : Rat
  yb : Rat

def JackTube.r (t : JackTube) : Rat := t.m.r

def jackBox? (d : Design) : Option Part :=
  match partsWith d .jackingPoint with
  | [p] => some p
  | _ => none

def jackMatch (d : Design) (b : Part) (m : Member) : Option JackTube :=
  match m.segments with
  | [.line i j] =>
    let a := d.pos i
    let c := d.pos j
    if a.x = c.x ∧ a.z = c.z ∧ a.y ≠ c.y ∧ 2 * a.x = b.min.x + b.max.x ∧ 2 * a.z = b.min.z + b.max.z ∧
       m.profile.od = b.max.x - b.min.x ∧ m.profile.od = b.max.z - b.min.z ∧
       min a.y c.y ≤ b.min.y ∧ b.max.y ≤ max a.y c.y
    then some ⟨m, a.x, a.z, min a.y c.y, max a.y c.y⟩ else none
  | _ => none

def jack? (d : Design) : Option JackTube :=
  match jackBox? d with
  | some b => match d.members.filterMap (jackMatch d b) with
    | [t] => some t
    | _ => none
  | none => none

def noJack : Finding :=
  { subject := "jacking point", verdict := .unknown,
    detail := "needs one jackingPoint box that is the envelope of exactly one straight frame member along y" }

/-! ## d, e, h -/

def VE_2_1_2_d : CheckEntry where
  id := "VE.2.1.2.d"
  statement := "the Jacking Point tube's centreline runs along y (lateral, perpendicular to the vehicle centreline)"
  decide d := match jack? d with
    | some _ => .yes
    | none => .unknown
  explain d := match jack? d with
    | some t =>
      [{ subject := t.m.id, verdict := .yes,
         detail := s!"straight along y at x = {fmt3 t.x}, z = {fmt3 t.z}, y {fmt3 t.ya}..{fmt3 t.yb}" }]
    | none => [noJack]

def VE_2_1_2_e : CheckEntry where
  id := "VE.2.1.2.e"
  statement := "the Jacking Point tube is round with an OD of 25 to 30 mm (steel or aluminium)"
  decide d := match jack? d with
    | some t => Tri.ofBool (decide (25 ≤ t.m.profile.od ∧ t.m.profile.od ≤ 30 ∧ t.m.profile.shape = .round))
    | none => .unknown
  explain d := match jack? d with
    | some t =>
      [{ subject := t.m.id,
         verdict := Tri.ofBool (decide (25 ≤ t.m.profile.od ∧ t.m.profile.od ≤ 30 ∧ t.m.profile.shape = .round)),
         detail := s!"OD {fmt3 t.m.profile.od} mm (25 to 30), " ++
           (if t.m.profile.shape = .round then "round" else "not round"),
         value := some (ratF t.m.profile.od), unit := "mm" }]
    | none => [noJack]

def VE_2_1_2_h : CheckEntry where
  id := "VE.2.1.2.h"
  statement := "the bottom of the Jacking Point tube is at least 75 mm above the ground"
  decide d := match jack? d with
    | some t => Tri.ofBool (decide (75 ≤ t.z - t.r))
    | none => .unknown
  explain d := match jack? d with
    | some t =>
      [{ subject := t.m.id, verdict := Tri.ofBool (decide (75 ≤ t.z - t.r)),
         detail := s!"bottom z = {fmt3 (t.z - t.r)} mm (min 75)",
         value := some (ratF (t.z - t.r)), bound := some (.atLeast 75), unit := "mm" }]
    | none => [noJack]

/-! ## f, g: open regions next to the tube -/

/-- An open box; `none` is an unbounded side. -/
structure ORegion where
  xlo : Option Rat
  xhi : Option Rat
  ylo : Rat
  yhi : Rat
  zlo : Option Rat
  zhi : Option Rat

def belowO : Option Rat → Rat → Bool
  | none, _ => true
  | some a, v => decide (a < v)

def aboveO : Option Rat → Rat → Bool
  | none, _ => true
  | some b, v => decide (v < b)

/-- The closed box `b` may meet the open region `R` (exact when `b` is non-empty). -/
def boxMeets (R : ORegion) (b : Box) : Bool :=
  belowO R.xlo b.hi.x && aboveO R.xhi b.lo.x && decide (R.ylo < b.hi.y ∧ b.lo.y < R.yhi) &&
  belowO R.zlo b.hi.z && aboveO R.zhi b.lo.z

def absQ (q : Rat) : Rat := max q (-q)

def yPos : Dir := ⟨.y, false⟩
def yNeg : Dir := ⟨.y, true⟩

/-- A box holding the piece `s`'s centreline swept by a ball of radius `r`. -/
def pieceBallBox (d : Design) (name : String) (r : Rat) (s : Segment) : Box :=
  let a := absQ r
  ⟨name, ⟨-(pieceSupI d .back 0 s).hi - a, -(pieceSupI d yNeg 0 s).hi - a, -(pieceSupI d .down 0 s).hi - a⟩,
         ⟨(pieceSupI d .fwd 0 s).hi + a, (pieceSupI d yPos 0 s).hi + a, (pieceSupI d .up 0 s).hi + a⟩⟩

def tubeBoxes (d : Design) (m : Member) : List Box := m.segments.map (pieceBallBox d m.id m.r)

/-- Everything that can block the Jacking Point: drawn parts other than the jacking
point box, drawn points, and every other frame member. -/
def jackObstacles (d : Design) (t : JackTube) : List Box :=
  (d.parts.filter (·.role != .jackingPoint)).map (fun p => ⟨p.name, p.min, p.max⟩) ++
  d.points.map (fun q => ⟨q.name, q.at_, q.at_⟩) ++
  (d.members.filter (· != t.m)).flatMap (tubeBoxes d)

def clearIn (obs : List Box) (R : ORegion) : Bool := obs.all fun b => !boxMeets R b

/-- A start `y1` for a clear window of length `L` along the tube: tried at the tube's
end and just past each obstacle. -/
def findWindow (t : JackTube) (obs : List Box) (L : Rat) (R : Rat → ORegion) : Option Rat :=
  (t.ya :: obs.map (·.hi.y)).find? fun y1 => decide (t.ya ≤ y1 ∧ y1 + L ≤ t.yb) && clearIn obs (R y1)

def underRegion (t : JackTube) (y1 : Rat) : ORegion :=
  ⟨some (t.x - t.r), some (t.x + t.r), y1, y1 + 280, none, some t.z⟩

def behindRegion (t : JackTube) (y1 : Rat) : ORegion :=
  ⟨none, some t.x, y1, y1 + 300, some (t.z - t.r), some (t.z + t.r)⟩

def windowFindings (d : Design) (L : Rat) (R : JackTube → Rat → ORegion) (what : String) : List Finding :=
  match jack? d with
  | some t =>
    let obs := jackObstacles d t
    match findWindow t obs L (R t) with
    | some y1 => [{ subject := t.m.id, verdict := .yes, detail := s!"nothing {what} over y {fmt3 y1}..{fmt3 (y1 + L)}" }]
    | none =>
      let span : ORegion := { R t t.ya with ylo := t.ya, yhi := t.yb }
      let near := (obs.filter (boxMeets span)).map (·.name)
      [{ subject := t.m.id, verdict := .unknown,
         detail := s!"no {fmt3 L} mm of the tube (y {fmt3 t.ya}..{fmt3 t.yb}) has nothing {what}; " ++
           "items there: " ++ ", ".intercalate (near.eraseDups) }]
  | none => [noJack]

def VE_2_1_2_f : CheckEntry where
  id := "VE.2.1.2.f"
  statement := "some 280 mm of the Jacking Point tube has nothing below it (no drawn item or other frame tube in " ++
    "the open region under the tube's x span), so its lower 180° is exposed; only passes are claimed"
  decide d := match jack? d with
    | some t => if (findWindow t (jackObstacles d t) 280 (underRegion t)).isSome then .yes else .unknown
    | none => .unknown
  explain d := windowFindings d 280 underRegion "below it"

def VE_2_1_2_g : CheckEntry where
  id := "VE.2.1.2.g"
  statement := "some 300 mm of the Jacking Point tube has nothing behind it (no drawn item or other frame tube in " ++
    "the open region rearward of its centre within its height); only passes are claimed"
  decide d := match jack? d with
    | some t => if (findWindow t (jackObstacles d t) 300 (behindRegion t)).isSome then .yes else .unknown
    | none => .unknown
  explain d := windowFindings d 300 behindRegion "behind it"

/-! ## i: raised to 200 mm, rear wheels in full rebound clear -/

def isRear (w : Wheel) : Bool := w.position == .RL || w.position == .RR
def isFront (w : Wheel) : Bool := w.position == .FL || w.position == .FR

/-- The front contact line's x (all front wheel centres share it). -/
def pivotX? (d : Design) : Option Rat :=
  match d.wheels.filter isFront with
  | [] => none
  | w :: ws => if ws.all (·.center.x == w.center.x) then some w.center.x else none

/-- Each rear wheel with its full-droop centre height. -/
def rearDroop? (d : Design) : Option (List (Wheel × Rat)) :=
  match d.wheels.filter isRear with
  | [] => none
  | ws => ws.mapM fun w => (d.wheelTravel.find? (·.id == w.position.toString)).map fun wt => (w, wt.droop)

/-- `K < √A · X`, decided exactly (for `A ≥ 0`). -/
def sqrtMulGt (A X K : Rat) : Bool :=
  if 0 < X then decide (K < 0 ∨ K ^ 2 < A * X ^ 2)
  else if X = 0 then decide (K < 0)
  else decide (K < 0 ∧ A * X ^ 2 < K ^ 2)

/-- Lift geometry: tube centre (u, v) from the pivot, ρ = 200 + r. -/
structure Lift where
  u : Rat
  v : Rat
  ρ : Rat

def Lift.D2 (L : Lift) : Rat := L.u ^ 2 + L.v ^ 2
def Lift.A (L : Lift) : Rat := L.D2 - L.ρ ^ 2
def Lift.ok (L : Lift) : Prop := L.u < 0 ∧ 0 < L.A

instance (L : Lift) : Decidable L.ok := by unfold Lift.ok; infer_instance

/-- The point (uq, vq) from the pivot stays above height `R` after the lift. -/
def Lift.clears (L : Lift) (uq vq R : Rat) : Bool :=
  sqrtMulGt L.A (uq * L.v - L.u * vq) (R * L.D2 - L.ρ * (L.u * uq + L.v * vq))

def liftOf (t : JackTube) (px : Rat) : Lift := ⟨t.x - px, t.z, 200 + t.r⟩

def wheelClears (L : Lift) (px : Rat) (wd : Wheel × Rat) : Bool := L.clears (wd.1.center.x - px) wd.2 wd.1.radius

def VE_2_1_2_i : CheckEntry where
  id := "VE.2.1.2.i"
  statement := "pivoting about the front contact line until the Jacking Point tube's bottom is 200 mm above the " ++
    "ground, every rear tyre at full droop stays off the ground"
  decide d := match jack? d, pivotX? d, rearDroop? d with
    | some t, some px, some ws =>
      let L := liftOf t px
      if L.ok then Tri.ofBool (ws.all (wheelClears L px)) else .unknown
    | _, _, _ => .unknown
  explain d := match jack? d, pivotX? d, rearDroop? d with
    | some t, some px, some ws =>
      let L := liftOf t px
      if L.ok then ws.map fun wd =>
        { subject := s!"tyre {wd.1.position.toString}", verdict := Tri.ofBool (wheelClears L px wd),
          detail := s!"full-droop centre z {fmt3 wd.2}, radius {fmt3 wd.1.radius}; " ++
            (if wheelClears L px wd then "off the ground with the tube bottom at 200 mm" else "touches the ground") }
      else [{ subject := "jacking point", verdict := .unknown,
              detail := "the tube must be behind the front contact line and the 200 mm lift reachable" }]
    | _, _, _ => [{ subject := "jacking point", verdict := .unknown,
                    detail := "needs the jacking point tube, front wheels on one x, and rear wheel travel (--suspension)" }]

/-! ## IC.7.2.2 Exhaust Outlet -/

def outlets (d : Design) : List NamedPoint := pointsWith d .exhaustOutlet
def rearXs (d : Design) : List Rat := (d.wheels.filter isRear).map (·.center.x)

def outletAftOK (d : Design) (o : NamedPoint) : Bool := (rearXs d).all fun x => decide (x - 450 ≤ o.at_.x)

def IC_7_2_2_a : CheckEntry where
  id := "IC.7.2.2.a"
  statement := "every Exhaust Outlet is no more than 450 mm aft of the rear axle centreline (rear wheel centres)"
  decide d := if (outlets d).isEmpty || (rearXs d).isEmpty then .unknown
    else Tri.ofBool ((outlets d).all (outletAftOK d))
  explain d := if (rearXs d).isEmpty then
      [{ subject := "rear axle", verdict := .unknown, detail := "no rear wheels" }]
    else (outlets d).map fun o =>
      let ax := (rearXs d).foldl min ((rearXs d).headD 0)
      { subject := o.name, verdict := Tri.ofBool (outletAftOK d o),
        detail := s!"{fmt3 (ax - o.at_.x)} mm aft of the rear axle (max 450)",
        value := some (ratF (ax - o.at_.x)), bound := some (.atMost 450), unit := "mm" }

def IC_7_2_2_b : CheckEntry where
  id := "IC.7.2.2.b"
  statement := "every Exhaust Outlet is no more than 600 mm above the ground"
  decide d := if (outlets d).isEmpty then .unknown
    else Tri.ofBool ((outlets d).all fun o => decide (o.at_.z ≤ (600 : Rat)))
  explain d := (outlets d).map fun o =>
    { subject := o.name, verdict := Tri.ofBool (decide (o.at_.z ≤ (600 : Rat))),
      detail := s!"z = {fmt3 o.at_.z} mm (max 600)",
      value := some (ratF o.at_.z), bound := some (.atMost 600), unit := "mm" }

end Chassis
