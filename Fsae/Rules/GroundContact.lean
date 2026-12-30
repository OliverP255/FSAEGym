import Fsae.Rules.Ground
import Fsae.Rules.DriverSystems

/-!
# V.1.4.3 no device that touches the track

The rule's own words limit it to contact "by design, fabrication or as a consequence of moving". The penalties and the officials'
opinion of damage are not about the design and are not read.

The car moves as in V.1.4.1, with two declared amounts added (`groundClearance` in `systems.json`): how much further a tyre flattens than
at rest, and how far below its drawn place any part can come by flex, wear or build tolerance. A pass needs every pose clear.
A fail needs one pose in which a drawn point is on or below the ground. The body's lowest place over a point is at a corner of the set of
poses, so the poses tried are those with three wheels each at an end of their travel.
-/

namespace Fsae

/-- A body drop `a + b x + c y`. -/
structure Drop where
  a : Rat
  b : Rat
  c : Rat
  deriving Repr, Inhabited

def Drop.at_ (p : Drop) (x y : Rat) : Rat := p.a + p.b * x + p.c * y

/-- The wheels' travel with up to `t` more of drop from the tyres. -/
def withTyre (t : Rat) (cs : List TravelCorner) : List TravelCorner := cs.map fun c => { c with hi := c.hi + t }

def inTravel (cs : List TravelCorner) (p : Drop) : Bool :=
  cs.all fun k => decide (k.lo ≤ p.at_ k.x k.y) && decide (p.at_ k.x k.y ≤ k.hi)

/-- The drop with the values `hp`, `hq`, `hr` at three wheels. -/
def dropThrough (p q r : TravelCorner) (hp hq hr : Rat) : Drop :=
  let D := cr2 (q.x - p.x) (q.y - p.y) (r.x - p.x) (r.y - p.y)
  let b := cr2 (hq - hp) (q.y - p.y) (hr - hp) (r.y - p.y) / D
  let c := cr2 (q.x - p.x) (hq - hp) (r.x - p.x) (hr - hp) / D
  ⟨hp - b * p.x - c * p.y, b, c⟩

/-- The poses with three wheels each at an end of their travel and the fourth within its own. -/
def endPoses (cs : List TravelCorner) : List Drop :=
  ((triplesOf cs).flatMap fun (p, q, r) =>
    [p.lo, p.hi].flatMap fun hp => [q.lo, q.hi].flatMap fun hq => [r.lo, r.hi].map fun hr => dropThrough p q r hp hq hr).filter (inTravel cs)

/-- Points of the car: under both ends of every straight tube, the bottom corners of every drawn part, and every drawn point. -/
def lowPoints (d : Design) : List (String × Vec3) :=
  (d.members.flatMap fun m => m.segments.flatMap fun
    | .line i j => [d.pos i, d.pos j].map fun p => (m.id, ⟨p.x, p.y, p.z - m.r⟩)
    | .arc _ _ _ => []) ++
  ((d.parts.filter fun p => decide (p.min.x ≤ p.max.x) && decide (p.min.y ≤ p.max.y) && decide (p.min.z ≤ p.max.z)).flatMap fun p =>
    [p.min.x, p.max.x].flatMap fun x => [p.min.y, p.max.y].map fun y => (p.name, ⟨x, y, p.min.z⟩)) ++
  (d.points.filter (·.role != .steeringWheel)).map fun q => (q.name, q.at_)

/-- The points that the pose brings to the ground `g` or below it. -/
def touching (d : Design) (g : Rat) (p : Drop) : List (String × Vec3) :=
  (lowPoints d).filter fun v => decide (v.2.z - p.at_ v.2.x v.2.y ≤ g)

def groundOf (d : Design) : GroundSpec := (sys d).ground

/-- Given and not negative. -/
def allowance? (x : Option Rat) : Option Rat := x.filter fun r => decide (0 ≤ r)

/-- The poses tried for contact: at rest, and at the ends of the travel. -/
def triedPoses (d : Design) : List Drop :=
  ⟨0, 0, 0⟩ :: match travelCorners? d with
    | some cs => endPoses (withTyre ((allowance? (groundOf d).tyreFlattenMm).getD 0) cs)
    | none => []

/-- Contact in one of the poses tried: the first such pose, with the points. -/
def contact? (d : Design) (g : Rat) : Option (Drop × List (String × Vec3)) :=
  (triedPoses d).findSome? fun p => match touching d g p with
    | [] => none
    | vs => some (p, vs)

def groundContactTri (d : Design) : Tri :=
  if (groundOf d).touchingDevices = some true then .no else
  match ground? d with
  | none => .unknown
  | some g =>
    if (contact? d g).isSome then .no else
    match travelCorners? d, allowance? (groundOf d).tyreFlattenMm, allowance? (groundOf d).flexMm with
    | some cs, some t, some f =>
      if (groundOf d).touchingDevices = some false ∧ (steerObs d).all (fun o => decide (g < o.bounds.1.z)) ∧
        (steerObs d).all (obsAbove (withTyre t cs) (g + f)) then .yes else .unknown
    | _, _, _ => .unknown

def L_V_1_4_3 : CheckEntry where
  id := "V.1.4.3"
  statement := "no skirt or other device is declared to touch the track (groundClearance.touchingDevices), and nothing drawn but the " ++
    "tyres touches the ground at rest or in any pose of the moving car: the body moves rigidly over the wheels as in V.1.4.1, each " ++
    "tyre flattens by up to groundClearance.tyreFlattenMm more than at rest, and any part comes up to groundClearance.flexMm lower by " ++
    "flex, wear or build tolerance. It fails where a drawn point is on or below the ground in one such pose, without the flex. The " ++
    "penalties and the officials' opinion of damage are not about the design"
  decide := groundContactTri
  explain d :=
    if (groundOf d).touchingDevices = some true then
      [{ subject := "touchingDevices", verdict := .no, detail := "a device that touches the track is declared" }] else
    match ground? d with
    | none => [{ subject := "ground", verdict := .unknown, detail := "needs wheels whose lowest points are at one height" }]
    | some g =>
      match contact? d g with
      | some (p, vs) => vs.map fun v =>
          { subject := v.1, verdict := .no, value := some (ratF (v.2.z - p.at_ v.2.x v.2.y - g)), bound := some (.atLeast 0), unit := "mm",
            detail := s!"{vecStr v.2} is {fmt3 (v.2.z - p.at_ v.2.x v.2.y - g)} mm above the ground with the body " ++
              s!"{fmt3 (p.at_ v.2.x v.2.y)} mm lower there than at rest" }
      | none =>
        match travelCorners? d, allowance? (groundOf d).tyreFlattenMm, allowance? (groundOf d).flexMm with
        | some cs, some t, some f =>
          let devices : List Finding := if (groundOf d).touchingDevices = some false then [] else
            [{ subject := "touchingDevices", verdict := .unknown, detail := "not declared" }]
          let rows := (steerObs d).map fun o => (o, obsClearance (withTyre t cs) (g + f) o)
          let low := (rows.mergeSort fun a b => decide ((a.2.getD (-1000000)) ≤ (b.2.getD (-1000000))))
          devices ++ ((low.take 3 ++ (low.drop 3).filter fun r => !obsAbove (withTyre t cs) (g + f) r.1).map fun (o, c) =>
            { subject := o.name, verdict := if obsAbove (withTyre t cs) (g + f) o then .yes else .unknown,
              detail := match c with
                | some c => s!"at least {fmt3 c} mm above the ground at the worst pose, after {fmt3 t} mm of tyre and {fmt3 f} mm of flex"
                | none => "no three wheel centres off one line",
              value := c.map ratF, bound := some (.atLeast 0), unit := "mm" })
        | none, _, _ => [{ subject := "wheel travel", verdict := .unknown,
                           detail := "needs wheelZFullBump and wheelZFullDroop for every wheel in suspension.json" }]
        | _, _, _ => [{ subject := "groundClearance", verdict := .unknown, detail := "needs tyreFlattenMm and flexMm, neither negative" }]

end Fsae
