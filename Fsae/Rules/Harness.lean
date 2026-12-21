import Chassis.Rules.Envelope

/-!
# T.2 Driver restraint system (harness mounting)

Readings (agreed with the team; the lap belt reading is the team's decision):

* T.2.1.d/e: the seat back angle is the inclination from vertical of the line
  joining the template's hip and shoulder circle centres; at most 30° is an
  Upright Driving Position, otherwise Reclined.
* Lap Belt Side View Angle (T.2.5.4.a, T.2.5.5): the line from each lap belt
  anchor to the hip circle centre. Upright: 45°–65° to the horizontal, i.e.
  25°–45° from vertical. Reclined: 60°–80° to the horizontal, i.e. 10°–30° from
  vertical. The anchor must be below the hip centre.
* T.2.6.2: centre-to-centre y spacing of the two shoulder belt anchors, 175–235.
* T.2.6.3.a: each shoulder belt anchor on the shoulderHarnessBar centreline.
* T.2.7.2.a: from the groin point down to each anti-submarine anchor, vertical
  or at most 20° rearwards (anchor no further forward than the groin).
* T.2.4.1: each belt anchor within the solid of a Primary Structure tube (within
  its radius of a straight centreline piece). Only passes are claimed.

Angles are compared exactly: 30° and 45° by squares, 10° and 20° by the
triple-angle identities already used for F.5.8.3, and 25° through
cos²75° = (2 − √3)/4. Statements and proofs: `ChassisProofs/Rules/Harness.lean`.
-/

namespace Chassis

/-! ## Exact inclination tests (from vertical, of the side-view vector (dx, dz)) -/

/-- At most 30° from vertical: cos ≥ √3/2. -/
def inclAtMost30 (dx dz : Rat) : Bool := decide (3 * (dx * dx) ≤ dz * dz)

/-- At most 45° from vertical. -/
def inclAtMost45 (dx dz : Rat) : Bool := decide (dx * dx ≤ dz * dz)

/-- `a < √3 · b`, for `b > 0`. -/
def ltSqrt3 (a b : Rat) : Bool := decide (a < 0) || decide (a * a < 3 * (b * b))

/-- Less than 25° from vertical: cos 3θ > cos 75°, with 4 cos² 75° = 2 − √3. -/
def inclBelow25 (dx dz : Rat) : Bool :=
  let s := dx * dx + dz * dz
  let r := 4 * (dz * dz) * (dz * dz - 3 * (dx * dx)) ^ 2
  decide (3 * (dx * dx) < dz * dz) && ltSqrt3 (2 * s ^ 3 - r) (s ^ 3)

/-- At most 20° from vertical. -/
def atMost20 (dx dz : Rat) : Bool :=
  let s := dx * dx + dz * dz
  decide (3 * (dx * dx) < dz * dz) && decide (s ^ 3 ≤ 4 * (dz * dz) * (dz * dz - 3 * (dx * dx)) ^ 2)

/-! ## Seat back angle -/

/-- The template's back line (hip to shoulder centre) in side view. -/
def backVec (t : DriverTemplate) : Rat × Rat := (t.shoulder.x - t.hip.x, t.shoulder.z - t.hip.z)

def nondegenerate (v : Rat × Rat) : Bool := decide (v.1 ≠ 0 ∨ v.2 ≠ 0)

def isUpright (t : DriverTemplate) : Bool := inclAtMost30 (backVec t).1 (backVec t).2

/-- The lap belt line (reading (i)): from the anchor to the hip circle centre. -/
def lapVec (t : DriverTemplate) (a : Vec3) : Rat × Rat := (t.hip.x - a.x, t.hip.z - a.z)

def lapUprightOK (t : DriverTemplate) (a : Vec3) : Bool :=
  let v := lapVec t a
  decide (0 < v.2) && !inclBelow25 v.1 v.2 && inclAtMost45 v.1 v.2

def lapReclinedOK (t : DriverTemplate) (a : Vec3) : Bool :=
  let v := lapVec t a
  decide (0 < v.2) && !within10 v.1 v.2 && inclAtMost30 v.1 v.2

def lapAnchors (d : Design) : List NamedPoint := pointsWith d .lapBeltAnchor

def T_2_5_4_a : CheckEntry where
  id := "T.2.5.4.a"
  statement := "with an Upright Driving Position (template back line at most 30° from vertical), the line " ++
    "from each lap belt anchor up to the hip circle centre is 45°–65° to the horizontal"
  decide d := match d.driverTemplate with
    | none => .unknown
    | some t =>
      if !nondegenerate (backVec t) || (lapAnchors d).isEmpty then .unknown
      else if isUpright t then Tri.ofBool ((lapAnchors d).all fun a => lapUprightOK t a.at_) else .yes
  explain d := match d.driverTemplate with
    | none => [{ subject := "lap belt", verdict := .unknown, detail := "no driver template" }]
    | some t =>
      if (lapAnchors d).isEmpty then
        [{ subject := "lap belt", verdict := .unknown, detail := "no point tagged lapBeltAnchor" }]
      else if !isUpright t then
        [{ subject := "seat back", verdict := .yes, detail := "Reclined Driving Position: T.2.5.5 applies instead" }]
      else (lapAnchors d).map fun a =>
        let v := lapVec t a.at_
        let deg := Float.atan2 (ratF v.2) (ratF (rabs v.1)) * 180 / 3.141592653589793
        { subject := a.name, verdict := Tri.ofBool (lapUprightOK t a.at_),
          detail := s!"lap belt side view angle about {fmtF3 deg}° to the horizontal (45 to 65)",
          value := some deg, bound := some (.within 45 65), unit := "deg" }

def T_2_5_5 : CheckEntry where
  id := "T.2.5.5"
  statement := "with a Reclined Driving Position (template back line more than 30° from vertical), the line " ++
    "from each lap belt anchor up to the hip circle centre is 60°–80° to the horizontal"
  decide d := match d.driverTemplate with
    | none => .unknown
    | some t =>
      if !nondegenerate (backVec t) || (lapAnchors d).isEmpty then .unknown
      else if isUpright t then .yes else Tri.ofBool ((lapAnchors d).all fun a => lapReclinedOK t a.at_)
  explain d := match d.driverTemplate with
    | none => [{ subject := "lap belt", verdict := .unknown, detail := "no driver template" }]
    | some t =>
      if (lapAnchors d).isEmpty then
        [{ subject := "lap belt", verdict := .unknown, detail := "no point tagged lapBeltAnchor" }]
      else if isUpright t then
        [{ subject := "seat back", verdict := .yes, detail := "Upright Driving Position: T.2.5.4.a applies instead" }]
      else (lapAnchors d).map fun a =>
        let v := lapVec t a.at_
        let deg := Float.atan2 (ratF v.2) (ratF (rabs v.1)) * 180 / 3.141592653589793
        { subject := a.name, verdict := Tri.ofBool (lapReclinedOK t a.at_),
          detail := s!"lap belt side view angle about {fmtF3 deg}° to the horizontal (60 to 80)",
          value := some deg, bound := some (.within 60 80), unit := "deg" }

/-! ## Shoulder belts -/

def shoulderAnchors (d : Design) : List NamedPoint := pointsWith d .shoulderBeltAnchor

def shoulderSpacing (a b : NamedPoint) : Rat := rabs (a.at_.y - b.at_.y)

def T_2_6_2 : CheckEntry where
  id := "T.2.6.2"
  statement := "the two shoulder belt anchors are 175 to 235 mm apart, centre to centre (in y)"
  decide d := match shoulderAnchors d with
    | [a, b] => Tri.ofBool (decide (175 ≤ shoulderSpacing a b ∧ shoulderSpacing a b ≤ 235))
    | _ => .unknown
  explain d := match shoulderAnchors d with
    | [a, b] =>
      [{ subject := "shoulder belt mounts", verdict := Tri.ofBool (decide (175 ≤ shoulderSpacing a b ∧ shoulderSpacing a b ≤ 235)),
         detail := s!"{fmt3 (shoulderSpacing a b)} mm apart (175 to 235)",
         value := some (ratF (shoulderSpacing a b)), bound := some (.within 175 235), unit := "mm" }]
    | l => [{ subject := "shoulder belt mounts", verdict := .unknown,
              detail := s!"needs exactly two points tagged shoulderBeltAnchor (found {l.length})" }]

def T_2_6_3_a : CheckEntry where
  id := "T.2.6.3.a"
  statement := "each shoulder belt anchor is on the Shoulder Harness Bar's centreline (the belt wraps the bar); " ++
    "the other attachment methods (T.2.6.3.b–d) need evidence"
  decide d := if (shoulderAnchors d).isEmpty then .unknown
    else (Tri.all (shoulderAnchors d) fun a => onRoleTri d a.at_ .shoulderHarnessBar).onlyYes
  explain d := if (shoulderAnchors d).isEmpty then
      [{ subject := "shoulder belt mounts", verdict := .unknown, detail := "no point tagged shoulderBeltAnchor" }]
    else (shoulderAnchors d).map fun a =>
      { subject := a.name, verdict := (onRoleTri d a.at_ .shoulderHarnessBar).onlyYes,
        detail := if onRoleTri d a.at_ .shoulderHarnessBar == .yes then "on the Shoulder Harness Bar"
          else "not on the Shoulder Harness Bar's centreline (other T.2.6.3 methods need evidence)" }

/-- T.2.6.1: the belt from the top of the shoulder circle rearwards to the top of the
Shoulder Harness Bar at the anchor. With the side-view vector (dx, dz) from shoulder to
mount: rearwards (dx < 0), and at most 10° above or 20° below the horizontal. The angle
from horizontal is the inclination of the swapped vector (dz, dx). -/
def shbRadius (d : Design) : Option Rat := (d.withRole .shoulderHarnessBar).head?.map (·.r)

def shoulderVec (t : DriverTemplate) (r : Rat) (a : Vec3) : Rat × Rat :=
  (a.x - t.shoulder.x, (a.z + r) - (t.shoulder.z + 100))

def shoulderAngleOK (t : DriverTemplate) (r : Rat) (a : Vec3) : Bool :=
  let v := shoulderVec t r a
  decide (v.1 < 0) && (if decide (0 ≤ v.2) then atMost10 v.2 v.1 else atMost20 v.2 v.1)

def T_2_6_1 : CheckEntry where
  id := "T.2.6.1"
  statement := "from the top of the template's shoulder circle rearwards to the top of the Shoulder Harness " ++
    "Bar at each shoulder belt anchor, the belt is between 10° above and 20° below the horizontal"
  decide d := match d.driverTemplate, shbRadius d with
    | some t, some r => if (shoulderAnchors d).isEmpty then .unknown
      else Tri.ofBool ((shoulderAnchors d).all fun a => shoulderAngleOK t r a.at_)
    | _, _ => .unknown
  explain d := match d.driverTemplate, shbRadius d with
    | some t, some r =>
      if (shoulderAnchors d).isEmpty then
        [{ subject := "shoulder belts", verdict := .unknown, detail := "no point tagged shoulderBeltAnchor" }]
      else (shoulderAnchors d).map fun a =>
        let v := shoulderVec t r a.at_
        let deg := Float.atan2 (ratF v.2) (ratF (rabs v.1)) * 180 / 3.141592653589793
        { subject := a.name, verdict := Tri.ofBool (shoulderAngleOK t r a.at_),
          detail := s!"{fmtF3 deg}° to the horizontal ({if decide (v.1 < 0) then "rearwards" else "NOT rearwards"}; " ++
            "+10 to −20)",
          value := some deg, bound := some (.within (-20) 10), unit := "deg" }
    | none, _ => [{ subject := "shoulder belts", verdict := .unknown, detail := "no driver template" }]
    | _, none => [{ subject := "shoulder belts", verdict := .unknown, detail := "no Shoulder Harness Bar" }]

/-! ## Anti-submarine belts -/

def antiSubAnchors (d : Design) : List NamedPoint := pointsWith d .antiSubmarineBeltAnchor

def antiSubOK (g a : Vec3) : Bool :=
  let dx := a.x - g.x
  let dz := a.z - g.z
  decide (dz < 0 ∧ dx ≤ 0) && atMost20 dx dz

def T_2_7_2_a : CheckEntry where
  id := "T.2.7.2.a"
  statement := "from the groin point down to each anti-submarine belt anchor: vertical, or at most 20° " ++
    "rearwards in side view"
  decide d := match d.point? .groin with
    | none => .unknown
    | some g => if (antiSubAnchors d).isEmpty then .unknown
      else Tri.ofBool ((antiSubAnchors d).all fun a => antiSubOK g.at_ a.at_)
  explain d := match d.point? .groin with
    | none => [{ subject := "anti-submarine belt", verdict := .unknown, detail := "no point tagged groin" }]
    | some g =>
      let as := antiSubAnchors d
      let spacing := match as with
        | [a, b] => [{ subject := "anti-submarine mount spacing", verdict := .yes,
                       detail := s!"{fmt3 (rabs (a.at_.y - b.at_.y))} mm apart (should be about 100; not decided)" }]
        | _ => []
      as.map (fun a =>
        let dx := a.at_.x - g.at_.x
        let dz := a.at_.z - g.at_.z
        let deg := Float.atan2 (ratF (rabs dx)) (ratF (rabs dz)) * 180 / 3.141592653589793
        { subject := a.name, verdict := Tri.ofBool (antiSubOK g.at_ a.at_),
          detail := s!"{fmtF3 deg}° from vertical, {if decide (dx ≤ 0) then "rearwards" else "FORWARD"} " ++
            "(at most 20° rearwards)",
          value := some deg, bound := some (.atMost 20), unit := "deg" }) ++ spacing

/-! ## Anchors in the Primary Structure -/

def primaryRoles : List Role :=
  [.frontBulkhead, .frontBulkheadSupport, .frontBulkheadDiagonal, .frontHoop, .frontHoopBrace, .mainHoop,
   .mainHoopBrace, .mainHoopBraceSupport, .sideImpactUpper, .sideImpactLower, .sideImpactDiagonal,
   .shoulderHarnessBar, .shoulderHarnessBarBrace, .harnessAttachment]

def beltAnchors (d : Design) : List NamedPoint :=
  d.points.filter fun p => p.role == .lapBeltAnchor || p.role == .shoulderBeltAnchor ||
    p.role == .antiSubmarineBeltAnchor

/-- A checked witness: the closest point of a straight centreline piece is within the radius. -/
def inTubeSolid (d : Design) (p : Vec3) (m : Member) : Bool :=
  m.segments.any fun s => match s with
    | .line i j =>
      let t := projT (d.pos i) (d.pos j) p
      decide (0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ m.r ∧ dist2 p (lerp (d.pos i) (d.pos j) t) ≤ m.r * m.r)
    | .arc .. => false

def inPrimary (d : Design) (p : Vec3) : Bool :=
  (d.members.filter fun m => primaryRoles.contains m.role).any (inTubeSolid d p)

def T_2_4_1 : CheckEntry where
  id := "T.2.4.1"
  statement := "every belt anchor lies within the solid of a Primary Structure tube (within its radius of a " ++
    "straight centreline piece); an anchor on a tab beyond the tube needs evidence"
  decide d := if (beltAnchors d).isEmpty then .unknown
    else Tri.ofBool ((beltAnchors d).all fun a => inPrimary d a.at_) |>.onlyYes
  explain d := if (beltAnchors d).isEmpty then
      [{ subject := "belt anchors", verdict := .unknown, detail := "no point tagged as a belt anchor" }]
    else (beltAnchors d).map fun a =>
      { subject := a.name, verdict := if inPrimary d a.at_ then .yes else .unknown,
        detail := if inPrimary d a.at_ then "within a Primary Structure tube"
          else "not within a Primary Structure tube's solid (a tab beyond the tube needs evidence)" }

end Chassis
