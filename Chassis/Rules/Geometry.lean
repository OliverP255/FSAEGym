import Chassis.Rules.Frame
import Chassis.Idealise

/-!
# Batches B and C: lengths, heights and angles
-/

namespace Chassis

/-! ## F.5.2.1 bend radius -/

/-- R ≥ 3·od, decided exactly from R² (R² is rational for an arc through three
rational points). -/
def bendTri (d : Design) (m : Member) (s : Segment) : Tri :=
  match s with
  | .line _ _ => .yes
  | .arc _ _ _ => Tri.ofBool (decide (3 * m.profile.od ≤ 0 ∨ (3 * m.profile.od) ^ 2 ≤ s.radius2 d))

def F_5_2_1 : CheckEntry where
  id := "F.5.2.1"
  statement := "every bend (arc) of every structural member has centreline radius ≥ 3 × the tube's outside diameter"
  decide d := Tri.all (d.members.filter (·.isStructural)) fun m => Tri.all m.segments (bendTri d m)
  explain d := (d.members.filter (·.isStructural)).flatMap fun m =>
    (m.segments.filter (·.isArc)).map fun s =>
      let R := Interval.sqrt (s.radius2 d)
      { subject := m.id, verdict := bendTri d m s,
        detail := s!"bend radius {fmtI R} mm, minimum 3 × {fmt3 m.profile.od} = {fmt3 (3 * m.profile.od)} mm",
        value := some (ratF R.mid), bound := some (.atLeast (ratF (3 * m.profile.od))), unit := "mm" }

/-! ## F.5.8.4 Main Hoop base width -/

def baseWidthTri (d : Design) (m : Member) : Tri :=
  match m.ends d with
  | [p, q] => Tri.ofBool (decide (380 ≤ rabs (p.y - q.y) - m.profile.od))
  | _ => .no

def F_5_8_4 : CheckEntry where
  id := "F.5.8.4"
  statement := "for every Main Hoop member, the lateral distance between its two end nodes (where it meets the " ++
    "bottom tubes) minus one outside diameter (the inside dimension) is ≥ 380 mm"
  decide d := Tri.all (d.withRole .mainHoop) (baseWidthTri d)
  explain d := (d.withRole .mainHoop).map fun m =>
    match m.ends d with
    | [p, q] =>
      let w := rabs (p.y - q.y) - m.profile.od
      { subject := m.id, verdict := baseWidthTri d m, detail := s!"inside width at the base {fmt3 w} mm (min 380)",
        value := some (ratF w), bound := some (.atLeast 380), unit := "mm" }
    | _ => { subject := m.id, verdict := .no, detail := "member has no segments" }

/-! ## F.5.9.4 and F.6.3.4: brace attachment below the hoop top -/

/-- Some end of brace `b` lies on a member with role `hoop`, and the hoop's top
surface is at most `limit` above it. -/
def braceAttachTri (d : Design) (hoop : Role) (limit : Rat) (b : Member) : Tri :=
  Tri.any (b.ends d) fun e =>
    (onRoleTri d e hoop).and (Interval.leTri (Interval.sub (roleTopI d hoop) (Interval.exact e.z)) limit)

def braceAttachFindings (d : Design) (hoop : Role) (braceRole : Role) (limit : Rat) : List Finding :=
  let top := roleTopI d hoop
  (d.withRole braceRole).map fun b =>
    let ends := (b.ends d).filter (fun e => onRoleTri d e hoop != .no)
    match ends with
    | e :: _ =>
      let gap := Interval.sub top (Interval.exact e.z)
      { subject := b.id, verdict := braceAttachTri d hoop limit b,
        detail := s!"attached at z = {fmt3 e.z} mm, {fmtI gap} mm below the top surface ({fmtI top} mm); max {fmt3 limit}",
        value := some (ratF gap.mid), bound := some (.atMost (ratF limit)), unit := "mm" }
    | [] => { subject := b.id, verdict := braceAttachTri d hoop limit b,
              detail := s!"no end of this brace lies on the {hoop.toString} centreline" }

def F_5_9_4 : CheckEntry where
  id := "F.5.9.4"
  statement := "every Main Hoop Brace has an end on the Main Hoop centreline at most 160 mm below the Main Hoop's " ++
    "top-most surface"
  decide d := Tri.all (d.withRole .mainHoopBrace) (braceAttachTri d .mainHoop 160)
  explain d := braceAttachFindings d .mainHoop .mainHoopBrace 160

def F_6_3_4 : CheckEntry where
  id := "F.6.3.4"
  statement := "every Front Hoop Brace has an end on a Front Hoop centreline at most 50 mm below the Front Hoop's " ++
    "top-most surface"
  decide d := Tri.all (d.withRole .frontHoopBrace) (braceAttachTri d .frontHoop 50)
  explain d := braceAttachFindings d .frontHoop .frontHoopBrace 50

/-! ## F.5.7.4 Front Hoop above the steering wheel -/

/-- Top of the steering wheel's outer circle (in every angular position). -/
def SteeringWheel.topI (sw : SteeringWheel) : Interval := edgeI .up sw.outerRadius sw.center sw.normal

/-- Forward-most point of the steering wheel's outer circle. -/
def SteeringWheel.frontI (sw : SteeringWheel) : Interval := edgeI .fwd sw.outerRadius sw.center sw.normal

def F_5_7_4 : CheckEntry where
  id := "F.5.7.4"
  statement := "the top-most surface of the Front Hoop is no lower than the top of the steering wheel's outer " ++
    "circle (which covers every angular position)"
  decide d := match d.steeringWheel with
    | none => .unknown
    | some sw => Interval.leI sw.topI (roleTopI d .frontHoop)
  explain d := match d.steeringWheel with
    | none => [{ subject := "steering wheel", verdict := .unknown, detail := "the design has no steering wheel" }]
    | some sw =>
      let fh := roleTopI d .frontHoop
      [{ subject := "Front Hoop", verdict := Interval.leI sw.topI fh,
         detail := s!"Front Hoop top {fmtI fh} mm, steering wheel top {fmtI sw.topI} mm",
         value := some (ratF (Interval.sub fh sw.topI).mid), bound := some (.atLeast 0), unit := "mm" }]

/-! ## F.5.7.5 Front Hoop at most 250 mm forward of the steering wheel -/

/-- Rear surface of the cross-section at `p` (tangent `t`, radius `r`): p.x − r·k. -/
def rearI (r : Rat) (p t : Vec3) : Interval :=
  Interval.add (Interval.exact p.x) (Interval.scale (-r) (crossK .fwd t))

/-- The point where the segment a→b crosses y = 0 (when a.y ≠ b.y). -/
def crossY0 (a b : Vec3) : Vec3 :=
  a + Vec3.smul (a.y / (a.y - b.y)) (b - a)

/-- Every point of piece `s` (of a member with radius `r`) on the centre plane
y = 0 has rear surface at most `250` ahead of `front`. -/
def rearOKTri (d : Design) (front : Interval) (r : Rat) (s : Segment) : Tri :=
  let a := s.a d
  let b := s.b d
  match s with
  | .line _ _ =>
    if a.y = 0 ∧ b.y = 0 then
      Interval.leTri (Interval.sub
        (Interval.add (Interval.exact (max a.x b.x)) (Interval.scale (-r) (crossK .fwd (b - a)))) front) 250
    else if (a.y < 0 ∧ b.y < 0) ∨ (0 < a.y ∧ 0 < b.y) then .yes
    else Interval.leTri (Interval.sub (rearI r (crossY0 a b) (b - a)) front) 250
  | .arc _ _ _ =>
    let R := Interval.sqrt (s.radius2 d)
    let c := s.center d
    if a.y ≠ 0 ∧ b.y ≠ 0 ∧ (R.hi < c.y ∨ c.y < -R.hi) then .yes else .unknown

/-- Some point of piece `s` lies on the centre plane y = 0. -/
def crossesTri (d : Design) (s : Segment) : Tri :=
  let a := s.a d
  let b := s.b d
  match s with
  | .line _ _ => Tri.ofBool (decide (a.y * b.y ≤ 0))
  | .arc _ _ _ =>
    let R := Interval.sqrt (s.radius2 d)
    let c := s.center d
    if a.y = 0 ∨ b.y = 0 then .yes
    else if R.hi < c.y ∨ c.y < -R.hi then .no else .unknown

def F_5_7_5 : CheckEntry where
  id := "F.5.7.5"
  statement := "on the vehicle centre plane (y = 0), the Front Hoop's rear surface is at most 250 mm forward of " ++
    "the steering wheel's forward-most point (measured along x), and the Front Hoop does cross the centre plane"
  decide d := match d.steeringWheel with
    | none => .unknown
    | some sw =>
      let fh := d.withRole .frontHoop
      (Tri.any fh fun m => Tri.any m.segments (crossesTri d)).and
        (Tri.all fh fun m => Tri.all m.segments (rearOKTri d sw.frontI m.r))
  explain d := match d.steeringWheel with
    | none => [{ subject := "steering wheel", verdict := .unknown, detail := "the design has no steering wheel" }]
    | some sw => ((d.withRole .frontHoop).flatMap fun m => (m.segments.filter fun s =>
        s.isArc && rearOKTri d sw.frontI m.r s == .unknown).map fun _ =>
          { subject := m.id, verdict := .unknown,
            detail := "a bend of this member may reach the centre plane; where a bend crosses it is not formalised yet" }) ++
      (d.withRole .frontHoop).flatMap fun m => (m.segments.filter fun s =>
        match s with
        | .line _ _ => (s.a d).y * (s.b d).y ≤ 0 && !((s.a d).y = 0 && (s.b d).y = 0)
        | _ => false).map fun s =>
          let p := crossY0 (s.a d) (s.b d)
          let gap := Interval.sub (rearI m.r p (s.b d - s.a d)) sw.frontI
          { subject := m.id, verdict := rearOKTri d sw.frontI m.r s,
            detail := s!"rear surface at the centre plane is {fmtI gap} mm forward of the steering wheel (max 250)",
            value := some (ratF gap.mid), bound := some (.atMost 250), unit := "mm" }

/-! ## F.6.4.4.b upper side impact member height zone -/

/-- On side `sd`: every upper side impact member's top edge lies between 290 and
345 mm above the lowest point of the bottom of the lower side impact member(s)
on that side. Unknown if that side has no lower member. -/
def zoneTri (d : Design) (sd : Side) : Tri :=
  let sils := d.withRoleOn .sideImpactLower sd
  if sils = [] then .unknown else
    let L := bottomI d sils
    Tri.all (d.withRoleOn .sideImpactUpper sd) fun u =>
      (Interval.geTri (Interval.sub (topEdgeMinI d [u]) L) 290).and
        (Interval.leTri (Interval.sub (topI d [u]) L) 345)

def F_6_4_4_b : CheckEntry where
  id := "F.6.4.4.b"
  statement := "on each side, every point of each upper side impact member's top edge is between 290 and 345 mm " ++
    "above the lowest point of the bottom of that side's lower side impact member(s)"
  decide d := Tri.all Side.all (zoneTri d)
  explain d := Side.all.flatMap fun sd =>
    let sils := d.withRoleOn .sideImpactLower sd
    if sils = [] then [{ subject := s!"{sd.toString} side", verdict := .unknown,
                         detail := "no lower side impact member on this side" }] else
      let L := bottomI d sils
      (d.withRoleOn .sideImpactUpper sd).map fun u =>
        let lo := Interval.sub (topEdgeMinI d [u]) L
        let hi := Interval.sub (topI d [u]) L
        { subject := u.id, verdict := zoneTri d sd,
          detail := s!"top edge {fmtI lo} to {fmtI hi} mm above the lowest point of the lower member (zone 290 to 345)",
          value := some (ratF hi.mid), bound := some (.within 290 345),
          marginOverride := some (min (ratF lo.mid - 290) (345 - ratF hi.mid)), unit := "mm" }

/-! ## Angles of the hoops (F.5.8.3, F.5.7.6) -/

/-- Side-view direction of a tangent: (x, z). -/
def sideX (t : Vec3) : Rat := t.x
def sideZ (t : Vec3) : Rat := t.z

/-- Is the arc in a plane x = const? Then every tangent is in that plane, its
side view has dx = 0, and it is vertical (or a point). -/
def Segment.inFrontPlane (d : Design) (s : Segment) : Bool :=
  let n := s.axisN d
  n.y == 0 && n.z == 0

/-- Every point of piece `s` higher than `z0` has a tangent whose side view is
zero or inclined less than the limit from vertical (`test` decides the angle). -/
def aboveTri (d : Design) (test : Rat → Rat → Bool) (z0 : Rat) (s : Segment) : Tri :=
  let a := s.a d
  let b := s.b d
  match s with
  | .line _ _ =>
    let t := b - a
    Tri.ofBool (!(decide (z0 < max a.z b.z)) || (t.x == 0 && t.z == 0) || test t.x t.z)
  | .arc _ _ _ =>
    let n := s.axisN d
    if s.inFrontPlane d then .yes
    else if n.y == 0 && test (-n.z) n.x then .yes
    else if (pieceSupI d .up 0 s).hi ≤ z0 then .yes else .unknown

/-- Rearward lean of more than 10° for a direction (dx, dz), dz ≠ 0, measured
with the direction pointing up. -/
def rearwardOver10 (dx dz : Rat) : Bool :=
  decide (dz ≠ 0) && decide (dx * dz < 0) && !(atMost10 dx dz)

/-- Every point of piece `s` lower than `z0` has a tangent not leaning rearward
more than 10°. -/
def belowTri (d : Design) (z0 : Rat) (s : Segment) : Tri :=
  let a := s.a d
  let b := s.b d
  match s with
  | .line _ _ =>
    let t := b - a
    Tri.ofBool (!(decide (min a.z b.z < z0)) || !(rearwardOver10 t.x t.z))
  | .arc _ _ _ =>
    let n := s.axisN d
    if s.inFrontPlane d then .yes
    else if n.y == 0 && !(rearwardOver10 (-n.z) n.x) then .yes
    else if z0 ≤ -(pieceSupI d .down 0 s).hi then .yes else .unknown

/-- For every end `e` of a member with role `attach` that lies on hoop `h`,
every piece of `h` passes `piece e.z`. -/
def hoopAboveAttachTri (d : Design) (attach : Role) (piece : Rat → Segment → Tri) (h : Member) : Tri :=
  Tri.all (d.withRole attach) fun u => Tri.all (u.ends d) fun e =>
    Tri.imp (onMemberTri d e h) (Tri.all h.segments (piece e.z))

/-- Side-view direction (dx, dz) of a piece where the checker decides its angle
exactly: a line's direction, or the direction of a bend whose plane contains
the lateral direction. For messages and margins only. -/
def sideDir? (d : Design) (s : Segment) : Option (Rat × Rat) :=
  match s with
  | .line _ _ =>
    let t := s.b d - s.a d
    if t.x == 0 && t.z == 0 then none else some (t.x, t.z)
  | .arc _ _ _ =>
    if s.inFrontPlane d then some (0, 1)
    else if (s.axisN d).y == 0 then some (-(s.axisN d).z, (s.axisN d).x) else none

/-- Heights of a piece's defining points (ends, and a bend's via point). -/
def pieceZs (d : Design) (s : Segment) : List Rat := [(s.a d).z, (s.b d).z] ++ (s.via?.map (·.z)).toList

/-- Margin data for an "above the attachment" angle rule with limit `lim`°:
the piece's inclination, if some attachment height is below its top. -/
def aboveMeasure (lim : Float) (d : Design) (zs : List Rat) (s : Segment) : Option (Float × Bound) :=
  let top := (pieceZs d s).foldl max (s.a d).z
  if zs.any (· < top) then (sideDir? d s).map fun (dx, dz) => (inclinationDeg dx dz, .below lim)
  else none

/-- Margin data for F.5.8.3.b: the piece's rearward lean (negative when it leans
forward), if some attachment height is above its bottom. -/
def belowMeasure (d : Design) (zs : List Rat) (s : Segment) : Option (Float × Bound) :=
  let bot := (pieceZs d s).foldl min (s.a d).z
  if zs.any (bot < ·) then
    match sideDir? d s with
    | some (dx, dz) =>
      if dz == 0 then none else
        let i := inclinationDeg dx dz
        some (if dx * dz < 0 then i else -i, .atMost 10)
    | none => none
  else none

def hoopAngleFindings (d : Design) (hoop : Role) (attach : Role) (piece : Rat → Segment → Tri)
    (measure : List Rat → Segment → Option (Float × Bound)) : List Finding :=
  (d.withRole hoop).flatMap fun h =>
    let zs := ((d.withRole attach).flatMap (·.ends d)).filter (fun e => onMemberTri d e h == .yes)
    if zs = [] then [{ subject := h.id, verdict := .yes,
                       detail := s!"no {attach.toString} end lies on this member, so the rule has nothing to constrain" }]
    else h.segments.map fun s =>
      let t := s.b d - s.a d
      let m := measure (zs.map (·.z)) s
      { subject := h.id, verdict := Tri.all zs (fun e => piece e.z s),
        value := m.map (·.1), bound := m.map (·.2), unit := "deg",
        detail := match s with
          | .line _ _ =>
            if t.x == (0 : Rat) && t.z == (0 : Rat) then
              s!"line at z {fmt3 (s.a d).z} running laterally: a point in side view, so it has no inclination"
            else s!"line from z {fmt3 (s.a d).z} to {fmt3 (s.b d).z}: side-view inclination " ++
              s!"{inclinationDeg t.x t.z}° from vertical; attachment height(s) {zs.map (fun e => fmt3 e.z)} mm"
          | .arc _ _ _ => if s.inFrontPlane d then "bend in the front-view plane: vertical in side view"
              else if (s.axisN d).y == 0 then
                s!"bend in a plane containing the lateral direction: side-view inclination " ++
                s!"{inclinationDeg (-(s.axisN d).z) (s.axisN d).x}° from vertical"
              else
                let off := lateralOffset2 (s.a d) (s.via?.getD Vec3.zero) (s.b d)
                s!"bend whose plane does not contain the lateral direction (via point {fmtSqrtSci off} mm off " ++
                s!"the plane through its ends that does; {lateralPlaneId} removes up to 1e-9 mm): " ++
                "inclination along the arc is not formalised yet" }

def F_5_8_3_a : CheckEntry where
  id := "F.5.8.3.a"
  statement := "in side view, every part of the Main Hoop above any point where an upper side impact member " ++
    "attaches to it is inclined less than 10° from vertical"
  decide d := Tri.all (d.withRole .mainHoop) (hoopAboveAttachTri d .sideImpactUpper (aboveTri d within10))
  explain d := hoopAngleFindings d .mainHoop .sideImpactUpper (aboveTri d within10) (aboveMeasure 10 d)

def F_5_8_3_b : CheckEntry where
  id := "F.5.8.3.b"
  statement := "in side view, no part of the Main Hoop below any point where an upper side impact member " ++
    "attaches to it leans rearward more than 10° from vertical (forward at any angle is allowed)"
  decide d := Tri.all (d.withRole .mainHoop) (hoopAboveAttachTri d .sideImpactUpper (belowTri d))
  explain d := hoopAngleFindings d .mainHoop .sideImpactUpper (belowTri d) (belowMeasure d)

def F_5_7_6 : CheckEntry where
  id := "F.5.7.6"
  statement := "in side view, every part of the Front Hoop above any point where an upper side impact member " ++
    "attaches to it is inclined less than 20° from vertical"
  decide d := Tri.all (d.withRole .frontHoop) (hoopAboveAttachTri d .sideImpactUpper (aboveTri d within20))
  explain d := hoopAngleFindings d .frontHoop .sideImpactUpper (aboveTri d within20) (aboveMeasure 20 d)

/-! ## F.5.9.5 brace to hoop angle -/

/-- Direction of a member at its end `e`: tangent of the first segment if `e`
is its start, of the last segment otherwise. -/
def Member.dirAtEnd (d : Design) (m : Member) (first : Bool) : Vec3 :=
  match m.segments with
  | [] => Vec3.zero
  | s :: rest =>
    if first then s.tangentAt d (s.a d)
    else let l := (s :: rest).getLast (by simp); l.tangentAt d (l.b d)

/-- For hoop piece `s`: if the brace end `e` lies on it, the angle between the
brace direction `u` and the piece's tangent is at least 30° (by `test`). -/
def angleAtPieceTri (d : Design) (test : Vec3 → Vec3 → Bool) (u e : Vec3) (s : Segment) : Tri :=
  match s with
  | .line _ _ => Tri.imp (onPieceTri d e s) (Tri.ofBool (test u (s.b d - s.a d)))
  | .arc _ _ _ => Tri.imp (onPieceTri d e s) .unknown

/-- 3D reading: the angle between the two lines is at least 30°. -/
def angle3D (u v : Vec3) : Bool := !(u == Vec3.zero) && !(v == Vec3.zero) && lineAngleGe30 u v

/-- Side-view reading: if the hoop piece is not seen end-on (its side view `v'`
is not a point), the brace's side view is not a point either and the two are
at least 30° apart. A hoop piece seen end-on does not constrain this reading. -/
def angleSide (u v : Vec3) : Bool :=
  let u' : Vec3 := ⟨u.x, 0, u.z⟩
  let v' : Vec3 := ⟨v.x, 0, v.z⟩
  v' == Vec3.zero || angle3D u' v'

def braceAngleTri (d : Design) (test : Vec3 → Vec3 → Bool) (b : Member) : Tri :=
  Tri.all [true, false] fun first =>
    match b.ends d with
    | [p, q] =>
      let e := if first then p else q
      let u := b.dirAtEnd d first
      Tri.all (d.withRole .mainHoop) fun h => Tri.all h.segments (angleAtPieceTri d test u e)
    | _ => .yes

def braceAngleFindings (d : Design) (test : Vec3 → Vec3 → Bool) (side : Bool) : List Finding :=
  (d.withRole .mainHoopBrace).flatMap fun b => match b.ends d with
    | [p, q] => [(true, p), (false, q)].flatMap fun (first, e) =>
        let u := b.dirAtEnd d first
        (d.withRole .mainHoop).flatMap fun h => (h.segments.filter fun s =>
          !s.isArc && onPieceTri d e s == .yes).map fun s =>
            let v := s.b d - s.a d
            let ang := if side then lineAngleDeg ⟨u.x, 0, u.z⟩ ⟨v.x, 0, v.z⟩ else lineAngleDeg u v
            let endOn := side && v.x == 0 && v.z == 0
            { subject := b.id, verdict := braceAngleTri d test b,
              detail := if endOn then s!"at {pointStr e} the Main Hoop runs sideways, so it is seen end-on in side view; this reading does not constrain the joint"
                else s!"angle to the Main Hoop at {pointStr e}: {ang}° (min 30)",
              value := if endOn then none else some ang, bound := if endOn then none else some (.atLeast 30), unit := "deg" }
    | _ => []

def F_5_9_5_3d : CheckEntry where
  id := "F.5.9.5"
  reading := "3D"
  statement := "where a Main Hoop Brace end lies on a straight part of the Main Hoop, the angle between the two " ++
    "tube axes (in 3D) is at least 30°"
  decide d := Tri.all (d.withRole .mainHoopBrace) (braceAngleTri d angle3D)
  explain d := braceAngleFindings d angle3D false

def F_5_9_5_side : CheckEntry where
  id := "F.5.9.5"
  reading := "side view"
  statement := "where a Main Hoop Brace end lies on a straight part of the Main Hoop that is not seen end-on in " ++
    "side view, the angle between the two tube axes seen in side view is at least 30°"
  decide d := Tri.all (d.withRole .mainHoopBrace) (braceAngleTri d angleSide)
  explain d := braceAngleFindings d angleSide true

/-! ## V.1 dimensions -/

def wheel? (d : Design) (p : WheelPosition) : Option Wheel := d.wheels.find? (·.position == p)

def withWheels (d : Design) (f : Wheel → Wheel → Wheel → Wheel → Tri) : Tri :=
  match wheel? d .FL, wheel? d .FR, wheel? d .RL, wheel? d .RR with
  | some fl, some fr, some rl, some rr => f fl fr rl rr
  | _, _, _, _ => .unknown

def V_1_2_side : CheckEntry where
  id := "V.1.2"
  reading := "each side"
  statement := "on each side, the fore-aft distance between the front and rear wheel centres is ≥ 1525 mm"
  decide d := withWheels d fun fl fr rl rr =>
    Tri.ofBool (decide (1525 ≤ rabs (fl.center.x - rl.center.x) ∧ 1525 ≤ rabs (fr.center.x - rr.center.x)))
  explain d := match wheel? d .FL, wheel? d .FR, wheel? d .RL, wheel? d .RR with
    | some fl, some fr, some rl, some rr =>
      let l := rabs (fl.center.x - rl.center.x)
      let r := rabs (fr.center.x - rr.center.x)
      [{ subject := "wheelbase", verdict := Tri.ofBool (decide (1525 ≤ l ∧ 1525 ≤ r)),
         detail := s!"left {fmt3 l} mm, right {fmt3 r} mm (min 1525)", value := some (ratF (min l r)),
         bound := some (.atLeast 1525), unit := "mm" }]
    | _, _, _, _ => [{ subject := "wheels", verdict := .unknown, detail := "the design has no wheels" }]

def V_1_2_axle : CheckEntry where
  id := "V.1.2"
  reading := "axle midpoints"
  statement := "the fore-aft distance between the midpoints of the front and rear wheel centres is ≥ 1525 mm"
  decide d := withWheels d fun fl fr rl rr =>
    Tri.ofBool (decide (1525 ≤ rabs ((fl.center.x + fr.center.x) / 2 - (rl.center.x + rr.center.x) / 2)))
  explain _ := []

def V_1_3_2 : CheckEntry where
  id := "V.1.3.2"
  statement := "the smaller of the front and rear tracks (lateral distance between wheel centres) is at least " ++
    "75% of the larger"
  decide d := withWheels d fun fl fr rl rr =>
    let f := rabs (fl.center.y - fr.center.y)
    let r := rabs (rl.center.y - rr.center.y)
    Tri.ofBool (decide (4 * min f r ≥ 3 * max f r))
  explain d := match wheel? d .FL, wheel? d .FR, wheel? d .RL, wheel? d .RR with
    | some fl, some fr, some rl, some rr =>
      let f := rabs (fl.center.y - fr.center.y)
      let r := rabs (rl.center.y - rr.center.y)
      [{ subject := "track", verdict := Tri.ofBool (decide (4 * min f r ≥ 3 * max f r)),
         detail := s!"front {fmt3 f} mm, rear {fmt3 r} mm", value := some (ratF (min f r / max f r)),
         bound := some (.atLeast 0.75) }]
    | _, _, _, _ => [{ subject := "wheels", verdict := .unknown, detail := "the design has no wheels" }]

def groundTri (d : Design) (limit : Rat) : Tri :=
  let sils := d.withRole .sideImpactLower
  if sils = [] then .unknown else Interval.leTri (bottomI d sils) limit

def groundFindings (d : Design) (limit : Rat) : List Finding :=
  let sils := d.withRole .sideImpactLower
  if sils = [] then [{ subject := "lower side impact", verdict := .unknown,
                       detail := "no lower side impact member" }]
  else
    let L := bottomI d sils
    [{ subject := "lower side impact", verdict := groundTri d limit,
       detail := s!"lowest point of the lower side impact members is {fmtI L} mm above the ground (max {fmt3 limit})",
       value := some (ratF L.mid), bound := some (.atMost (ratF limit)), unit := "mm" }]

def V_1_4_2 : CheckEntry where
  id := "V.1.4.2"
  statement := "the lowest point of the lower side impact members is at most 90 mm above the ground (z = 0)"
  decide d := groundTri d 90
  explain d := groundFindings d 90

def V_1_4_2_should : CheckEntry where
  id := "V.1.4.2"
  reading := "should: 75 mm"
  modality := .should
  statement := "the lowest point of the lower side impact members should be at most 75 mm above the ground"
  decide d := groundTri d 75
  explain d := groundFindings d 75

end Chassis
