import Chassis.Rules.Geometry

/-!
# Batch E: the driver template (F.5.6.4, F.5.6.5)

The design records the F.5.6.5 template as placed per F.5.6.6 (its hip,
shoulder and head circle centres). F.5.6.6 itself, how the template is placed
against the seat, pedals and head restraint, needs evidence: those parts are
not in the model.

Readings (agreed with the team, 2026-11-27):
* "the top of the Main Hoop / Front Hoop" is its top-most outer surface;
* "a minimum of 50 mm from the straight line" means the helmet circle lies
  entirely below the full line through the two points, every point of it at
  least 50 mm from that line.

Everything is in side view (x, z), as the template is two-dimensional. The
side-view position of a hoop's top is formalised for a hoop that lies in a
front-view plane (every centreline point has the same x, so the hoop is
vertical in side view). For a hoop that leans in side view these checks report
undetermined.
-/

namespace Chassis

/-- Radius (mm) of the 300 mm head (with helmet) circle of F.5.6.5. -/
def helmetRadius : Rat := 150
/-- F.5.6.4.a/b clearance (mm). -/
def helmetClearance : Rat := 50
/-- F.5.6.5 centre distances (mm). -/
def hipToShoulder : Rat := 490
def shoulderToHead : Rat := 280
/-- Tolerance (mm) on the template's centre distances and on its centres sharing
one side-view plane: the exporter's merge tolerance. -/
def templateTol : Rat := 1 / 1000

/-! ## F.5.6.5 template dimensions -/

/-- Squared side-view distance. -/
def sideDist2 (a b : Vec3) : Rat := (a.x - b.x) * (a.x - b.x) + (a.z - b.z) * (a.z - b.z)

/-- The template has the F.5.6.5 dimensions: its centres lie in one side-view
plane, and the hip–shoulder and shoulder–head centre distances are 490 and
280 mm, each within `templateTol`. -/
def TemplateDims (t : DriverTemplate) : Prop :=
  rabs (t.hip.y - t.shoulder.y) ≤ templateTol ∧ rabs (t.shoulder.y - t.head.y) ≤ templateTol ∧
  (hipToShoulder - templateTol) * (hipToShoulder - templateTol) ≤ sideDist2 t.hip t.shoulder ∧
  sideDist2 t.hip t.shoulder ≤ (hipToShoulder + templateTol) * (hipToShoulder + templateTol) ∧
  (shoulderToHead - templateTol) * (shoulderToHead - templateTol) ≤ sideDist2 t.shoulder t.head ∧
  sideDist2 t.shoulder t.head ≤ (shoulderToHead + templateTol) * (shoulderToHead + templateTol)

instance (t : DriverTemplate) : Decidable (TemplateDims t) := by unfold TemplateDims; infer_instance

def noTemplate : Finding :=
  { subject := "driver template", verdict := .unknown,
    detail := "the design has no driver template (draw it with drawing.draw_driver_template)" }

def F_5_6_5 : CheckEntry where
  id := "F.5.6.5"
  statement := "the design's driver template has the F.5.6.5 dimensions: hip, shoulder and head centres in one " ++
    "side-view plane, hip to shoulder 490 mm and shoulder to head 280 mm (each within 0.001 mm); the circle " ++
    "sizes (200, 200, 300 mm) are fixed by the rule"
  decide d := match d.driverTemplate with
    | none => .unknown
    | some t => Tri.ofBool (decide (TemplateDims t))
  explain d := match d.driverTemplate with
    | none => [noTemplate]
    | some t =>
      [{ subject := "driver template", verdict := Tri.ofBool (decide (TemplateDims t)),
         detail := s!"hip to shoulder {fmtI (Interval.sqrt (sideDist2 t.hip t.shoulder))} mm (490), shoulder to " ++
           s!"head {fmtI (Interval.sqrt (sideDist2 t.shoulder t.head))} mm (280); centre y {fmt3 t.hip.y}, " ++
           s!"{fmt3 t.shoulder.y}, {fmt3 t.head.y} mm" }]

/-! ## Where a hoop is in side view -/

/-- The x of a piece that lies in a front-view plane: a line with both ends at
the same x; a bend whose axis is along x and whose ends share x. -/
def Segment.frontX? (d : Design) (s : Segment) : Option Rat :=
  match s with
  | .line _ _ => if (s.a d).x = (s.b d).x then some (s.a d).x else none
  | .arc _ _ _ =>
    if s.inFrontPlane d ∧ (s.axisN d).x ≠ 0 ∧ (s.b d).x = (s.a d).x then some (s.a d).x else none

/-- The x of the front-view plane every piece of every member with role `r`
lies in; `none` if they do not share one, or there are no pieces. -/
def roleFrontX? (d : Design) (r : Role) : Option Rat :=
  match (d.withRole r).flatMap (fun m => m.segments.map (·.frontX? d)) with
  | [] => none
  | some x :: rest => if rest.all (· == some x) then some x else none
  | none :: _ => none

/-- Rear-most point (min x) of the surfaces of the members with role `r`. -/
def roleRearI (d : Design) (r : Role) : Interval :=
  Interval.scale (-1) (pairsSupI d .back (membersPairs 1 (d.withRole r)))

/-! ## Helmet below a line -/

/-- Enclosure of `x²` for `x` in `D`. -/
def sqI (D : Interval) : Interval :=
  if 0 ≤ D.lo then ⟨D.lo * D.lo, D.hi * D.hi⟩
  else if D.hi ≤ 0 then ⟨D.hi * D.hi, D.lo * D.lo⟩
  else ⟨0, max (D.lo * D.lo) (D.hi * D.hi)⟩

/-- `N` for the line through (ax, az), (bx, bz) and centre (kx, kz):
`(L(kx) − kz)·|bx − ax|`, where L is the line's height; affine in az and bz. -/
def belowN (ax : Rat) (aZ : Interval) (bx : Rat) (bZ : Interval) (kx kz : Rat) : Interval :=
  let w := rabs (bx - ax)
  let sg : Rat := if ax < bx then 1 else -1
  let c := sg * (kx - ax)
  Interval.add (Interval.add (Interval.scale (w - c) aZ) (Interval.scale c bZ)) (Interval.exact (-(kz * w)))

/-- `Q = |bx − ax|² + (bz − az)²`. -/
def belowQ (ax : Rat) (aZ : Interval) (bx : Rat) (bZ : Interval) : Interval :=
  Interval.add (sqI (Interval.sub bZ aZ)) (Interval.exact (rabs (bx - ax) * rabs (bx - ax)))

/-- Decides: every point of the side-view disk of radius `ρ` about (kx, kz) lies
below the line through (ax, az) and (bx, bz), at least `g` from it, for the
heights az ∈ aZ, bz ∈ bZ. The condition is `N ≥ (ρ + g)·√Q`. -/
def belowLineTri (ax : Rat) (aZ : Interval) (bx : Rat) (bZ : Interval) (kx kz ρ g : Rat) : Tri :=
  if ax = bx then .unknown else
    let N := belowN ax aZ bx bZ kx kz
    let Q := belowQ ax aZ bx bZ
    let R := ρ + g
    if 0 ≤ N.lo ∧ R * R * Q.hi ≤ N.lo * N.lo then .yes
    else if N.hi < 0 ∨ (0 ≤ N.hi ∧ N.hi * N.hi < R * R * Q.lo) then .no
    else .unknown

/-- Clearance (mm, for messages): how far the helmet's nearest point is below the line. -/
def belowClearance (ax : Rat) (aZ : Interval) (bx : Rat) (bZ : Interval) (kx kz : Rat) : Float :=
  let N := ratF (belowN ax aZ bx bZ kx kz).mid
  let Q := ratF (belowQ ax aZ bx bZ).mid
  N / Float.sqrt Q - ratF helmetRadius

def Member.endPairs (d : Design) (m : Member) : List (Vec3 × Vec3) :=
  match m.ends d with
  | [p, q] => [(p, q), (q, p)]
  | _ => []

def helmetStr (t : DriverTemplate) : String :=
  s!"helmet (300 mm circle centred at x {fmt3 t.head.x}, z {fmt3 t.head.z})"

def leanMsg (r : Role) : String :=
  s!"the {r.toString} is not in a front-view plane (it leans in side view, or its pieces do not share one x): " ++
  "the side-view position of its top is not formalised yet"

/-! ## F.5.6.4.a -/

def F_5_6_4_a : CheckEntry where
  id := "F.5.6.4.a"
  statement := "in side view, the driver template's helmet circle lies entirely below the straight line through " ++
    "the top-most outer surfaces of the Main Hoop and the Front Hoop, every point of it at least 50 mm from that " ++
    "line (formalised for hoops in front-view planes)"
  decide d := match d.driverTemplate with
    | none => .unknown
    | some t => match roleFrontX? d .mainHoop, roleFrontX? d .frontHoop with
      | some x0, some x1 => belowLineTri x0 (roleTopI d .mainHoop) x1 (roleTopI d .frontHoop) t.head.x t.head.z
          helmetRadius helmetClearance
      | _, _ => .unknown
  explain d := match d.driverTemplate with
    | none => [noTemplate]
    | some t => match roleFrontX? d .mainHoop, roleFrontX? d .frontHoop with
      | some x0, some x1 =>
        let mh := roleTopI d .mainHoop
        let fh := roleTopI d .frontHoop
        let clr := belowClearance x0 mh x1 fh t.head.x t.head.z
        [{ subject := "driver template", verdict := belowLineTri x0 mh x1 fh t.head.x t.head.z helmetRadius helmetClearance,
           detail := s!"{helmetStr t}: its nearest point is {fmtF3 clr} mm below the line from the Main Hoop top " ++
             s!"(x {fmt3 x0}, z {fmtI mh}) to the Front Hoop top (x {fmt3 x1}, z {fmtI fh}) (min 50)",
           value := some clr, bound := some (.atLeast (ratF helmetClearance)), unit := "mm" }]
      | none, _ => [{ subject := "Main Hoop", verdict := .unknown, detail := leanMsg .mainHoop }]
      | _, none => [{ subject := "Front Hoop", verdict := .unknown, detail := leanMsg .frontHoop }]

/-! ## F.5.6.4.b -/

/-- `p` is a brace end on the Main Hoop and `q`, the other end, is rearward of it. -/
def rearwardTri (d : Design) (pq : Vec3 × Vec3) : Tri :=
  (onRoleTri d pq.1 .mainHoop).and (Tri.ofBool (decide (pq.2.x < pq.1.x)))

def rearLineTri (d : Design) (t : DriverTemplate) (q : Vec3) : Tri :=
  match roleFrontX? d .mainHoop with
  | some x0 => belowLineTri x0 (roleTopI d .mainHoop) q.x (Interval.exact q.z) t.head.x t.head.z
      helmetRadius helmetClearance
  | none => .unknown

def F_5_6_4_b : CheckEntry where
  id := "F.5.6.4.b"
  statement := "for every Main Hoop Brace that runs rearward from the Main Hoop, the driver template's helmet " ++
    "circle lies entirely below the straight line (side view) through the Main Hoop's top-most outer surface and " ++
    "the brace's other end (its centreline end node), every point of it at least 50 mm from that line " ++
    "(formalised for a Main Hoop in a front-view plane)"
  decide d := match d.driverTemplate with
    | none => .unknown
    | some t => Tri.all (d.withRole .mainHoopBrace) fun b => Tri.all (b.endPairs d) fun pq =>
        Tri.imp (rearwardTri d pq) (rearLineTri d t pq.2)
  explain d := match d.driverTemplate with
    | none => [noTemplate]
    | some t =>
      let rs := (d.withRole .mainHoopBrace).flatMap fun b =>
        ((b.endPairs d).filter fun pq => rearwardTri d pq != .no).map (b, ·)
      if rs.isEmpty then [{ subject := "Main Hoop Braces", verdict := .yes,
                            detail := "no Main Hoop Brace runs rearward from the Main Hoop, so this does not apply" }]
      else rs.map fun (b, pq) =>
        match roleFrontX? d .mainHoop with
        | none => { subject := b.id, verdict := .unknown, detail := leanMsg .mainHoop }
        | some x0 =>
          let mh := roleTopI d .mainHoop
          let q := pq.2
          let clr := belowClearance x0 mh q.x (Interval.exact q.z) t.head.x t.head.z
          { subject := b.id, verdict := Tri.imp (rearwardTri d pq) (rearLineTri d t q),
            detail := s!"{helmetStr t}: its nearest point is {fmtF3 clr} mm below the line from the Main Hoop " ++
              s!"top (x {fmt3 x0}, z {fmtI mh}) to the brace end (x {fmt3 q.x}, z {fmt3 q.z}) (min 50)",
            value := some clr, bound := some (.atLeast (ratF helmetClearance)), unit := "mm" }

/-! ## F.5.6.4.c -/

/-- `p` is a brace end on the Main Hoop and `q`, the other end, is forward of it. -/
def forwardTri (d : Design) (pq : Vec3 × Vec3) : Tri :=
  (onRoleTri d pq.1 .mainHoop).and (Tri.ofBool (decide (pq.1.x < pq.2.x)))

def anyForwardTri (d : Design) : Tri :=
  Tri.any (d.withRole .mainHoopBrace) fun b => Tri.any (b.endPairs d) (forwardTri d)

def rearSurfaceTri (d : Design) (t : DriverTemplate) : Tri :=
  match roleFrontX? d .mainHoop with
  | some _ => Interval.leI (roleRearI d .mainHoop) (Interval.exact (t.head.x - helmetRadius))
  | none => .unknown

def F_5_6_4_c : CheckEntry where
  id := "F.5.6.4.c"
  statement := "if a Main Hoop Brace runs forward from the Main Hoop, no point of the driver template's helmet " ++
    "circle is rearward of the Main Hoop's rear-most surface (side view) (formalised for a Main Hoop in a " ++
    "front-view plane)"
  decide d := match d.driverTemplate with
    | none => .unknown
    | some t => Tri.imp (anyForwardTri d) (rearSurfaceTri d t)
  explain d := match d.driverTemplate with
    | none => [noTemplate]
    | some t =>
      if anyForwardTri d == .no then
        [{ subject := "Main Hoop Braces", verdict := .yes,
           detail := "no Main Hoop Brace runs forward from the Main Hoop, so this does not apply" }]
      else match roleFrontX? d .mainHoop with
        | none => [{ subject := "Main Hoop", verdict := .unknown, detail := leanMsg .mainHoop }]
        | some _ =>
          let rear := roleRearI d .mainHoop
          let gap := ratF (t.head.x - helmetRadius) - ratF rear.mid
          [{ subject := "driver template", verdict := Tri.imp (anyForwardTri d) (rearSurfaceTri d t),
             detail := s!"{helmetStr t}: its rear-most point (x {fmt3 (t.head.x - helmetRadius)}) is " ++
               s!"{fmtF3 (if gap < 0 then -gap else gap)} mm {if gap < 0 then "rearward" else "forward"} of the " ++
               s!"Main Hoop's rear surface (x {fmtI rear}); a Main Hoop Brace runs forward",
             value := some gap, bound := some (.atLeast 0), unit := "mm" }]

end Chassis
