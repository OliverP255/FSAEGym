import Chassis.Rules.Geometry

/-!
# Rules checked on a car layout, before the frame exists

A layout (`Chassis/Layout.lean`) gives the wheels, the 95th percentile driver
template, components as axis-aligned boxes (`Design.parts`) and points
(`Design.points`). The checks below read a part or point only through its
`role` and typed fields, never its name. Each one's statement over ℝ and its
proof are in `ChassisProofs/Rules/Layout.lean`.

Readings that the rule text leaves open, chosen with the team:

* shoulder level (T.3.4.2.c, upper limit for the brake light) is the template's
  shoulder circle centre; "at the driver's shoulder height" (T.9.3.1.c, master
  switch) is within that circle's height, centre ± 100 mm;
* F.8.5.7.a has no Front Bulkhead in a layout; it is checked against the
  Anti Intrusion Plate under input assumption A-PLATE-ON-BULKHEAD (the report
  marks it);
* F.8.6.3.a: the pedal box is the envelope of full travel and every adjustment
  position (the layout says so with `covers`), and clearance is the shortest
  distance from that box to the plate's rear face.
-/

namespace Chassis

def Design.part? (d : Design) (r : PartRole) : Option Part := d.parts.find? (·.role == r)
def Design.point? (d : Design) (r : PointRole) : Option NamedPoint := d.points.find? (·.role == r)

/-- A closed box `lo ≤ p ≤ hi`; a point is a box with `lo = hi`. -/
structure Box where
  name : String
  lo : Vec3
  hi : Vec3

/-- Every part and every point of the layout, as boxes. -/
def Design.boxes (d : Design) : List Box :=
  d.parts.map (fun p => ⟨p.name, p.min, p.max⟩) ++ d.points.map (fun q => ⟨q.name, q.at_, q.at_⟩)

def vecStr (p : Vec3) : String := s!"({fmt3 p.x}, {fmt3 p.y}, {fmt3 p.z})"

/-! ## V.1.1.c tyre keep-out zones -/

def keepOut : Rat := 75

/-- The V.1.1.c zone of one tyre, steered straight: in side view between the
vertical lines 75 mm ahead of and behind the tyre's outer diameter, laterally
between the wheel's two planes, at every height. Open: touching its boundary is
not entering it. -/
structure Zone where
  xlo : Rat
  xhi : Rat
  ylo : Rat
  yhi : Rat

def tyreZone (w : Wheel) : Zone :=
  ⟨w.center.x - w.radius - keepOut, w.center.x + w.radius + keepOut,
   w.center.y - w.width / 2, w.center.y + w.width / 2⟩

/-- `[lo, hi]` meets the open interval `(zlo, zhi)`. -/
def meets (lo hi zlo zhi : Rat) : Bool := decide (lo ≤ hi ∧ lo < zhi ∧ zlo < hi ∧ zlo < zhi)

/-- The box has a point inside the zone. -/
def enters (b : Box) (z : Zone) : Bool :=
  meets b.lo.x b.hi.x z.xlo z.xhi && meets b.lo.y b.hi.y z.ylo z.yhi && decide (b.lo.z ≤ b.hi.z)

def V_1_1_c : CheckEntry where
  id := "V.1.1.c"
  statement := "no part or point of the layout has a point strictly inside any tyre's keep-out zone: in side " ++
    "view from 75 mm ahead of to 75 mm behind the tyre's outer diameter, laterally between the wheel's planes, " ++
    "at any height (wheels steered straight)"
  decide d := if d.wheels.isEmpty then .unknown else
    Tri.ofBool (d.boxes.all fun b => d.wheels.all fun w => !enters b (tyreZone w))
  explain d :=
    if d.wheels.isEmpty then [{ subject := "wheels", verdict := .unknown, detail := "the layout has no wheels" }]
    else d.wheels.map fun w =>
      let z := tyreZone w
      let ins := d.boxes.filter (enters · z)
      { subject := s!"tyre {w.position.toString}", verdict := Tri.ofBool ins.isEmpty,
        detail := s!"zone x {fmt3 z.xlo}..{fmt3 z.xhi}, y {fmt3 z.ylo}..{fmt3 z.yhi}: " ++
          (if ins.isEmpty then "nothing inside" else "inside: " ++ ", ".intercalate (ins.map (·.name))) }

/-! ## F.8.2.1 Anti Intrusion Plate material -/

/-- The plate's thickness: the smallest extent of its box. -/
def Part.thickness (p : Part) : Rat :=
  Min.min (Min.min (p.max.x - p.min.x) (p.max.y - p.min.y)) (p.max.z - p.min.z)

def plateOK (p : Part) : Bool :=
  decide (p.construction = some .solid ∧
    ((p.material = some .steel ∧ 3 / 2 ≤ p.thickness) ∨ (p.material = some .aluminum ∧ 4 ≤ p.thickness)))

def plateTri (p : Part) : Tri :=
  if p.material = some .composite then .unknown else Tri.ofBool (plateOK p)

def matStr : Option PartMaterial → String
  | some .steel => "steel" | some .aluminum => "aluminium" | some .composite => "composite"
  | some .other => "other" | none => "not given"

def F_8_2_1 : CheckEntry where
  id := "F.8.2.1"
  statement := "the Anti Intrusion Plate is solid steel at least 1.5 mm thick or solid aluminium at least 4.0 mm " ++
    "thick (thickness = the smallest extent of its box); a composite plate (F.8.3) is not decided here"
  decide d := match d.part? .antiIntrusionPlate with
    | none => .unknown
    | some p => plateTri p
  explain d := match d.part? .antiIntrusionPlate with
    | none => [{ subject := "plate", verdict := .unknown, detail := "the layout has no part with role antiIntrusionPlate" }]
    | some p =>
      let lim : Rat := if p.material = some .aluminum then 4 else 3 / 2
      [{ subject := p.name, verdict := plateTri p,
         detail := s!"{matStr p.material}, {if p.construction = some .solid then "solid" else "not solid"}, " ++
           s!"{fmt3 p.thickness} mm thick (min {fmt3 lim})" ++
           (if p.material = some .composite then "; composite plates need F.8.3 evidence" else ""),
         value := some (ratF p.thickness), bound := some (.atLeast (ratF lim)), unit := "mm" }]

/-! ## F.8.5.7 Impact Attenuator orientation -/

def Part.midY (p : Part) : Rat := (p.min.y + p.max.y) / 2

def plateOnBulkheadId : String := "A-PLATE-ON-BULKHEAD"
def plateOnBulkheadStatement : String :=
  "the layout has no Front Bulkhead yet; the Anti Intrusion Plate covers the bulkhead's outside profile " ++
  "symmetrically, so its lateral centre is taken as the bulkhead's"

/-- End node indices of a member (first segment's start, last segment's end). -/
def Member.endIdx (m : Member) : List Nat :=
  match m.segments with
  | [] => []
  | s :: rest => [s.start, ((s :: rest).getLast (by simp)).stop]

def bulkheadNodes (d : Design) : List Nat := (d.withRole .frontBulkhead).flatMap (·.endIdx)

def ysOf (d : Design) (is : List Nat) : List Rat := is.map fun i => (d.pos i).y
def zsOf (d : Design) (is : List Nat) : List Rat := is.map fun i => (d.pos i).z
def lmin (l : List Rat) : Rat := l.foldl min (l.headD 0)
def lmax (l : List Rat) : Rat := l.foldl max (l.headD 0)

/-- Lateral centre of the Front Bulkhead: middle of its nodes' y extent. -/
def bulkheadMidY (d : Design) : Rat := (lmin (ysOf d (bulkheadNodes d)) + lmax (ysOf d (bulkheadNodes d))) / 2

def bulkheadBent (d : Design) : Bool := (d.withRole .frontBulkhead).any (·.hasArc)

/-- Against the Front Bulkhead when the design has one (straight members only);
otherwise against the plate, under A-PLATE-ON-BULKHEAD. -/
def attCentreTri (d : Design) (a : Part) : Tri :=
  if (d.withRole .frontBulkhead).isEmpty then
    match d.part? .antiIntrusionPlate with
    | some p => Tri.ofBool (decide (a.midY = p.midY))
    | none => .unknown
  else if bulkheadBent d then .unknown else Tri.ofBool (decide (a.midY = bulkheadMidY d))

def F_8_5_7_a : CheckEntry where
  id := "F.8.5.7.a"
  statement := "the Impact Attenuator's lateral centre (mid-y of its box) equals the Front Bulkhead's (middle of " ++
    "its nodes' y extent); with no bulkhead in the design, the Anti Intrusion Plate's (A-PLATE-ON-BULKHEAD)"
  decide d := match d.part? .impactAttenuator with
    | some a => attCentreTri d a
    | none => .unknown
  explain d := match d.part? .impactAttenuator with
    | some a =>
      let (what, c) := if (d.withRole .frontBulkhead).isEmpty then
          ("plate", ((d.part? .antiIntrusionPlate).map (·.midY)).getD 0) else ("Front Bulkhead", bulkheadMidY d)
      [{ subject := a.name, verdict := attCentreTri d a,
         detail := s!"attenuator centre y = {fmt3 a.midY}, {what} centre y = {fmt3 c} " ++
           s!"(offset {fmt3 (rabs (a.midY - c))} mm; must be 0)",
         value := some (ratF (rabs (a.midY - c))), bound := some (.atMost 0), unit := "mm" }]
    | none => [{ subject := "attenuator", verdict := .unknown,
                 detail := "the layout needs a part with role impactAttenuator" }]

def Part.width (p : Part) : Rat := p.max.y - p.min.y
def Part.height (p : Part) : Rat := p.max.z - p.min.z

def honeycombOK (a : Part) : Bool :=
  decide (a.kind = some .standardHoneycomb → a.width = 200 ∧ a.height = 100)

def F_8_5_7_b : CheckEntry where
  id := "F.8.5.7.b"
  statement := "a Standard Honeycomb attenuator's box is 200 mm wide (y) and 100 mm high (z)"
  decide d := match d.part? .impactAttenuator with
    | some a => if a.kind = none then .unknown else Tri.ofBool (honeycombOK a)
    | none => .unknown
  explain d := match d.part? .impactAttenuator with
    | some a =>
      if a.kind = some .standardHoneycomb then
        [{ subject := a.name, verdict := Tri.ofBool (honeycombOK a),
           detail := s!"{fmt3 a.width} mm wide x {fmt3 a.height} mm high (must be 200 x 100)" }]
      else if a.kind = none then [{ subject := a.name, verdict := .unknown, detail := "attenuator kind not given" }]
      else [{ subject := a.name, verdict := .yes, detail := "not a Standard Honeycomb: rule does not apply" }]
    | none => [{ subject := "attenuator", verdict := .unknown,
                 detail := "the layout has no part with role impactAttenuator" }]

/-! ## F.8.6.3.a pedal clearance to the plate's rear face -/

/-- Gap between `[a, b]` and `[c, d]` (0 if they overlap). -/
def gap (a b c d : Rat) : Rat := max 0 (max (c - b) (a - d))

/-- The plate's rear face: the box's face at its smallest x (x is forward). -/
def rearFace (p : Part) : Box := ⟨p.name, p.min, { p.max with x := p.min.x }⟩

def Box.nonempty (b : Box) : Bool := decide (b.lo.x ≤ b.hi.x ∧ b.lo.y ≤ b.hi.y ∧ b.lo.z ≤ b.hi.z)

/-- Squared shortest distance between two non-empty boxes. -/
def boxDist2 (b c : Box) : Rat :=
  gap b.lo.x b.hi.x c.lo.x c.hi.x ^ 2 + gap b.lo.y b.hi.y c.lo.y c.hi.y ^ 2 + gap b.lo.z b.hi.z c.lo.z c.hi.z ^ 2

def pedalClearance : Rat := 25

def clearTri (b c : Box) : Tri :=
  Tri.ofBool (!b.nonempty || !c.nonempty || decide (pedalClearance ^ 2 ≤ boxDist2 b c))

def pedalBoxOf (p : Part) : Box := ⟨p.name, p.min, p.max⟩

def F_8_6_3_a : CheckEntry where
  id := "F.8.6.3.a"
  statement := "the shortest distance from the pedal box (the envelope of full travel and every adjustment) to " ++
    "the Anti Intrusion Plate's rear face is at least 25 mm"
  decide d := match d.part? .pedalBox, d.part? .antiIntrusionPlate with
    | some pb, some p => if pb.coversFullTravel then clearTri (pedalBoxOf pb) (rearFace p) else .unknown
    | _, _ => .unknown
  explain d := match d.part? .pedalBox, d.part? .antiIntrusionPlate with
    | some pb, some p =>
      if !pb.coversFullTravel then
        [{ subject := pb.name, verdict := .unknown,
           detail := "the pedal box is not declared to cover full travel and adjustment (covers)" }]
      else
        let d2 := boxDist2 (pedalBoxOf pb) (rearFace p)
        let I := Interval.sqrt d2
        [{ subject := pb.name, verdict := clearTri (pedalBoxOf pb) (rearFace p),
           detail := s!"{fmtI I} mm to the plate's rear face at x = {fmt3 p.min.x} (min 25)",
           value := some (ratF I.mid), bound := some (.atLeast 25), unit := "mm" }]
    | _, _ => [{ subject := "pedal box", verdict := .unknown,
                 detail := "the layout needs parts with roles pedalBox and antiIntrusionPlate" }]

/-! ## T.3.4.2.c brake light height and position -/

def shoulderRadius : Rat := 100

def lightHeightOK (d : Design) (t : DriverTemplate) (l : Vec3) : Bool :=
  decide ((∀ w ∈ d.wheels, w.center.z ≤ l.z) ∧ l.z ≤ t.shoulder.z)

def lightTri (d : Design) (t : DriverTemplate) (l : Vec3) : Tri :=
  (Tri.ofBool (lightHeightOK d t l)).and (if l.y = 0 then .yes else .unknown)

def T_3_4_2_c : CheckEntry where
  id := "T.3.4.2.c"
  statement := "the brake light is no lower than every wheel centre and no higher than the template's shoulder " ++
    "circle centre, and on the vehicle centreline (y = 0; 'approximately' has no formal tolerance, so an " ++
    "off-centre light is undetermined)"
  decide d := match d.driverTemplate, d.point? .brakeLight with
    | some t, some l => if d.wheels.isEmpty then .unknown else lightTri d t l.at_
    | _, _ => .unknown
  explain d := match d.driverTemplate, d.point? .brakeLight with
    | some t, some l =>
      if d.wheels.isEmpty then [{ subject := "wheels", verdict := .unknown, detail := "the layout has no wheels" }]
      else
        let wz := d.wheels.foldl (fun m w => max m w.center.z) (d.wheels.head!.center.z)
        let z := l.at_.z
        [{ subject := l.name, verdict := Tri.ofBool (lightHeightOK d t l.at_),
           detail := s!"z = {fmt3 z}: must be from {fmt3 wz} (highest wheel centre) to {fmt3 t.shoulder.z} " ++
             "(shoulder circle centre)",
           value := some (ratF z), bound := some (.within (ratF wz) (ratF t.shoulder.z)), unit := "mm" },
         { subject := s!"{l.name} lateral", verdict := if l.at_.y = 0 then .yes else .unknown,
           detail := s!"y = {fmt3 l.at_.y} mm from the centreline" }]
    | _, _ => [{ subject := "brake light", verdict := .unknown,
                 detail := "the layout needs a driver template and a point with role brakeLight" }]

/-! ## T.9.3.1 master switch location -/

def T_9_3_1_a : CheckEntry where
  id := "T.9.3.1.a"
  statement := "the primary master switch is on the driver's right (y < 0; y is to the left)"
  decide d := match d.point? .primaryMasterSwitch with
    | some s => Tri.ofBool (decide (s.at_.y < 0))
    | none => .unknown
  explain d := match d.point? .primaryMasterSwitch with
    | some s => [{ subject := s.name, verdict := Tri.ofBool (decide (s.at_.y < 0)),
                   detail := s!"y = {fmt3 s.at_.y} (must be below 0)",
                   value := some (ratF s.at_.y), bound := some (.below 0), unit := "mm" }]
    | none => [{ subject := "master switch", verdict := .unknown,
                 detail := "the layout has no point with role primaryMasterSwitch" }]

def switchHeightOK (t : DriverTemplate) (s : Vec3) : Bool :=
  decide (t.shoulder.z - shoulderRadius ≤ s.z ∧ s.z ≤ t.shoulder.z + shoulderRadius)

def T_9_3_1_c : CheckEntry where
  id := "T.9.3.1.c"
  statement := "the primary master switch is within the height of the template's shoulder circle (centre ± 100 mm)"
  decide d := match d.driverTemplate, d.point? .primaryMasterSwitch with
    | some t, some s => Tri.ofBool (switchHeightOK t s.at_)
    | _, _ => .unknown
  explain d := match d.driverTemplate, d.point? .primaryMasterSwitch with
    | some t, some s =>
      [{ subject := s.name, verdict := Tri.ofBool (switchHeightOK t s.at_),
         detail := s!"z = {fmt3 s.at_.z}: must be from {fmt3 (t.shoulder.z - shoulderRadius)} to " ++
           s!"{fmt3 (t.shoulder.z + shoulderRadius)}",
         value := some (ratF s.at_.z),
         bound := some (.within (ratF (t.shoulder.z - shoulderRadius)) (ratF (t.shoulder.z + shoulderRadius))),
         unit := "mm" }]
    | _, _ => [{ subject := "master switch", verdict := .unknown,
                 detail := "the layout needs a driver template and a point with role primaryMasterSwitch" }]

end Chassis
