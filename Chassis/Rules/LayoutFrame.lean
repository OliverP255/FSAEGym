import Chassis.Rules.Layout

/-!
# Rules that need the layout and the frame together

`layout-check LAYOUT --frame DESIGN` merges a frame (`design.json`: nodes,
members, steering wheel) with a layout (wheels, driver template, parts, points).
These checks read both. Each one's statement and proof is in
`ChassisProofs/Rules/LayoutFrame.lean`.

Front Bulkhead structure (F.8.6.3.b) is every member with role `frontBulkhead`
or `frontBulkheadDiagonal`. Clearance is measured to the tube's outside: a round
tube is every point within `od / 2` of its centreline. Square tubes and bent
bulkhead members are not formalised here and give "undetermined".
-/

namespace Chassis

def bulkheadStructure (d : Design) : List Member := d.withRoles [.frontBulkhead, .frontBulkheadDiagonal]

/-! ## F.8.6.3.b pedal clearance to the Front Bulkhead structure -/

/-- Point `a + t (b − a)` of a centreline. -/
def lerp (a b : Vec3) (t : Rat) : Vec3 :=
  ⟨a.x + t * (b.x - a.x), a.y + t * (b.y - a.y), a.z + t * (b.z - a.z)⟩

/-- The axis-aligned box spanned by a straight centreline. -/
def segBox (a b : Vec3) : Box :=
  ⟨"", ⟨min a.x b.x, min a.y b.y, min a.z b.z⟩, ⟨max a.x b.x, max a.y b.y, max a.z b.z⟩⟩

def clampQ (lo hi v : Rat) : Rat := max lo (min hi v)

def clampBox (b : Box) (p : Vec3) : Vec3 :=
  ⟨clampQ b.lo.x b.hi.x p.x, clampQ b.lo.y b.hi.y p.y, clampQ b.lo.z b.hi.z p.z⟩

def dist2 (p q : Vec3) : Rat := (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2

def Box.has (b : Box) (p : Vec3) : Bool :=
  decide (b.lo.x ≤ p.x ∧ p.x ≤ b.hi.x ∧ b.lo.y ≤ p.y ∧ p.y ≤ b.hi.y ∧ b.lo.z ≤ p.z ∧ p.z ≤ b.hi.z)

/-- Parameter of the centreline point nearest `p` (clamped to the segment). -/
def projT (a b p : Vec3) : Rat :=
  let u := b - a
  let n := u.normSq
  if n = 0 then 0 else clamp01 ((p - a).dot u / n)

/-- Alternating projections between the box and the centreline: a candidate
closest pair, used only as a witness for a failure. -/
def witnessT (bx : Box) (a b : Vec3) : Nat → Rat → Rat
  | 0, t => t
  | k + 1, t => witnessT bx a b k (projT a b (clampBox bx (lerp a b t)))

/-- Clearance `c` from box `bx` to the outside of a round tube of radius `r`
on the straight centreline `a b`. Yes: the gap between the box and the
centreline's bounding box is already enough. No: a witness pair is too close.
Otherwise undetermined. -/
def tubeClearTri (c : Rat) (bx : Box) (a b : Vec3) (r : Rat) : Tri :=
  let B := (c + r) ^ 2
  if !bx.nonempty then .yes
  else if B ≤ boxDist2 bx (segBox a b) then .yes
  else
    let t := witnessT bx a b 12 (1 / 2)
    let q := lerp a b t
    let p := clampBox bx q
    if decide (0 ≤ t ∧ t ≤ 1) && bx.has p && decide (dist2 p q < B) then .no else .unknown

def segClearTri (d : Design) (c : Rat) (bx : Box) (m : Member) : Segment → Tri
  | .line i j => if m.profile.shape = .round then tubeClearTri c bx (d.pos i) (d.pos j) (m.profile.od / 2) else .unknown
  | .arc .. => .unknown

def bulkheadClearTri (d : Design) (bx : Box) : Tri :=
  Tri.all (bulkheadStructure d) fun m => Tri.all m.segments (segClearTri d pedalClearance bx m)

def F_8_6_3_b : CheckEntry where
  id := "F.8.6.3.b"
  statement := "every point of the pedal box (full travel and adjustment) is at least 25 mm from the outside of " ++
    "every Front Bulkhead and bulkhead diagonal tube (round, straight tubes; others are undetermined)"
  decide d := match d.part? .pedalBox with
    | some pb => if pb.coversFullTravel && !(bulkheadStructure d).isEmpty then bulkheadClearTri d (pedalBoxOf pb)
                 else .unknown
    | none => .unknown
  explain d := match d.part? .pedalBox with
    | some pb =>
      if (bulkheadStructure d).isEmpty then
        [{ subject := pb.name, verdict := .unknown, detail := "the design has no Front Bulkhead members" }]
      else if !pb.coversFullTravel then
        [{ subject := pb.name, verdict := .unknown,
           detail := "the pedal box is not declared to cover full travel and adjustment (covers)" }]
      else (bulkheadStructure d).map fun m =>
        let v := Tri.all m.segments (segClearTri d pedalClearance (pedalBoxOf pb) m)
        let near := m.segments.filterMap fun s => match s with
          | .line i j =>
            let g := boxDist2 (pedalBoxOf pb) (segBox (d.pos i) (d.pos j))
            some ((Interval.sqrt g).mid - m.profile.od / 2)
          | .arc .. => none
        let lo := near.foldl min (near.headD 0)
        { subject := m.id, verdict := v,
          detail := s!"about {fmt3 lo} mm from the pedal box to the tube's outside (min 25)",
          value := some (ratF lo), bound := some (.atLeast 25), unit := "mm" }
    | none => [{ subject := "pedal box", verdict := .unknown, detail := "the layout has no part with role pedalBox" }]

/-! ## F.8.6.3.c pedal clearance to non-crushable items -/

/-- Non-crushable items (F.8.6.3.c names batteries, master cylinders and hydraulic reservoirs). -/
def nonCrushables (d : Design) : List Part :=
  d.parts.filter fun p => p.role == .nonCrushable || p.role == .lowVoltageBattery ||
    p.role == .brakeMasterCylinder || p.role == .brakeReservoir

def F_8_6_3_c : CheckEntry where
  id := "F.8.6.3.c"
  statement := "every point of the pedal box (full travel and adjustment) is at least 25 mm from every point of " ++
    "every part tagged nonCrushable (master cylinders, reservoirs, batteries)"
  decide d := match d.part? .pedalBox with
    | some pb => if pb.coversFullTravel && !(nonCrushables d).isEmpty then
        Tri.all (nonCrushables d) fun q => clearTri (pedalBoxOf pb) (pedalBoxOf q) else .unknown
    | none => .unknown
  explain d := match d.part? .pedalBox with
    | some pb =>
      if (nonCrushables d).isEmpty then
        [{ subject := pb.name, verdict := .unknown, detail := "no part is tagged nonCrushable" }]
      else (nonCrushables d).map fun q =>
        let I := Interval.sqrt (boxDist2 (pedalBoxOf pb) (pedalBoxOf q))
        { subject := q.name, verdict := if pb.coversFullTravel then clearTri (pedalBoxOf pb) (pedalBoxOf q) else .unknown,
          detail := s!"{fmtI I} mm from the pedal box (min 25)",
          value := some (ratF I.mid), bound := some (.atLeast 25), unit := "mm" }
    | none => [{ subject := "pedal box", verdict := .unknown, detail := "the layout has no part with role pedalBox" }]

/-! ## F.8.5.6.a attenuator height -/

def F_8_5_6_a : CheckEntry where
  id := "F.8.5.6.a"
  statement := "the Impact Attenuator's bottom (its box's lowest z) is at most 175 mm above the lowest point of " ++
    "the bottom of the Lower Side Impact members"
  decide d := match d.part? .impactAttenuator with
    | some a => if (d.withRole .sideImpactLower).isEmpty then .unknown
                else Interval.geTri (bottomI d (d.withRole .sideImpactLower)) (a.min.z - 175)
    | none => .unknown
  explain d := match d.part? .impactAttenuator with
    | some a =>
      if (d.withRole .sideImpactLower).isEmpty then
        [{ subject := a.name, verdict := .unknown, detail := "the design has no Lower Side Impact members" }]
      else
        let L := bottomI d (d.withRole .sideImpactLower)
        let v := Interval.geTri L (a.min.z - 175)
        [{ subject := a.name, verdict := v,
           detail := s!"bottom at z = {fmt3 a.min.z}, {fmtI (Interval.sub (Interval.exact a.min.z) L)} mm above " ++
             s!"the Lower Side Impact bottom at {fmtI L} (max 175)",
           value := some (ratF (a.min.z - L.mid)), bound := some (.atMost 175), unit := "mm" }]
    | none => [{ subject := "attenuator", verdict := .unknown,
                 detail := "the layout has no part with role impactAttenuator" }]

/-! ## F.8.4.3 bulkhead diagonal or X-brace -/

/-- Bulkhead nodes at a corner of its extent (lowest or highest y and z). -/
def IsCorner (d : Design) (i : Nat) : Prop :=
  let ns := bulkheadNodes d
  ((d.pos i).y = lmin (ysOf d ns) ∨ (d.pos i).y = lmax (ysOf d ns)) ∧
  ((d.pos i).z = lmin (zsOf d ns) ∨ (d.pos i).z = lmax (zsOf d ns))

instance (d : Design) (i : Nat) : Decidable (IsCorner d i) := by unfold IsCorner; infer_instance

/-- A `frontBulkheadDiagonal` member joins nodes `i` and `j` (either way round). -/
def DiagEdge (d : Design) (i j : Nat) : Prop :=
  ∃ m ∈ d.withRole .frontBulkheadDiagonal, m.endIdx = [i, j] ∨ m.endIdx = [j, i]

instance (d : Design) (i j : Nat) : Decidable (DiagEdge d i j) := by unfold DiagEdge; infer_instance

def diagNodes (d : Design) : List Nat := (d.withRole .frontBulkheadDiagonal).flatMap (·.endIdx)

/-- Two opposite corners of the bulkhead (different y and z) are joined by one
diagonal member, or by two meeting at a node (an X-brace's centre). -/
def HasDiagonal (d : Design) : Prop :=
  ∃ i ∈ bulkheadNodes d, ∃ j ∈ bulkheadNodes d, IsCorner d i ∧ IsCorner d j ∧
    (d.pos i).y ≠ (d.pos j).y ∧ (d.pos i).z ≠ (d.pos j).z ∧
    (DiagEdge d i j ∨ ∃ k ∈ diagNodes d, DiagEdge d i k ∧ DiagEdge d k j)

instance (d : Design) : Decidable (HasDiagonal d) := by unfold HasDiagonal; infer_instance

/-- Outside profile of the bulkhead: centreline extent plus the largest tube size. -/
def bulkheadOd (d : Design) : Rat := (d.withRole .frontBulkhead).foldl (fun m x => max m x.profile.od) 0

def ProfileLarge (d : Design) : Prop :=
  let ns := bulkheadNodes d
  400 < lmax (ysOf d ns) - lmin (ysOf d ns) + bulkheadOd d ∨ 350 < lmax (zsOf d ns) - lmin (zsOf d ns) + bulkheadOd d

instance (d : Design) : Decidable (ProfileLarge d) := by unfold ProfileLarge; infer_instance

def NeedsDiagonal (d : Design) : Prop :=
  (∃ a ∈ d.parts, a.role = .impactAttenuator ∧ a.kind = some .standardHoneycomb) ∨ ProfileLarge d

instance (d : Design) : Decidable (NeedsDiagonal d) := by unfold NeedsDiagonal; infer_instance

def F_8_4_3 : CheckEntry where
  id := "F.8.4.3"
  statement := "with a Standard Honeycomb attenuator or a bulkhead outside profile over 400 x 350 mm, two opposite " ++
    "corners of the Front Bulkhead are joined by a frontBulkheadDiagonal member, or two meeting at a node " ++
    "(geometry of F.8.4.3.a only; its tube size and 30 kN attachments, and F.8.4.3.b testing, are not checked " ++
    "here, so without a diagonal the rule is undetermined)"
  decide d := if (d.withRole .frontBulkhead).isEmpty then .unknown
    else if decide (NeedsDiagonal d) then (if decide (HasDiagonal d) then .yes else .unknown) else .yes
  explain d :=
    if (d.withRole .frontBulkhead).isEmpty then
      [{ subject := "Front Bulkhead", verdict := .unknown, detail := "the design has no Front Bulkhead members" }]
    else if decide (NeedsDiagonal d) then
      [{ subject := "Front Bulkhead", verdict := if decide (HasDiagonal d) then .yes else .unknown,
         detail := if decide (HasDiagonal d) then "a diagonal joins two opposite corners"
           else "needs a diagonal or X-brace across the opening (F.8.4.3.a) or F.8.4.3.b test evidence; " ++
             "no frontBulkheadDiagonal member joins two opposite corners" }]
    else [{ subject := "Front Bulkhead", verdict := .yes,
            detail := "not a Standard Honeycomb attenuator, and the profile is within 400 x 350 mm" }]

/-! ## T.1.4.4 controls below the Front Hoop top -/

/-- Decides `x < y` for two interval-enclosed values. -/
def ltI (a b : Interval) : Tri :=
  if a.hi < b.lo then .yes else if b.hi ≤ a.lo then .no else .unknown

def partsWith (d : Design) (r : PartRole) : List Part := d.parts.filter (·.role == r)
def pointsWith (d : Design) (r : PointRole) : List NamedPoint := d.points.filter (·.role == r)

def controlsTri (d : Design) : Tri :=
  let fh := roleTopI d .frontHoop
  (match d.steeringWheel with
   | some sw => ltI sw.topI fh
   | none => .yes).and
  ((Tri.all (partsWith d .control) fun p => Interval.gtTri fh p.max.z).and
   (Tri.all (pointsWith d .control) fun q => Interval.gtTri fh q.at_.z))

def T_1_4_4 : CheckEntry where
  id := "T.1.4.4"
  statement := "the steering wheel's outer circle (every angular position) and every part or point tagged control " ++
    "(its envelope over every operational position) is strictly below the top-most point of the Front Hoop's surface"
  decide d := if (d.withRole .frontHoop).isEmpty then .unknown else controlsTri d
  explain d :=
    if (d.withRole .frontHoop).isEmpty then
      [{ subject := "Front Hoop", verdict := .unknown, detail := "the design has no Front Hoop" }]
    else
      let fh := roleTopI d .frontHoop
      let gap (z : Rat) : Float := ratF (fh.mid - z)
      (match d.steeringWheel with
       | some sw => [{ subject := "steering wheel", verdict := ltI sw.topI fh,
                       detail := s!"top {fmtI sw.topI} mm, Front Hoop top {fmtI fh} mm",
                       value := some (ratF (Interval.sub fh sw.topI).mid), bound := some (.above 0), unit := "mm" }]
       | none => []) ++
      (partsWith d .control).map (fun p =>
        { subject := p.name, verdict := Interval.gtTri fh p.max.z,
          detail := s!"top {fmt3 p.max.z} mm, Front Hoop top {fmtI fh} mm",
          value := some (gap p.max.z), bound := some (.above 0), unit := "mm" }) ++
      (pointsWith d .control).map (fun q =>
        { subject := q.name, verdict := Interval.gtTri fh q.at_.z,
          detail := s!"z = {fmt3 q.at_.z} mm, Front Hoop top {fmtI fh} mm",
          value := some (gap q.at_.z), bound := some (.above 0), unit := "mm" })

/-! ## T.9.2.1 batteries below the Shoulder Belt Mount -/

def batteriesTri (d : Design) : Tri :=
  let bar := bottomI d (d.withRole .shoulderHarnessBar)
  Tri.all (partsWith d .lowVoltageBattery) fun b => Interval.gtTri bar b.max.z

def T_9_2_1 : CheckEntry where
  id := "T.9.2.1"
  statement := "every part tagged lowVoltageBattery has its top strictly below the lowest point of the shoulder " ++
    "harness bar's surface (the Shoulder Belt Mount height); its mounting in the chassis structure is not checked"
  decide d :=
    if (d.withRole .shoulderHarnessBar).isEmpty || (partsWith d .lowVoltageBattery).isEmpty then .unknown
    else batteriesTri d
  explain d :=
    if (d.withRole .shoulderHarnessBar).isEmpty then
      [{ subject := "shoulder harness bar", verdict := .unknown, detail := "the design has no shoulder harness bar" }]
    else if (partsWith d .lowVoltageBattery).isEmpty then
      [{ subject := "battery", verdict := .unknown, detail := "no part is tagged lowVoltageBattery" }]
    else
      let bar := bottomI d (d.withRole .shoulderHarnessBar)
      (partsWith d .lowVoltageBattery).map fun b =>
        { subject := b.name, verdict := Interval.gtTri bar b.max.z,
          detail := s!"top {fmt3 b.max.z} mm, shoulder harness bar bottom {fmtI bar} mm",
          value := some (ratF (bar.mid - b.max.z)), bound := some (.above 0), unit := "mm" }

/-! ## T.1.5.1 seat no lower than the lowest structural tube under it -/

def structural (d : Design) : List Member := d.members.filter (·.isStructural)

def memberBottomI (d : Design) (m : Member) : Interval := bottomI d [m]

/-- Side-view overlap of a centreline's x range with the seat's. -/
def xOverlap (seat : Part) (a b : Vec3) : Bool :=
  decide (min a.x b.x ≤ seat.max.x ∧ seat.min.x ≤ max a.x b.x)

/-- Overlap with the tube's surface: the centreline's x range widened by the radius. -/
def xOverlapR (seat : Part) (a b : Vec3) (r : Rat) : Bool :=
  decide (min a.x b.x - r ≤ seat.max.x ∧ seat.min.x ≤ max a.x b.x + r)

/-- A bend's solid lies within its proved surface extremes in x: does that range meet the seat's? -/
def arcXMeets (d : Design) (seat : Part) (m : Member) (s : Segment) : Bool :=
  let ps := [(m.r, s)]
  decide (-(pairsSupI d .back ps).hi ≤ seat.max.x ∧ seat.min.x ≤ (pairsSupI d .fwd ps).hi)

def segUnder (d : Design) (seat : Part) (m : Member) : Segment → Bool
  | .line i j => xOverlapR seat (d.pos i) (d.pos j) m.r
  | s@(.arc ..) => arcXMeets d seat m s

/-- Structural tubes with a piece under the seat in side view (arcs count, conservatively). -/
def underSeat (d : Design) (seat : Part) : List Member :=
  (structural d).filter fun m => m.segments.any (segUnder d seat m)

/-! Each tube is measured only where it is under the seat: its solid points with
x in the seat's x range. -/

/-- Parameter range of the centreline `a + t (b − a)`, `t ∈ [0, 1]`, whose x lies in `[lo, hi]`
(`none`: empty). -/
def clipT (a b : Vec3) (lo hi : Rat) : Option (Rat × Rat) :=
  let dx := b.x - a.x
  if dx = 0 then (if lo ≤ a.x ∧ a.x ≤ hi then some (0, 1) else none)
  else
    let tA := (lo - a.x) / dx
    let tB := (hi - a.x) / dx
    let l := max 0 (min tA tB)
    let h := min 1 (max tA tB)
    if l ≤ h then some (l, h) else none

def zAt (a b : Vec3) (t : Rat) : Rat := a.z + t * (b.z - a.z)

/-- A lower bound on the height of every solid point of a straight tube that lies over the seat
(`none` if the piece cannot be bounded: a bend). A piece not under the seat gives no constraint. -/
def segUnderLo (d : Design) (seat : Part) (m : Member) : Segment → Option (Option Rat)
  | .line i j =>
    let a := d.pos i
    let b := d.pos j
    match clipT a b (seat.min.x - m.r) (seat.max.x + m.r) with
    | none => some none
    | some (l, h) => some (some (min (zAt a b l) (zAt a b h) - m.r))
  | s@(.arc ..) => if arcXMeets d seat m s then none else some none

/-- A height that some solid point of the tube over the seat reaches: a checked witness. -/
def segUnderHi (d : Design) (seat : Part) (m : Member) : Segment → Option Rat
  | .line i j =>
    let a := d.pos i
    let b := d.pos j
    match clipT a b seat.min.x seat.max.x with
    | none => none
    | some (l, h) =>
      let t := if zAt a b l ≤ zAt a b h then l else h
      let x := a.x + t * (b.x - a.x)
      if decide (0 ≤ t ∧ t ≤ 1 ∧ seat.min.x ≤ x ∧ x ≤ seat.max.x ∧ 0 ≤ m.r) then
        some (zAt a b t - (if a.z = b.z then m.r else 0))
      else none
  | .arc .. => none

def optMin : List Rat → Option Rat
  | [] => none
  | x :: xs => some (xs.foldl min x)

/-- Lower bound over all of `m` under the seat (`none`: some bend makes it unbounded here). -/
def underLo (d : Design) (seat : Part) (m : Member) : Option Rat :=
  if m.r < 0 then none else
  match m.segments.mapM (segUnderLo d seat m) with
  | none => none
  | some bs => optMin (bs.filterMap id)

def underHi (d : Design) (seat : Part) (m : Member) : Option Rat :=
  optMin (m.segments.filterMap (segUnderHi d seat m))

/-- No tube in `ms` is certainly lower than `m` under the seat. -/
def mayBeLowest (d : Design) (seat : Part) (ms : List Member) (m : Member) : Bool :=
  match underLo d seat m with
  | none => true
  | some lo => !ms.any fun m' => match underHi d seat m' with
    | some hi => decide (hi < lo)
    | none => false


/-- A straight tube's surface is nowhere higher than its higher end plus the
radius (a pass); a level tube's top is exactly `z + r` all along, so a level tube
under the seat and above its bottom is a fail. -/
def seatSegTri (d : Design) (seat : Part) (m : Member) : Segment → Tri
  | .line i j =>
    let a := d.pos i
    let b := d.pos j
    if !xOverlapR seat a b m.r || m.r < 0 then .yes
    else if max a.z b.z + m.r ≤ seat.min.z then .yes
    else if a.z = b.z && xOverlap seat a b then .no
    else .unknown
  | .arc .. => .unknown

/-- Only passes are claimed (a failure is reported undetermined, (b) not being formalised). -/
def seatMemberTri (d : Design) (seat : Part) (m : Member) : Tri :=
  if !mayBeLowest d seat (underSeat d seat) m then .yes else Tri.all m.segments (seatSegTri d seat m)

/-- `m` is shown lowest under the seat: a point of it there is at or below every point of every
tube in `ms` there. -/
def shownLowest (d : Design) (seat : Part) (ms : List Member) (m : Member) : Bool :=
  match underHi d seat m with
  | none => false
  | some h => ms.all fun m' => match underLo d seat m' with
    | some lo => decide (h ≤ lo)
    | none => false

/-- A tube shown lowest whose upper surface is nowhere above the seat bottom (when tubes tie for
the lowest point, e.g. a diagonal meeting the lowest rail at its node, one of them suffices). -/
def lowestPasses (d : Design) (seat : Part) (m : Member) : Bool :=
  shownLowest d seat (underSeat d seat) m && Tri.all m.segments (seatSegTri d seat m) == .yes

def seatTri (d : Design) (seat : Part) : Tri :=
  if (underSeat d seat).isEmpty then .unknown
  else if (underSeat d seat).any (lowestPasses d seat) then .yes
  else Tri.all (underSeat d seat) (seatMemberTri d seat)

/-- Reading a; reading b (a side impact size tube under the seat) is not formalised,
so a failure of a is undetermined. -/
def seatATri (d : Design) : Tri := Tri.all (partsWith d .seat) (seatTri d)

def T_1_5_1 : CheckEntry where
  id := "T.1.5.1"
  statement := "(a) in side view, the seat's lowest point is no lower than the upper surface of the lowest " ++
    "structural tube under the seat, wherever that tube lies under it (level straight tubes; others " ++
    "undetermined); when tubes tie for the lowest point, one of them suffices; (b), a side impact size tube under " ++
    "the seat, is not formalised, so a seat failing (a) is undetermined"
  decide d := if (partsWith d .seat).isEmpty then .unknown else (seatATri d).softenNo true
  explain d :=
    if (partsWith d .seat).isEmpty then [{ subject := "seat", verdict := .unknown, detail := "no part is tagged seat" }]
    else (partsWith d .seat).flatMap fun seat =>
      let ms := underSeat d seat
      if ms.isEmpty then
        [{ subject := seat.name, verdict := .unknown, detail := "no structural tube lies under the seat in side view" }]
      else
      let shown : List Member := match ms.find? (lowestPasses d seat) with
        | some m => [m]
        | none => ms.filter (mayBeLowest d seat ms)
      shown.map fun m =>
        let tops := m.segments.filterMap fun s => match s with
          | .line i j => if xOverlapR seat (d.pos i) (d.pos j) m.r
                         then some (max (d.pos i).z (d.pos j).z + m.r) else none
          | .arc .. => none
        let top := tops.foldl max (tops.headD 0)
        let v := seatMemberTri d seat m
        { subject := s!"{seat.name} over {m.id}", verdict := v.softenNo true,
          detail := s!"seat bottom z = {fmt3 seat.min.z}, upper surface of {m.id} (lowest tube under the seat) " ++
            s!"z = {fmt3 top}; the seat must be no lower" ++
            (if v == .no then "; (a) fails, and (b) is not formalised" else ""),
          value := some (ratF (seat.min.z - top)), bound := some (.atLeast 0), unit := "mm" }

/-! ## T.1.8 Firewall

For each hazardous part (engine, fuelSystem, coolant), there must exist a
firewall panel whose box in the yz plane covers the overlap of the driver
region's yz extent and the hazardous part's yz extent, and that sits between
them in x. This is conservative: it blocks every axis-aligned line of sight.
Only passes are claimed; a failure is undetermined because the box check is
conservative. -/

def hazardousRoles : List PartRole := [.engine, .fuelSystem, .coolant]

def yzOverlaps (a b : Part) : Bool :=
  decide (a.min.y < b.max.y ∧ b.min.y < a.max.y ∧ a.min.z < b.max.z ∧ b.min.z < a.max.z)

def yzCovers (wall hazOv : Part) : Bool :=
  decide (wall.min.y ≤ hazOv.min.y ∧ hazOv.max.y ≤ wall.max.y ∧
          wall.min.z ≤ hazOv.min.z ∧ hazOv.max.z ≤ wall.max.z)

/-- Every x-line from the driver's x range to the hazard's crosses the wall's x range: the
two are separated in x, and the wall's x range meets the gap between them. -/
def xBlocks (w driver haz : Part) : Bool :=
  decide (w.min.x ≤ w.max.x ∧
    ((driver.max.x ≤ haz.min.x ∧ w.min.x ≤ haz.min.x ∧ driver.max.x ≤ w.max.x) ∨
     (haz.max.x ≤ driver.min.x ∧ w.min.x ≤ driver.min.x ∧ haz.max.x ≤ w.max.x)))

def firewallBlocks (d : Design) (driver haz : Part) : Tri :=
  let olapMinY := max driver.min.y haz.min.y
  let olapMaxY := min driver.max.y haz.max.y
  let olapMinZ := max driver.min.z haz.min.z
  let olapMaxZ := min driver.max.z haz.max.z
  if !decide (olapMinY < olapMaxY ∧ olapMinZ < olapMaxZ) then Tri.yes
  else
    let olapMin : Vec3 := ⟨0, olapMinY, olapMinZ⟩
    let olapMax : Vec3 := ⟨0, olapMaxY, olapMaxZ⟩
    let overlap : Part := { name := "", role := .other, min := olapMin, max := olapMax }
    let walls := partsWith d .firewall
    if walls.any fun w => yzCovers w overlap && xBlocks w driver haz then .yes else .unknown

def driverRegion (d : Design) : Option Part := do
  let seats := partsWith d .seat
  let seat ← seats.head?
  let tmpl ← d.driverTemplate
  let helmetBottom := tmpl.head.z - 150 + 100
  some { name := "driver region", role := .other,
         min := seat.min, max := ⟨seat.max.x, seat.max.y, helmetBottom⟩ }

def firewallTri (d : Design) : Tri :=
  match driverRegion d with
  | none => .unknown
  | some dr =>
    let hazParts := d.parts.filter fun p => hazardousRoles.contains p.role
    if hazParts.isEmpty then .yes
    else Tri.all hazParts fun h => firewallBlocks d dr h

def T_1_8 : CheckEntry where
  id := "T.1.8"
  statement := "for each hazardous part (engine, fuel system, coolant), every fore-aft line of sight from " ++
    "the driver region (seat box up to 100 mm above the helmet bottom) to the part passes through a firewall " ++
    "panel's box (one panel covering their yz overlap; only passes are claimed)"
  decide d :=
    if (partsWith d .firewall).isEmpty then .unknown
    else (firewallTri d).onlyYes
  explain d :=
    if (partsWith d .firewall).isEmpty then
      [{ subject := "firewall", verdict := .unknown, detail := "no part is tagged firewall" }]
    else match driverRegion d with
    | none => [{ subject := "driver region", verdict := .unknown,
                 detail := "needs a seat and a driver template to define the driver region" }]
    | some dr =>
      let hazParts := d.parts.filter fun p => hazardousRoles.contains p.role
      if hazParts.isEmpty then
        [{ subject := "firewall", verdict := .yes, detail := "no hazardous parts in the layout" }]
      else hazParts.map fun h =>
        let v := firewallBlocks d dr h
        { subject := h.name, verdict := v.onlyYes,
          detail := if v == .yes then s!"a firewall panel blocks line-of-sight to {h.name}"
            else s!"no single firewall panel covers the full yz overlap between the driver and {h.name}; " ++
              "this may still pass with multiple panels or non-axis-aligned blocking" }

/-! ## T.2.8 Head Restraint -/

def headRestraintTri (d : Design) : Tri :=
  let hrs := partsWith d .headRestraint
  match d.driverTemplate with
  | none => .unknown
  | some tmpl =>
    if hrs.isEmpty then .unknown else
    let helmetBackX := tmpl.head.x - 150
    Tri.all hrs fun hr =>
      let thickness := hr.max.x - hr.min.x
      let width := hr.max.y - hr.min.y
      let height := hr.max.z - hr.min.z
      let gap := helmetBackX - hr.max.x
      let contactZ := tmpl.head.z
      let edgeYmin := min (-(hr.min.y)) (hr.max.y)
      let edgeZmin := min (contactZ - hr.min.z) (hr.max.z - contactZ)
      let tri26a : Tri := if decide (0 ≤ gap ∧ gap ≤ 25) then .yes
        else if decide (gap < 0 ∨ gap > 25) then .no else .unknown
      let tri26b : Tri := if decide (edgeYmin ≥ 50 ∧ edgeZmin ≥ 50) then .yes
        else if decide (edgeYmin < 50 ∨ edgeZmin < 50) then .no else .unknown
      let tri27b : Tri := if decide (thickness ≥ 38) then .yes
        else if decide (thickness < 38) then .no else .unknown
      let tri27c : Tri := if decide (width ≥ 150) then .yes
        else if decide (width < 150) then .no else .unknown
      let tri27d : Tri := if decide (height ≥ 280) then .yes
        else if decide (height < 280) then .no else .unknown
      tri26a.and (tri26b.and (tri27b.and (tri27c.and tri27d)))

def T_2_8 : CheckEntry where
  id := "T.2.8"
  statement := "head restraint: within 25 mm of the helmet back (T.2.8.6.a), contact point ≥ 50 mm from " ++
    "every edge (T.2.8.6.b), ≥ 38 mm thick (T.2.8.7.b), ≥ 150 mm wide (T.2.8.7.c), ≥ 280 mm tall (T.2.8.7.d)"
  decide d := headRestraintTri d
  explain d :=
    match d.driverTemplate with
    | none => [{ subject := "head restraint", verdict := .unknown, detail := "no driver template" }]
    | some tmpl =>
      let hrs := partsWith d .headRestraint
      if hrs.isEmpty then
        [{ subject := "head restraint", verdict := .unknown, detail := "no part is tagged headRestraint" }]
      else hrs.flatMap fun hr =>
        let helmetBackX := tmpl.head.x - 150
        let gap := helmetBackX - hr.max.x
        let thickness := hr.max.x - hr.min.x
        let width := hr.max.y - hr.min.y
        let height := hr.max.z - hr.min.z
        let contactZ := tmpl.head.z
        let edgeYmin := min (-(hr.min.y)) (hr.max.y)
        let edgeZmin := min (contactZ - hr.min.z) (hr.max.z - contactZ)
        [{ subject := s!"{hr.name} proximity", verdict := if decide (0 ≤ gap ∧ gap ≤ 25) then .yes
            else if decide (gap < 0 ∨ gap > 25) then .no else .unknown,
           detail := s!"{fmt3 gap} mm from helmet back (must be 0 to 25)",
           value := some (ratF gap), bound := some (.within 0 25), unit := "mm" },
         { subject := s!"{hr.name} edge distance", verdict := if decide (edgeYmin ≥ 50 ∧ edgeZmin ≥ 50) then .yes
            else if decide (edgeYmin < 50 ∨ edgeZmin < 50) then .no else .unknown,
           detail := s!"y edge {fmt3 edgeYmin} mm, z edge {fmt3 edgeZmin} mm (min 50)",
           value := some (ratF (min edgeYmin edgeZmin)), bound := some (.atLeast 50), unit := "mm" },
         { subject := s!"{hr.name} thickness", verdict := if decide (thickness ≥ 38) then .yes
            else if decide (thickness < 38) then .no else .unknown,
           detail := s!"{fmt3 thickness} mm (min 38)",
           value := some (ratF thickness), bound := some (.atLeast 38), unit := "mm" },
         { subject := s!"{hr.name} width", verdict := if decide (width ≥ 150) then .yes
            else if decide (width < 150) then .no else .unknown,
           detail := s!"{fmt3 width} mm (min 150)",
           value := some (ratF width), bound := some (.atLeast 150), unit := "mm" },
         { subject := s!"{hr.name} height", verdict := if decide (height ≥ 280) then .yes
            else if decide (height < 280) then .no else .unknown,
           detail := s!"{fmt3 height} mm (min 280)",
           value := some (ratF height), bound := some (.atLeast 280), unit := "mm" }]

/-! ## T.5.2 Chain Guard

Checks T.5.2.2.b (x coverage), T.5.2.2.c (ends no higher than sprocket bottoms),
T.5.2.7.b (width ≥ 3× chain width), T.5.2.7.c (centred on chain plane).
Material is reported but thickness is left as needs-evidence. -/

def chainGuardTri (d : Design) : Tri :=
  match d.chain with
  | none => .unknown
  | some ch =>
    let guards := partsWith d .chainGuard
    if guards.isEmpty then .unknown else
    Tri.all guards fun g =>
      let driveMinX := ch.drive.center.x - ch.drive.radius
      let drivenMinX := ch.driven.center.x - ch.driven.radius
      let xLo := min driveMinX drivenMinX
      let xHi := max (ch.drive.center.x + ch.drive.radius) (ch.driven.center.x + ch.driven.radius)
      let coverX : Tri := if decide (g.min.x ≤ xLo ∧ xHi ≤ g.max.x) then .yes
        else if decide (xLo ≤ xHi ∧ (g.max.x < xLo ∨ g.min.x > xHi)) then .no else .unknown
      let driveBotZ := ch.drive.center.z - ch.drive.radius
      let drivenBotZ := ch.driven.center.z - ch.driven.radius
      let guardBotZ := g.min.z
      let endsLow : Tri := if decide (guardBotZ ≤ min driveBotZ drivenBotZ) then .yes
        else if decide (guardBotZ > min driveBotZ drivenBotZ) then .no else .unknown
      let guardWidth := g.max.y - g.min.y
      let minWidth := 3 * ch.widthMm
      let widthOk : Tri := if decide (guardWidth ≥ minWidth) then .yes
        else if decide (guardWidth < minWidth) then .no else .unknown
      let guardCentreY := (g.min.y + g.max.y) / 2
      let centred : Tri := if decide (guardCentreY == ch.planeY) then .yes
        else Tri.unknown
      coverX.and (endsLow.and (widthOk.and centred))

def T_5_2 : CheckEntry where
  id := "T.5.2"
  statement := "chain guard covers drive-to-driven sprocket (T.5.2.2.b), starts/ends no higher than " ++
    "the lowest sprocket point (T.5.2.2.c), width ≥ 3× chain width (T.5.2.7.b), " ++
    "centred on the chain centreline (T.5.2.7.c)"
  decide d := chainGuardTri d
  explain d :=
    match d.chain with
    | none => [{ subject := "chain guard", verdict := .unknown, detail := "no chain data (use --suspension)" }]
    | some ch =>
      let guards := partsWith d .chainGuard
      if guards.isEmpty then
        [{ subject := "chain guard", verdict := .unknown, detail := "no part is tagged chainGuard" }]
      else guards.flatMap fun g =>
        let driveMinX := ch.drive.center.x - ch.drive.radius
        let drivenMinX := ch.driven.center.x - ch.driven.radius
        let xLo := min driveMinX drivenMinX
        let xHi := max (ch.drive.center.x + ch.drive.radius) (ch.driven.center.x + ch.driven.radius)
        let guardWidth := g.max.y - g.min.y
        let minWidth := 3 * ch.widthMm
        let guardCentreY := (g.min.y + g.max.y) / 2
        let driveBotZ := ch.drive.center.z - ch.drive.radius
        let drivenBotZ := ch.driven.center.z - ch.driven.radius
        [{ subject := s!"{g.name} x coverage",
           verdict := if decide (g.min.x ≤ xLo ∧ xHi ≤ g.max.x) then .yes
             else if decide (g.max.x < xLo ∨ g.min.x > xHi) then .no else .unknown,
           detail := s!"guard x [{fmt3 g.min.x}, {fmt3 g.max.x}], chain x [{fmt3 xLo}, {fmt3 xHi}]" },
         { subject := s!"{g.name} bottom height",
           verdict := if decide (g.min.z ≤ min driveBotZ drivenBotZ) then .yes
             else if decide (g.min.z > min driveBotZ drivenBotZ) then .no else .unknown,
           detail := s!"guard bottom z = {fmt3 g.min.z}, lowest sprocket point z = {fmt3 (min driveBotZ drivenBotZ)}",
           value := some (ratF (min driveBotZ drivenBotZ - g.min.z)), bound := some (.atLeast 0), unit := "mm" },
         { subject := s!"{g.name} width",
           verdict := if decide (guardWidth ≥ minWidth) then .yes
             else if decide (guardWidth < minWidth) then .no else .unknown,
           detail := s!"{fmt3 guardWidth} mm (min {fmt3 minWidth} = 3 × {fmt3 ch.widthMm})",
           value := some (ratF guardWidth), bound := some (.atLeast (ratF minWidth)), unit := "mm" },
         { subject := s!"{g.name} centring",
           verdict := if decide (guardCentreY == ch.planeY) then .yes else .unknown,
           detail := s!"guard centre y = {fmt3 guardCentreY}, chain plane y = {fmt3 ch.planeY}" },
         { subject := s!"{g.name} material",
           verdict := if g.material == some .steel then .yes else .unknown,
           detail := match g.material with
             | some .steel => "steel (T.5.2.7.a)"
             | some m => s!"{repr m}: must be steel (T.5.2.7.a)"
             | none => "no material specified" }]

/-! ## IC.2.2.2 Intake system below 350 mm

If any airIntake part has min.z < 350, it needs side impact shielding. We
check the simpler case: all airIntake parts have min.z ≥ 350. -/

def IC_2_2_2 : CheckEntry where
  id := "IC.2.2"
  statement := "every part tagged airIntake is entirely above 350 mm (if not, it needs side impact shielding " ++
    "per F.6.4, which is not checked here)"
  decide d :=
    let intakes := partsWith d .airIntake
    if intakes.isEmpty then .unknown
    else (Tri.all intakes fun p => if decide (p.min.z ≥ (350 : Rat)) then .yes else .unknown).onlyYes
  explain d :=
    let intakes := partsWith d .airIntake
    if intakes.isEmpty then
      [{ subject := "intake", verdict := .unknown, detail := "no part is tagged airIntake" }]
    else intakes.map fun p =>
      { subject := p.name,
        verdict := if decide (p.min.z ≥ (350 : Rat)) then .yes else .unknown,
        detail := s!"lowest point z = {fmt3 p.min.z}" ++ (if decide (p.min.z ≥ (350 : Rat)) then " (above 350)"
          else "; below 350 mm, needs shielding per F.6.4 (not checked here)"),
        value := some (ratF p.min.z), bound := some (.atLeast 350.0), unit := "mm" }

/-! ## IC.9.4.2 Cockpit Main Switch

Report the distance from the cockpit main switch to the steering wheel centre.
No formal limit; needs evidence. -/

def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

def cockpitSwitchDist (d : Design) : Option Rat := do
  let sw ← (d.points.find? (fun p => hasSub p.name "cockpit" && p.role == .control)).orElse
    fun _ => d.points.find? (fun p => p.role == .control)
  let wc ← match d.steeringWheel with
    | some w => some w.center
    | none => none
  let dx := sw.at_.x - wc.x
  let dy := sw.at_.y - wc.y
  let dz := sw.at_.z - wc.z
  some (dx * dx + dy * dy + dz * dz)

def IC_9_4_2 : CheckEntry where
  id := "IC.9.4.2"
  statement := "the Cockpit Main Switch is adjacent to the steering wheel (distance reported; " ++
    "\"adjacent\" has no number in the rule)"
  decide _ := .unknown
  explain d :=
    let sw := (d.points.find? (fun p => (p.name.splitOn "cockpit").length > 1 && p.role == .control)).orElse
      fun _ => d.points.find? (fun p => p.role == .control)
    match sw, d.steeringWheel with
    | some s, some w =>
      let dx := s.at_.x - w.center.x
      let dy := s.at_.y - w.center.y
      let dz := s.at_.z - w.center.z
      let distSq := dx * dx + dy * dy + dz * dz
      let dist := Float.sqrt (ratF distSq)
      [{ subject := s.name, verdict := .unknown,
         detail := s!"distance to steering wheel centre ≈ {dist.toString} mm; " ++
           "\"adjacent\" has no formal limit" }]
    | none, _ => [{ subject := "cockpit switch", verdict := .unknown,
                    detail := "no control point found" }]
    | _, none => [{ subject := "cockpit switch", verdict := .unknown,
                    detail := "no steering wheel in the design" }]

/-! ## V.3.1.1 Wheel travel ≥ 50 mm -/

def wheelTravelTri (d : Design) : Tri :=
  if d.wheelTravel.isEmpty then .unknown
  else Tri.all d.wheelTravel fun wt =>
    let travel := wt.bump - wt.droop
    if decide (travel ≥ 50) then .yes
    else if decide (travel < 50) then .no
    else .unknown

def V_3_1_1 : CheckEntry where
  id := "V.3.1.1"
  statement := "every corner has at least 50 mm of usable wheel travel (bump − droop)"
  decide d := wheelTravelTri d
  explain d :=
    if d.wheelTravel.isEmpty then
      [{ subject := "wheel travel", verdict := .unknown, detail := "no wheel travel data (use --suspension)" }]
    else d.wheelTravel.map fun wt =>
      let travel := wt.bump - wt.droop
      { subject := wt.id, verdict := if decide (travel ≥ 50) then .yes
          else if decide (travel < 50) then .no else .unknown,
        detail := s!"travel {fmt3 travel} mm (bump {fmt3 wt.bump} − droop {fmt3 wt.droop})",
        value := some (ratF travel), bound := some (.atLeast 50), unit := "mm" }


end Chassis
