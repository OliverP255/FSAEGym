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

def nonCrushables (d : Design) : List Part := d.parts.filter (·.role == .nonCrushable)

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

def segUnder (d : Design) (seat : Part) (m : Member) : Segment → Bool
  | .line i j => xOverlapR seat (d.pos i) (d.pos j) m.r
  | .arc .. => true

/-- Structural tubes with a piece under the seat in side view (arcs count, conservatively). -/
def underSeat (d : Design) (seat : Part) : List Member :=
  (structural d).filter fun m => m.segments.any (segUnder d seat m)

/-- No tube in `ms` is certainly lower than `m`. -/
def mayBeLowest (d : Design) (ms : List Member) (m : Member) : Bool :=
  !ms.any fun m' => decide ((memberBottomI d m').hi < (memberBottomI d m).lo)

/-- `m` is certainly (one of) the lowest in `ms`. -/
def isLowest (d : Design) (ms : List Member) (m : Member) : Bool :=
  ms.all fun m' => decide ((memberBottomI d m).hi ≤ (memberBottomI d m').lo)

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

def seatMemberTri (d : Design) (seat : Part) (m : Member) : Tri :=
  let ms := underSeat d seat
  if !mayBeLowest d ms m then .yes
  else
    let t := Tri.all m.segments (seatSegTri d seat m)
    if isLowest d ms m then t else t.onlyYes

def seatTri (d : Design) (seat : Part) : Tri :=
  if (underSeat d seat).isEmpty then .unknown else Tri.all (underSeat d seat) (seatMemberTri d seat)

/-- Reading a; reading b (a side impact size tube under the seat) is not formalised,
so a failure of a is undetermined. -/
def seatATri (d : Design) : Tri := Tri.all (partsWith d .seat) (seatTri d)

def T_1_5_1 : CheckEntry where
  id := "T.1.5.1"
  statement := "(a) in side view, the seat's lowest point is no lower than the upper surface of the lowest " ++
    "structural tube under the seat, wherever that tube lies under it (level straight tubes; others " ++
    "undetermined); (b), a side impact size tube under the seat, is not formalised, so a seat failing (a) is " ++
    "undetermined"
  decide d := if (partsWith d .seat).isEmpty then .unknown else (seatATri d).softenNo true
  explain d :=
    if (partsWith d .seat).isEmpty then [{ subject := "seat", verdict := .unknown, detail := "no part is tagged seat" }]
    else (partsWith d .seat).flatMap fun seat =>
      let ms := underSeat d seat
      if ms.isEmpty then
        [{ subject := seat.name, verdict := .unknown, detail := "no structural tube lies under the seat in side view" }]
      else (ms.filter (mayBeLowest d ms)).map fun m =>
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

end Chassis
