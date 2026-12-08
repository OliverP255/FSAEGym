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

end Chassis
