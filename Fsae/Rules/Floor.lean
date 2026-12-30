import Fsae.Rules.Drivetrain

/-!
# Floor Closeout (T.1.7) and firewall sealing (T.1.8.3 to T.1.8.6)

Floor panels are boxes of role `floorCloseout`. The floor must run, in plan, from the foot area to a
firewall behind the seat that comes down to it, across the chassis's width. The foot area is read as
the whole footwell, up to the Anti Intrusion Plate's rear face, for a pass; a fail needs a hole under
the pedals or between them and the firewall. Coverage is by the union of the boxes, exactly.

A box is an envelope: a sloped or shaped panel's own edges, and every seal, need evidence.
-/

namespace Fsae

def floors (d : Design) : List Part := partsWith d .floorCloseout

/-! ## Plan rectangles and their cover -/

/-- A closed rectangle in plan (empty when a low side exceeds its high side). -/
structure PlanRect where
  xlo : Rat
  xhi : Rat
  ylo : Rat
  yhi : Rat

/-- The boxes' union covers the rectangle: cut the first box out of it and cover what is left (behind,
ahead, right and left of the box) with the others. -/
def planCover : List Part → PlanRect → Bool
  | [], r => decide (r.xhi < r.xlo) || decide (r.yhi < r.ylo)
  | f :: fs, r =>
    (decide (r.xhi < r.xlo) || decide (r.yhi < r.ylo)) ||
    ((decide (f.min.x ≤ r.xlo) || planCover fs { r with xhi := min r.xhi f.min.x }) &&
     (decide (r.xhi ≤ f.max.x) || planCover fs { r with xlo := max r.xlo f.max.x }) &&
     (decide (f.min.y ≤ r.ylo) ||
       planCover fs ⟨max r.xlo f.min.x, min r.xhi f.max.x, r.ylo, min r.yhi f.min.y⟩) &&
     (decide (r.yhi ≤ f.max.y) ||
       planCover fs ⟨max r.xlo f.min.x, min r.xhi f.max.x, max r.ylo f.max.y, r.yhi⟩))

def inPlanRect (r : PlanRect) (x y : Rat) : Bool :=
  decide (r.xlo ≤ x) && decide (x ≤ r.xhi) && decide (r.ylo ≤ y) && decide (y ≤ r.yhi)

/-- `(x, y)` is under the box widened by `g` on every side. -/
def underGrown (g : Rat) (f : Part) (x y : Rat) : Bool :=
  decide (f.min.x - g ≤ x) && decide (x ≤ f.max.x + g) && decide (f.min.y - g ≤ y) && decide (y ≤ f.max.y + g)

/-- Midpoints of neighbouring values: one point inside every cell the values cut a line into. -/
def cellMids (vs : List Rat) : List Rat :=
  let s := vs.mergeSort (fun a b => decide (a ≤ b))
  (s.zip s.tail).map fun p => (p.1 + p.2) / 2

/-- A point of `core` where `ok` holds, more than 1.5 mm, along x or y, from every box: a hole, not a gap of
at most 3 mm between panels (T.1.7.4). -/
def holeIn (fs : List Part) (ok : Rat → Rat → Bool) (core : PlanRect) : Option (Rat × Rat) :=
  let g : Rat := 3 / 2
  let xs := cellMids ([core.xlo, core.xhi] ++ fs.flatMap fun f => [f.min.x - g, f.max.x + g])
  let ys := cellMids ([core.ylo, core.yhi] ++ fs.flatMap fun f => [f.min.y - g, f.max.y + g])
  let xs := (xs.filter fun x => decide (core.xlo ≤ x ∧ x ≤ core.xhi)).eraseDups
  let ys := (ys.filter fun y => decide (core.ylo ≤ y ∧ y ≤ core.yhi)).eraseDups
  (xs.flatMap fun x => ys.map (x, ·)).find? fun p =>
    inPlanRect core p.1 p.2 && (fs.all fun f => !underGrown g f p.1 p.2) && ok p.1 p.2

/-! ## T.1.7.2 extent -/

/-- The chassis's side edges over `[lo, hi]`: both ends of every member segment that enters that x range,
each half a tube diameter to either side. -/
def sideEdges (d : Design) (lo hi : Rat) : List Rat :=
  d.members.flatMap fun m => m.segments.flatMap fun s =>
    let a := d.pos s.start
    let b := d.pos s.stop
    if decide (min a.x b.x ≤ hi) && decide (lo ≤ max a.x b.x) then
      [a.y - m.profile.od / 2, a.y + m.profile.od / 2, b.y - m.profile.od / 2, b.y + m.profile.od / 2]
    else []

def leastOf (l : List Rat) : Rat := l.foldl min (l.headD 0)
def greatestOf (l : List Rat) : Rat := l.foldl max (l.headD 0)

/-- Two boxes' plan rectangles meet (touching counts). -/
def planMeet (a b : Part) : Bool :=
  decide (a.min.x ≤ b.max.x) && decide (b.min.x ≤ a.max.x) && decide (a.min.y ≤ b.max.y) && decide (b.min.y ≤ a.max.y)

/-- The bottom edge of `w` is at a height `q` occupies, where they meet in plan. -/
def bottomMeets (w q : Part) : Bool := planMeet w q && decide (q.min.z ≤ w.min.z) && decide (w.min.z ≤ q.max.z)

/-- A firewall that closes the compartment at the floor: behind the seat, at least as wide as it, its
bottom edge on a floor panel. -/
def closesAtFloor (d : Design) (seat w : Part) : Bool :=
  decide (w.max.x ≤ seat.min.x) && decide (w.min.y ≤ seat.min.y) && decide (seat.max.y ≤ w.max.y) &&
    (floors d).any (bottomMeets w)

def closers (d : Design) (seat : Part) : List Part := (partsWith d .firewall).filter (closesAtFloor d seat)

/-- Floor panels wholly below the seat and the pedals. -/
def lowFloors (d : Design) (seat pedals : Part) : List Part :=
  (floors d).filter fun f => decide (f.max.z ≤ seat.min.z) && decide (f.max.z ≤ pedals.min.z)

/-- The y of the segment from `a` to `b` where it is at `x`. -/
def segY (a b : Vec3) (x : Rat) : Rat := a.y + (b.y - a.y) * ((x - a.x) / (b.x - a.x))

/-- The x of the segment's centreline nearest to `x`. -/
def nearX (a b : Vec3) (x : Rat) : Rat := max (min a.x b.x) (min (max a.x b.x) x)

/-- The tubes' side edges over `[lo, hi]`: of each segment only the stretch in that range, half a tube diameter to either side, and as far
past its ends along the car. -/
def edgesOver (d : Design) (lo hi : Rat) : List Rat :=
  d.members.flatMap fun m => m.segments.flatMap fun s =>
    let a := d.pos s.start
    let b := d.pos s.stop
    if decide (0 ≤ m.profile.od) && decide (min a.x b.x - m.profile.od / 2 ≤ hi) && decide (lo ≤ max a.x b.x + m.profile.od / 2) then
      (if a.x = b.x then [a.y, b.y] else [segY a b (nearX a b lo), segY a b (nearX a b hi)]).flatMap fun y =>
        [y - m.profile.od / 2, y + m.profile.od / 2]
    else []

/-- The gap allowed at the frame's side edge (mm): that of T.1.7.4 between panels. -/
def edgeGap : Rat := 3

/-- The holes T.5.5.4 asks for: at most four (two sets) `drainHole` points of at most 50 mm, level with a floor panel. Each is a square
round the hole. -/
def drainBoxes (d : Design) : List Part :=
  (((d.points.filter fun p => p.role == .drainHole).filterMap fun p => p.diameterMm.bind fun D =>
    if 0 < D ∧ D ≤ 50 then
      some ({ name := p.name, role := .floorCloseout, min := ⟨p.at_.x - D / 2, p.at_.y - D / 2, p.at_.z⟩,
              max := ⟨p.at_.x + D / 2, p.at_.y + D / 2, p.at_.z⟩ } : Part)
    else none).take 4).filter fun h => (floors d).any fun f => decide (f.min.z - 1 ≤ h.min.z ∧ h.min.z ≤ f.max.z + 1)

def stripOk (d : Design) (fs : List Part) (lo hi : Rat) : Bool :=
  let e := edgesOver d lo hi
  planCover (fs.filter fun f => decide (f.min.x ≤ hi ∧ lo ≤ f.max.x)) ⟨lo, hi, leastOf e + edgeGap, greatestOf e - edgeGap⟩

/-- Covered from `lo` to `hi`, in strips of 5 mm, each over the greatest width of the frame in it. -/
def stripsOk (d : Design) (fs : List Part) (hi : Rat) : Nat → Rat → Bool
  | 0, lo => decide (hi < lo)
  | n + 1, lo => decide (hi < lo) || (stripOk d fs lo (min hi (lo + 5)) && stripsOk d fs hi n (lo + 5))

def floorCovers (d : Design) (fs : List Part) (lo hi : Rat) : Bool := stripsOk d fs hi (((hi - lo) / 5).ceil.toNat + 1) lo

/-- `(x, y)` is where the floor must be: `x` from `lo` to `hi`, `y` between the frame's side edges there. -/
def inFloor (d : Design) (lo hi x y : Rat) : Bool :=
  let e := edgesOver d x x
  !e.isEmpty && decide (lo ≤ x ∧ x ≤ hi ∧ leastOf e + edgeGap ≤ y ∧ y ≤ greatestOf e - edgeGap)

/-- Where a hole is a fail: the firewall's front face to the front of the pedals, over the pedals' width. -/
def floorCore (pedals w : Part) : PlanRect := ⟨w.max.x, pedals.max.x, pedals.min.y, pedals.max.y⟩

def extentTri (d : Design) (seat pedals plate w : Part) : Tri :=
  if (sideEdges d w.min.x plate.min.x).isEmpty then .unknown
  else if floorCovers d (lowFloors d seat pedals ++ drainBoxes d) w.min.x plate.min.x then .yes
  else if (holeIn (floors d ++ drainBoxes d) (inFloor d w.min.x plate.min.x) (floorCore pedals w)).isSome then .no
  else .unknown

def floorExtentTri (d : Design) : Tri :=
  match d.part? .seat, d.part? .pedalBox, d.part? .antiIntrusionPlate with
  | some seat, some pedals, some plate =>
    if (floors d).isEmpty || (closers d seat).isEmpty then .unknown
    else Tri.any (closers d seat) (extentTri d seat pedals plate)
  | _, _, _ => .unknown

def T_1_7_2 : CheckEntry where
  id := "T.1.7.2"
  statement := "in plan, the union of the floorCloseout boxes that lie below the seat and the pedal box covers the " ++
    "area from the rear face of a firewall to the rear face of the Anti Intrusion Plate (the whole footwell is " ++
    "the foot area), at each x between the outermost sides of the chassis tubes there less 3 mm (T.1.7.4), except up to " ++
    "four declared drain holes of at most 50 mm (T.5.5.4); the firewall is behind the seat, at least as wide " ++
    "as it, and its bottom edge is on a floor box. A hole between that firewall and the front of the pedal box, " ++
    "within the pedal box's width, fails; anything between the two readings, or no such firewall, is undetermined"
  decide := floorExtentTri
  explain d :=
    if (floors d).isEmpty then [({ subject := "floor", verdict := .unknown, detail := "no part is tagged floorCloseout" } : Finding)]
    else match d.part? .seat, d.part? .pedalBox, d.part? .antiIntrusionPlate with
    | some seat, some pedals, some plate =>
      if (closers d seat).isEmpty then
        [{ subject := "firewall", verdict := .unknown,
           detail := "no firewall behind the seat, as wide as the seat, has its bottom edge on a floor box" }]
      else (closers d seat).map fun w =>
        let area := s!"x [{fmt3 w.min.x}, {fmt3 plate.min.x}], between the frame's sides at each x"
        { subject := s!"floor to {w.name}", verdict := extentTri d seat pedals plate w,
          detail := match extentTri d seat pedals plate w, holeIn (floors d ++ drainBoxes d) (inFloor d w.min.x plate.min.x) (floorCore pedals w) with
            | .yes, _ => s!"covers {area}"
            | .no, some p => s!"hole at x {fmt3 p.1}, y {fmt3 p.2} (to cover: {area})"
            | _, _ => s!"not shown to cover {area}" }
    | _, _, _ => [{ subject := "floor", verdict := .unknown, detail := "needs a seat, a pedalBox and an antiIntrusionPlate" }]

/-! ## T.1.7.3 material -/

/-- Steel and aluminium are not brittle; a composite or other material is not shown either way. -/
def ductileTri (p : Part) : Tri :=
  match p.material with
  | some .steel => .yes
  | some .aluminum => .yes
  | _ => .unknown

def onFloor (d : Design) (f : List Part → Tri) : Tri := if (floors d).isEmpty then .unknown else f (floors d)

def T_1_7_3 : CheckEntry where
  id := "T.1.7.3"
  statement := "every floorCloseout box declares construction solid (declared not solid fails) and material steel or " ++
    "aluminum; an undeclared, composite or other material is undetermined"
  decide d := onFloor d fun fs => Tri.all fs fun f => (solidTri f).and (ductileTri f)
  explain d :=
    if (floors d).isEmpty then [({ subject := "floor", verdict := .unknown, detail := "no part is tagged floorCloseout" } : Finding)]
    else (floors d).map fun f =>
      { subject := f.name, verdict := (solidTri f).and (ductileTri f),
        detail := s!"material {matStr f.material}, construction " ++ (match f.construction with
          | some .solid => "solid"
          | some .other => "not solid"
          | none => "not given") }

/-! ## T.1.7.4 gaps -/

/-- Some other panel is within 3 mm (closest points of the boxes). -/
def hasNeighbour (fs : List Part) (f : Part) : Bool := fs.any fun q => decide (q ≠ f) && decide (boxGap2 f q ≤ 9)

def floorGapsTri (fs : List Part) : Tri :=
  if fs.length ≤ 1 then .yes else Tri.ofBool (fs.all (hasNeighbour fs))

def T_1_7_4 : CheckEntry where
  id := "T.1.7.4"
  statement := "with several floorCloseout boxes, each is within 3 mm of another (closest points, in x, y and z); " ++
    "holes between them in plan are T.1.7.2's. A box is an envelope, so the gap along the panels' own edges needs evidence"
  decide d := onFloor d floorGapsTri
  explain d :=
    if (floors d).isEmpty then [({ subject := "floor", verdict := .unknown, detail := "no part is tagged floorCloseout" } : Finding)]
    else if (floors d).length ≤ 1 then [{ subject := "floor", verdict := .yes, detail := "one panel" }]
    else (floors d).map fun f =>
      { subject := f.name, verdict := Tri.ofBool (hasNeighbour (floors d) f),
        detail := "gaps to the other panels: " ++
          ", ".intercalate (((floors d).filter (· ≠ f)).map fun q => s!"{gapStr f q} mm to {q.name}") }

/-! ## T.1.8.6.a the firewall's bottom edge -/

/-- What a firewall's bottom edge can seal against: a floor panel or another firewall. -/
def sealsBelow (d : Design) (w : Part) : Bool :=
  ((floors d) ++ (partsWith d .firewall)).any fun q => decide (q ≠ w) && bottomMeets w q

def T_1_8_6_a : CheckEntry where
  id := "T.1.8.6.a"
  statement := "the bottom edge of every firewall box is on a floorCloseout box or another firewall box (they meet in " ++
    "plan, at that height); one that stops above what is below it is listed. The other edges, the joints, the pass " ++
    "throughs and the seals themselves need evidence"
  decide d :=
    if (partsWith d .firewall).isEmpty then .unknown
    else if (partsWith d .firewall).all (sealsBelow d) then .yes else .unknown
  explain d :=
    if (partsWith d .firewall).isEmpty then [({ subject := "firewall", verdict := .unknown, detail := "no part is tagged firewall" } : Finding)]
    else (partsWith d .firewall).map fun w =>
      let below := (((floors d) ++ (partsWith d .firewall)).filter fun q => planMeet w q && decide (q.max.z < w.min.z)).map (·.max.z)
      { subject := w.name, verdict := if sealsBelow d w then .yes else .unknown,
        detail := if sealsBelow d w then "its bottom edge is on a floor panel or firewall"
          else if below.isEmpty then s!"bottom edge at z {fmt3 w.min.z}; no floor panel or firewall is drawn below it"
          else s!"open slot of {fmt3 (w.min.z - greatestOf below)} mm below its bottom edge (z {fmt3 w.min.z})" }

/-! ## Evidence -/

def T_1_7_1 : CheckEntry := evidenceEntry "T.1.7.1" "the Floor Closeout keeps track debris out of the driver compartment: evidence"
def T_1_8_1 : CheckEntry := evidenceEntry "T.1.8.1"
  "firewalls separate every portion of the Driver Harness, as well as the driver, from the listed systems: evidence"
def T_1_8_3_a : CheckEntry := evidenceEntry "T.1.8.3.a" "firewalls are non permeable, rigid and Nonflammable: evidence"
def T_1_8_3_b : CheckEntry := evidenceEntry "T.1.8.3.b" "firewalls are mounted tightly: evidence"
def T_1_8_4_a : CheckEntry := evidenceEntry "T.1.8.4.a"
  "with lithium batteries, the firewall layer towards the battery is aluminum, not aluminum tape: evidence"
def T_1_8_4_b : CheckEntry := evidenceEntry "T.1.8.4.b" "with lithium batteries, that layer is grounded: evidence"
def T_1_8_6_b : CheckEntry := evidenceEntry "T.1.8.6.b" "firewall panels overlap and are sealed at the joints: evidence"
def T_1_8_6_c : CheckEntry := evidenceEntry "T.1.8.6.c" "seals between firewalls are not stressed: evidence"
def T_1_8_6_d : CheckEntry := evidenceEntry "T.1.8.6.d" "grommets seal every pass through: evidence"
def T_1_8_6_e : CheckEntry := evidenceEntry "T.1.8.6.e" "firewall seals and adhesives are rated for their environment: evidence"

end Fsae
