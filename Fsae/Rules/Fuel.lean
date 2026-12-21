import Chassis.Rules.Brakes

/-!
# F.9 fuel system location, IC.5.4 filler neck and sight tube

Readings (recommended, stated in the report):

* F.9.1.2: every fuelSystem part is no lower than the lowest point of the
  structural tubes' surface (as T.3.1.9).
* F.9.1.1.a: the portion of every fuelSystem part below the highest point of the
  upper side impact tubes lies inside the side impact bay: at every x of the
  part, between the left and right side impact centrelines in y, from the lower
  tubes' bottom to the upper tubes' top in z (interpolated along each straight
  tube), within the x range that all four tubes cover. Only passes are claimed.
* F.9.1.1.b: vacuous when no tank part reaches above the lowest point of the
  upper side impact tubes' top; otherwise undetermined.
* IC.5.4.1: every fillerNeck box has inner diameter ≥ 35.
* IC.5.4.2.a/b: the fillerNeck box with the highest top (nearest the cap)
  reaches ≥ 125 above the tank top, and is ≤ 30° from vertical (absent: vertical).
* IC.5.4.3.a/c: the sight tube (a sightTube box, or a fillerNeck marked clear)
  is ≥ 125 tall and entirely above the tank top.
-/

namespace Chassis

def fuelParts (d : Design) : List Part := partsWith d .fuelSystem
def fuelOf (d : Design) (c : FuelComponent) : List Part := (fuelParts d).filter (·.fuelComponent == some c)

/-! ## F.9.1.2 -/

def F_9_1_2 : CheckEntry where
  id := "F.9.1.2"
  statement := "every fuel system part is no lower than the lowest point of the structural tubes' surface " ++
    "(the chassis's lower surface)"
  decide d := if (structural d).isEmpty || (fuelParts d).isEmpty then .unknown
    else Tri.all (fuelParts d) fun p => Interval.leTri (bottomI d (structural d)) p.min.z
  explain d :=
    if (structural d).isEmpty || (fuelParts d).isEmpty then
      [{ subject := "fuel system", verdict := .unknown, detail := "needs structural tubes and fuelSystem parts" }]
    else
      let L := bottomI d (structural d)
      (fuelParts d).map fun p =>
        { subject := p.name, verdict := Interval.leTri L p.min.z,
          detail := s!"lowest point z = {fmt3 p.min.z}, chassis lower surface z = {fmtI L}",
          value := some (ratF (p.min.z - L.mid)), bound := some (.atLeast 0), unit := "mm" }

/-! ## F.9.1.1 side impact bay -/

/-- A straight side impact tube, not perpendicular to x: endpoints and radius. -/
structure SideTube where
  a : Vec3
  b : Vec3
  r : Rat

def SideTube.xlo (t : SideTube) : Rat := min t.a.x t.b.x
def SideTube.xhi (t : SideTube) : Rat := max t.a.x t.b.x
/-- Centreline y and z at `x` (linear interpolation along the tube). -/
def SideTube.yAt (t : SideTube) (x : Rat) : Rat := t.a.y + (t.b.y - t.a.y) / (t.b.x - t.a.x) * (x - t.a.x)
def SideTube.zAt (t : SideTube) (x : Rat) : Rat := t.a.z + (t.b.z - t.a.z) / (t.b.x - t.a.x) * (x - t.a.x)

def sideTube? (d : Design) (m : Member) : Option SideTube :=
  match m.segments with
  | [.line i j] =>
    let a := d.pos i
    let b := d.pos j
    if a.x ≠ b.x ∧ 0 ≤ m.r then some ⟨a, b, m.r⟩ else none
  | _ => none

/-- Left (both ends y > 0) and right (both ends y < 0) tube of a role. -/
def sideTubes (d : Design) (r : Role) : Option (SideTube × SideTube) :=
  let isL (t : SideTube) := decide (0 < t.a.y ∧ 0 < t.b.y)
  let isR (t : SideTube) := decide (t.a.y < 0 ∧ t.b.y < 0)
  match (d.withRole r).filterMap (sideTube? d) with
  | [p, q] => if isL p && isR q then some (p, q) else if isL q && isR p then some (q, p) else none
  | _ => none

/-- The four side impact tubes: left lower, right lower, left upper, right upper. -/
structure SIS where
  ll : SideTube
  lr : SideTube
  ul : SideTube
  ur : SideTube

def sis? (d : Design) : Option SIS := do
  let (ll, lr) ← sideTubes d .sideImpactLower
  let (ul, ur) ← sideTubes d .sideImpactUpper
  some ⟨ll, lr, ul, ur⟩

/-- x range all four tubes cover. -/
def SIS.xlo (s : SIS) : Rat := max (max s.ll.xlo s.lr.xlo) (max s.ul.xlo s.ur.xlo)
def SIS.xhi (s : SIS) : Rat := min (min s.ll.xhi s.lr.xhi) (min s.ul.xhi s.ur.xhi)
/-- The bay's cross-section at `x`: y between the right and left centrelines, z from the
lower tubes' bottom to the upper tubes' top. -/
def SIS.ylo (s : SIS) (x : Rat) : Rat := max (s.lr.yAt x) (s.ur.yAt x)
def SIS.yhi (s : SIS) (x : Rat) : Rat := min (s.ll.yAt x) (s.ul.yAt x)
def SIS.zlo (s : SIS) (x : Rat) : Rat := max (s.ll.zAt x - s.ll.r) (s.lr.zAt x - s.lr.r)
def SIS.zhi (s : SIS) (x : Rat) : Rat := min (s.ul.zAt x + s.ul.r) (s.ur.zAt x + s.ur.r)

/-- Highest and lowest points of the upper tubes' top surface. -/
def SIS.topMax (s : SIS) : Rat := max (max s.ul.a.z s.ul.b.z + s.ul.r) (max s.ur.a.z s.ur.b.z + s.ur.r)
def SIS.topMin (s : SIS) : Rat := min (min s.ul.a.z s.ul.b.z + s.ul.r) (min s.ur.a.z s.ur.b.z + s.ur.r)

/-- The slice of `p` at `x`, cut off at height `h`, lies in the bay's cross-section at `x`. -/
def SIS.sliceIn (s : SIS) (p : Part) (h x : Rat) : Prop :=
  s.ylo x ≤ p.min.y ∧ p.max.y ≤ s.yhi x ∧ s.zlo x ≤ p.min.z ∧ h ≤ s.zhi x

instance (s : SIS) (p : Part) (h x : Rat) : Decidable (s.sliceIn p h x) := by
  unfold SIS.sliceIn; infer_instance

/-- The portion of `p` below the upper tubes' highest point lies in the bay. The bay's
bounds are linear in x (max/min of lines), so the two end slices decide it. -/
def inBay (s : SIS) (p : Part) : Bool :=
  decide (s.topMax ≤ p.min.z) ||
  decide (p.min.x ≤ p.max.x ∧ s.xlo ≤ p.min.x ∧ p.max.x ≤ s.xhi ∧
    s.sliceIn p (min p.max.z s.topMax) p.min.x ∧ s.sliceIn p (min p.max.z s.topMax) p.max.x)

def F_9_1_1_a : CheckEntry where
  id := "F.9.1.1.a"
  statement := "the portion of every fuel system part below the top of the upper side impact tubes lies inside " ++
    "the side impact bay: at every x of the part, between the left and right side impact centrelines, from " ++
    "the lower tubes' bottom to the upper tubes' top, within the x range all four tubes cover; " ++
    "only passes are claimed"
  decide d := match sis? d with
    | some s => if (fuelParts d).isEmpty then .unknown
      else (Tri.ofBool ((fuelParts d).all (inBay s))).onlyYes
    | none => .unknown
  explain d := match sis? d with
    | some s =>
      (fuelParts d).map fun p =>
        { subject := p.name, verdict := if inBay s p then .yes else .unknown,
          detail := if decide (s.topMax ≤ p.min.z) then
              s!"entirely above the upper side impact tubes' top ({fmt3 s.topMax})"
            else if inBay s p then "inside the side impact bay"
            else s!"not inside the bay (x {fmt3 s.xlo}..{fmt3 s.xhi}; at x {fmt3 p.min.x}: " ++
              s!"y {fmt3 (s.ylo p.min.x)}..{fmt3 (s.yhi p.min.x)}, z {fmt3 (s.zlo p.min.x)}..{fmt3 (s.zhi p.min.x)}; " ++
              s!"at x {fmt3 p.max.x}: y {fmt3 (s.ylo p.max.x)}..{fmt3 (s.yhi p.max.x)}, " ++
              s!"z {fmt3 (s.zlo p.max.x)}..{fmt3 (s.zhi p.max.x)}); other Primary Structure regions need evidence" }
    | none => [{ subject := "side impact bay", verdict := .unknown,
                 detail := "needs exactly one straight left and one right lower and upper side impact tube, " ++
                   "not perpendicular to x" }]

def F_9_1_1_b : CheckEntry where
  id := "F.9.1.1.b"
  statement := "no fuel tank part reaches above the lowest point of the upper side impact tubes' top " ++
    "(then (b) is vacuous); otherwise undetermined"
  decide d := match sis? d with
    | some s => if (fuelOf d .tank).all (fun p => decide (p.max.z ≤ s.topMin)) then .yes else .unknown
    | none => .unknown
  explain d := match sis? d with
    | some s => (fuelOf d .tank).map fun p =>
        { subject := p.name, verdict := if decide (p.max.z ≤ s.topMin) then .yes else .unknown,
          detail := s!"top z = {fmt3 p.max.z}, upper side impact tubes' lowest top z = {fmt3 s.topMin}" }
    | none => [{ subject := "fuel tank", verdict := .unknown, detail := "no straight upper side impact tubes" }]

/-! ## IC.5.4 filler neck and sight tube -/

def tankTop? (d : Design) : Option Rat :=
  match fuelOf d .tank with
  | [] => none
  | p :: ps => some (ps.foldl (fun m q => max m q.max.z) p.max.z)

def capNeck? (d : Design) : Option Part :=
  match fuelOf d .fillerNeck with
  | [] => none
  | p :: ps => some (ps.foldl (fun m q => if m.max.z < q.max.z then q else m) p)

def IC_5_4_1 : CheckEntry where
  id := "IC.5.4.1"
  statement := "every filler neck box has an inner diameter of at least 35 mm"
  decide d := if (fuelOf d .fillerNeck).isEmpty then .unknown
    else Tri.all (fuelOf d .fillerNeck) fun p => match p.innerDiameterMm with
      | some id => Tri.ofBool (decide (35 ≤ id))
      | none => .unknown
  explain d := (fuelOf d .fillerNeck).map fun p =>
    match p.innerDiameterMm with
    | some id => { subject := p.name, verdict := Tri.ofBool (decide (35 ≤ id)),
                   detail := s!"inner diameter {fmt3 id} mm (min 35)",
                   value := some (ratF id), bound := some (.atLeast 35), unit := "mm" }
    | none => { subject := p.name, verdict := .unknown, detail := "no innerDiameterMm" }

def IC_5_4_2_a : CheckEntry where
  id := "IC.5.4.2.a"
  statement := "the filler neck portion nearest the cap (the fillerNeck box with the highest top) reaches at " ++
    "least 125 mm above the top of the fuel tank"
  decide d := match capNeck? d, tankTop? d with
    | some n, some t => Tri.ofBool (decide (125 ≤ n.max.z - t))
    | _, _ => .unknown
  explain d := match capNeck? d, tankTop? d with
    | some n, some t =>
      [{ subject := n.name, verdict := Tri.ofBool (decide (125 ≤ n.max.z - t)),
         detail := s!"{fmt3 (n.max.z - t)} mm above the tank top (min 125)",
         value := some (ratF (n.max.z - t)), bound := some (.atLeast 125), unit := "mm" }]
    | _, _ => [{ subject := "filler neck", verdict := .unknown, detail := "needs a fillerNeck box and a tank box" }]

def neckAxis (p : Part) : Rat := p.axisFromVerticalDeg.getD 0

def IC_5_4_2_b : CheckEntry where
  id := "IC.5.4.2.b"
  statement := "the filler neck portion nearest the cap is angled at most 30° from vertical (a box without " ++
    "axisFromVerticalDeg is vertical)"
  decide d := match capNeck? d with
    | some n => Tri.ofBool (decide (neckAxis n ≤ 30))
    | none => .unknown
  explain d := match capNeck? d with
    | some n =>
      [{ subject := n.name, verdict := Tri.ofBool (decide (neckAxis n ≤ 30)),
         detail := s!"{fmt3 (neckAxis n)}° from vertical (max 30)",
         value := some (ratF (neckAxis n)), bound := some (.atMost 30), unit := "deg" }]
    | none => [{ subject := "filler neck", verdict := .unknown, detail := "no fillerNeck box" }]

def sightTubes (d : Design) : List Part :=
  (fuelParts d).filter fun p => p.fuelComponent == some .sightTube || (p.fuelComponent == some .fillerNeck && p.clear)

def sightOK (t : Rat) (p : Part) : Bool := decide (125 ≤ p.max.z - p.min.z ∧ t ≤ p.min.z)

def IC_5_4_3 : CheckEntry where
  id := "IC.5.4.3"
  statement := "a sight tube (a sightTube box, or a fillerNeck marked clear) is at least 125 mm tall and entirely " ++
    "above the top of the fuel tank (a, c); its 6 mm inside diameter (b) needs evidence"
  decide d := match tankTop? d with
    | some t => if (sightTubes d).isEmpty then .unknown else Tri.ofBool ((sightTubes d).any (sightOK t))
    | none => .unknown
  explain d := match tankTop? d with
    | some t => (sightTubes d).map fun p =>
        { subject := p.name, verdict := Tri.ofBool (sightOK t p),
          detail := s!"visible height {fmt3 (p.max.z - p.min.z)} mm (min 125), bottom z {fmt3 p.min.z} vs tank top {fmt3 t}" }
    | none => [{ subject := "sight tube", verdict := .unknown, detail := "no fuel tank box" }]

end Chassis
