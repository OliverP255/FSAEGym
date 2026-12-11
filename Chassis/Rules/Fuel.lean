import Chassis.Rules.Brakes

/-!
# F.9 fuel system location, IC.5.4 filler neck and sight tube

Readings (recommended, stated in the report):

* F.9.1.2: every fuelSystem part is no lower than the lowest point of the
  structural tubes' surface (as T.3.1.9).
* F.9.1.1.a: the portion of every fuelSystem part below the top of the upper side
  impact tubes lies inside the side impact bay: between the left and right side
  impact centrelines in y, from the lower tubes' bottom to the upper tubes' top
  in z, over the x range that all four tubes cover. That box lies inside the
  hull of the four tubes. Needs straight side impact tubes running along x;
  only passes are claimed.
* F.9.1.1.b: vacuous when no tank part reaches above the upper side impact
  tubes; otherwise undetermined.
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

/-- A straight side impact tube running along x: (x range, y, z, radius). -/
structure AxisTube where
  xlo : Rat
  xhi : Rat
  y : Rat
  z : Rat
  r : Rat

def axisTube? (d : Design) (m : Member) : Option AxisTube :=
  match m.segments with
  | [.line i j] =>
    let a := d.pos i
    let b := d.pos j
    if a.y = b.y ∧ a.z = b.z ∧ 0 ≤ m.r then some ⟨min a.x b.x, max a.x b.x, a.y, a.z, m.r⟩ else none
  | _ => none

/-- The bay box: (x, y, z) ranges, from one left and one right tube of each kind. -/
structure Bay where
  xlo : Rat
  xhi : Rat
  ylo : Rat
  yhi : Rat
  zlo : Rat
  zhi : Rat

def sideTubes (d : Design) (r : Role) : Option (AxisTube × AxisTube) :=
  match (d.withRole r).filterMap (axisTube? d) with
  | [p, q] => if p.y < 0 ∧ 0 < q.y then some (q, p) else if q.y < 0 ∧ 0 < p.y then some (p, q) else none
  | _ => none

def bay? (d : Design) : Option Bay := do
  let (ll, lr) ← sideTubes d .sideImpactLower
  let (ul, ur) ← sideTubes d .sideImpactUpper
  some { xlo := max (max ll.xlo lr.xlo) (max ul.xlo ur.xlo), xhi := min (min ll.xhi lr.xhi) (min ul.xhi ur.xhi),
         ylo := max lr.y ur.y, yhi := min ll.y ul.y,
         zlo := max ll.z lr.z - min ll.r lr.r, zhi := min ul.z ur.z + min ul.r ur.r }

/-- Top of the upper side impact tubes (the higher one). -/
def usiTop? (d : Design) : Option Rat := do
  let (ul, ur) ← sideTubes d .sideImpactUpper
  some (max (ul.z + ul.r) (ur.z + ur.r))

/-- The portion of `p` below height `top` lies inside the bay. -/
def inBay (b : Bay) (top : Rat) (p : Part) : Bool :=
  decide (top ≤ p.min.z) ||
  decide (b.xlo ≤ p.min.x ∧ p.max.x ≤ b.xhi ∧ b.ylo ≤ p.min.y ∧ p.max.y ≤ b.yhi ∧ b.zlo ≤ p.min.z ∧
          min p.max.z top ≤ b.zhi)

def F_9_1_1_a : CheckEntry where
  id := "F.9.1.1.a"
  statement := "the portion of every fuel system part below the top of the upper side impact tubes lies inside " ++
    "the side impact bay (between the left and right side impact centrelines, from the lower tubes' bottom to " ++
    "the upper tubes' top, over the x range all four cover; inside the tubes' hull); only passes are claimed"
  decide d := match bay? d, usiTop? d with
    | some b, some top => if (fuelParts d).isEmpty then .unknown
      else (Tri.ofBool ((fuelParts d).all (inBay b top))).onlyYes
    | _, _ => .unknown
  explain d := match bay? d, usiTop? d with
    | some b, some top =>
      (fuelParts d).map fun p =>
        { subject := p.name, verdict := if inBay b top p then .yes else .unknown,
          detail := if decide (top ≤ p.min.z) then s!"entirely above the upper side impact tubes' top ({fmt3 top})"
            else if inBay b top p then "inside the side impact bay"
            else s!"not inside the bay x {fmt3 b.xlo}..{fmt3 b.xhi}, y {fmt3 b.ylo}..{fmt3 b.yhi}, " ++
              s!"z {fmt3 b.zlo}..{fmt3 b.zhi} (other Primary Structure regions need evidence)" }
    | _, _ => [{ subject := "side impact bay", verdict := .unknown,
                 detail := "needs one straight left and right lower and upper side impact tube along x" }]

def F_9_1_1_b : CheckEntry where
  id := "F.9.1.1.b"
  statement := "no fuel tank part reaches above the top of the upper side impact tubes (then (b) is vacuous); " ++
    "otherwise undetermined"
  decide d := match usiTop? d with
    | some top => if (fuelOf d .tank).all (fun p => decide (p.max.z ≤ top)) then .yes else .unknown
    | none => .unknown
  explain d := match usiTop? d with
    | some top => (fuelOf d .tank).map fun p =>
        { subject := p.name, verdict := if decide (p.max.z ≤ top) then .yes else .unknown,
          detail := s!"top z = {fmt3 p.max.z}, upper side impact tubes' top z = {fmt3 top}" }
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
