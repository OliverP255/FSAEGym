import Chassis.Rules.Shutdown

/-!
# Fluids: drain holes (T.5.5.4) and catch cans (T.5.6)

Catch cans are boxes of role `catchCan`; drain holes are points of role
`drainHole`, each the centre of the hole's exit on the underside of the
structure or pan, read as a horizontal circle in plan of its declared diameter.

The chassis's nodes are the segment ends of all its members; its lowest point is
the lowest point of its tube surfaces (`bottomI`).
-/

namespace Chassis

/-! ## Chassis references -/

def chassisNodes (d : Design) : List Vec3 :=
  d.members.flatMap fun m => m.segments.flatMap fun s => [d.pos s.start, d.pos s.stop]

/-- `(x, y)` lies within the plan extent of the chassis's nodes. -/
def inNodePlan (d : Design) (p : Vec3) : Bool :=
  (chassisNodes d).any (·.x ≤ p.x) && (chassisNodes d).any (p.x ≤ ·.x) &&
    (chassisNodes d).any (·.y ≤ p.y) && (chassisNodes d).any (p.y ≤ ·.y)

/-! ## T.5.5.4 drain holes -/

def drainHoles (d : Design) : List NamedPoint := d.points.filter (·.role == .drainHole)

def listPairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (x, ·) ++ listPairs xs

def holeDia (h : NamedPoint) : Tri :=
  match h.diameterMm with
  | some r => Tri.ofBool (decide (25 ≤ r))
  | none => .unknown

/-- The two holes' plan circles do not overlap. -/
def holesApart (a b : NamedPoint) : Bool :=
  let r := (a.diameterMm.getD 0 + b.diameterMm.getD 0) / 2
  decide (r * r ≤ (a.at_.x - b.at_.x) ^ 2 + (a.at_.y - b.at_.y) ^ 2)

/-- Two holes, each at least 25 mm, not overlapping. -/
def setTri (p : NamedPoint × NamedPoint) : Tri := ((holeDia p.1).and (holeDia p.2)).and (Tri.ofBool (holesApart p.1 p.2))

/-- (a) The hole is at most `onTol` above the chassis's lowest point, within its nodes' plan extent. -/
def atLowestTri (d : Design) (h : NamedPoint) : Tri :=
  (Interval.geTri (bottomI d d.members) (h.at_.z - onTol)).and (Tri.ofBool (inNodePlan d h.at_))

def liquidRoles : List PartRole := [.fuelSystem, .coolant, .engine, .catchCan, .brakeMasterCylinder, .brakeReservoir]

/-- The driver position's rear: the seat's min.x (one seat). -/
def seatRear? (d : Design) : Option Rat :=
  match d.parts.filter (·.role == .seat) with
  | [s] => some s.min.x
  | _ => none

/-- Liquid sources with some point behind `rear`. -/
def sourcesBehind (d : Design) (rear : Rat) : List Part :=
  d.parts.filter fun p => liquidRoles.contains p.role && decide (p.min.x < rear)

/-- (b) The hole's whole circle is behind the seat and ahead of every liquid source behind it. -/
def betweenOK (rear : Rat) (srcs : List Part) (h : NamedPoint) : Bool :=
  let r := h.diameterMm.getD 0 / 2
  decide (h.at_.x + r ≤ rear) && srcs.all fun s => decide (s.max.x ≤ h.at_.x - r)

def behindDriverTri (d : Design) (h : NamedPoint) : Tri :=
  match seatRear? d with
  | some rear => if (sourcesBehind d rear).isEmpty then .unknown else Tri.ofBool (betweenOK rear (sourcesBehind d rear) h)
  | none => .unknown

def drainSetTri (d : Design) (loc : Design → NamedPoint → Tri) : Tri :=
  Tri.any (listPairs (drainHoles d)) fun p => (setTri p).and ((loc d p.1).and (loc d p.2))

def T_5_5_4 : CheckEntry where
  id := "T.5.5.4"
  statement := "there is a set of two drain holes (each declaring diameterMm ≥ 25, plan circles not overlapping) " ++
    "at the lowest point of the chassis (each hole's exit at most onTol above the lowest point of the tube " ++
    "surfaces, within the plan extent of the chassis's nodes), and a set rearward of the driver position and " ++
    "forward of the liquid sources (each whole circle behind the seat's min.x and ahead of the max.x of every " ++
    "fuel, coolant, engine, catch can or brake fluid part with some point behind the seat); one set may be both (c)"
  decide d := (drainSetTri d atLowestTri).and (drainSetTri d behindDriverTri)
  explain d :=
    if (drainHoles d).isEmpty then [({ subject := "drain holes", verdict := .no, detail := "no drainHole point" } : Finding)]
    else (drainHoles d).map fun h =>
      { subject := h.name, verdict := (holeDia h).and ((atLowestTri d h).or (behindDriverTri d h)),
        detail := s!"diameter {(h.diameterMm.map fmt3).getD "not declared"}; at the lowest point: " ++
          s!"{triName (atLowestTri d h)}; behind the driver, ahead of the liquids: {triName (behindDriverTri d h)}" }

/-! ## T.5.6 catch cans -/

def cans (d : Design) : List Part := d.parts.filter (·.role == .catchCan)
def cansFor (d : Design) (ss : List CatchSystem) : List Part :=
  (cans d).filter fun p => match p.catchSystem with
    | some s => ss.contains s
    | none => false

def hasRole (d : Design) (r : PartRole) : Bool := d.parts.any (·.role == r)

/-- The boxes' interiors overlap. -/
def overlapIn (a b : Part) : Bool :=
  decide (a.min.x < b.max.x ∧ b.min.x < a.max.x ∧ a.min.y < b.max.y ∧ b.min.y < a.max.y ∧
    a.min.z < b.max.z ∧ b.min.z < a.max.z)

def separateOK (d : Design) : Bool :=
  (!hasRole d .coolant || !(cansFor d [.coolant]).isEmpty) && (!hasRole d .engine || !(cansFor d [.engineOil]).isEmpty) &&
    (listPairs (cans d)).all fun p => !overlapIn p.1 p.2

def T_5_6_1 : CheckEntry where
  id := "T.5.6.1"
  statement := "a coolant catch can when any part is tagged coolant, an engineOil catch can when any part is tagged " ++
    "engine, and no two catch cans overlapping (separate containers); that every powertrain vent has one needs " ++
    "evidence"
  decide d := Tri.ofBool (separateOK d)
  explain d :=
    [{ subject := "catch cans", verdict := Tri.ofBool (separateOK d),
       detail := s!"{(cansFor d [.coolant]).length} coolant, {(cansFor d [.engineOil]).length} engine oil, " ++
         s!"{(cans d).length} in all; coolant parts drawn: {hasRole d .coolant}, engine drawn: {hasRole d .engine}" }]

def firewalls (d : Design) : List Part := d.parts.filter (·.role == .firewall)

def placeOK (d : Design) (sh : Rat) (p : Part) : Bool :=
  (firewalls d).all (fun f => decide (p.max.x ≤ f.min.x)) && decide (p.max.z < sh)

def placeTri (d : Design) (p : Part) : Tri :=
  match d.driverTemplate with
  | some t => if (firewalls d).isEmpty then .unknown else Tri.ofBool (placeOK d t.shoulder.z p)
  | none => .unknown

def T_5_6_2_b : CheckEntry where
  id := "T.5.6.2.b"
  statement := "every catch can is rearward of the Firewall (box max.x at most the min.x of every firewall part) and " ++
    "below the driver's shoulder level (box max.z below the 95th percentile template's shoulder point)"
  decide d := Tri.all (cans d) (placeTri d)
  explain d := (cans d).map fun p =>
    { subject := p.name, verdict := placeTri d p,
      detail := s!"box max.x {fmt3 p.max.x}, max.z {fmt3 p.max.z}" ++
        (match d.driverTemplate with
         | some t => s!"; shoulder z {fmt3 t.shoulder.z}"
         | none => "; no driver template") }

def boxVolume (p : Part) : Rat := (p.max.x - p.min.x) * (p.max.y - p.min.y) * (p.max.z - p.min.z)

/-- Declared capacity at least the larger of 10% of the system's fluid and `m` litres, and within the box. -/
def capTri (m : Rat) (p : Part) : Tri :=
  match p.capacityL, p.systemFluidL with
  | some c, some f => Tri.ofBool (decide (m ≤ c ∧ f / 10 ≤ c ∧ c * 1000000 ≤ boxVolume p))
  | _, _ => .unknown

def capFinding (m : Rat) (p : Part) : Finding :=
  { subject := p.name, verdict := capTri m p,
    detail := s!"capacityL {(p.capacityL.map fmt3).getD "not declared"}, systemFluidL " ++
      s!"{(p.systemFluidL.map fmt3).getD "not declared"}, box volume {fmt3 (boxVolume p / 1000000)} L (at least " ++
      s!"{fmt3 m} L and 10% of the fluid)" }

def T_5_6_3 : CheckEntry where
  id := "T.5.6.3"
  statement := "every coolant and engineOil catch can declares capacityL of at least 0.9 and at least 10% of its " ++
    "systemFluidL, and no more than its box volume"
  decide d := Tri.all (cansFor d [.coolant, .engineOil]) (capTri (9 / 10))
  explain d := (cansFor d [.coolant, .engineOil]).map (capFinding (9 / 10))

def T_5_6_4 : CheckEntry where
  id := "T.5.6.4"
  statement := "every differential and gearbox catch can declares capacityL of at least 0.5 and at least 10% of its " ++
    "systemFluidL, and no more than its box volume (with none this holds)"
  decide d := Tri.all (cansFor d [.differential, .gearbox]) (capTri (1 / 2))
  explain d := (cansFor d [.differential, .gearbox]).map (capFinding (1 / 2))

def ventTri (d : Design) (p : Part) : Tri :=
  match p.ventHoseInnerDiameterMm, p.ventHoseOutletZ with
  | some r, some z => if (chassisNodes d).isEmpty then .unknown
      else Tri.ofBool (decide (3 ≤ r) && (chassisNodes d).all fun n => decide (z ≤ n.z))
  | _, _ => .unknown

def T_5_6_5 : CheckEntry where
  id := "T.5.6.5"
  statement := "every coolant catch can declares a vent hose of inner diameter at least 3 mm ending (ventHoseOutletZ) " ++
    "at or below the chassis's lowest node (its bottom level); with no coolant catch can this holds"
  decide d := Tri.all (cansFor d [.coolant]) (ventTri d)
  explain d := (cansFor d [.coolant]).map fun p =>
    { subject := p.name, verdict := ventTri d p,
      detail := s!"hose inner diameter {(p.ventHoseInnerDiameterMm.map fmt3).getD "not declared"}, outlet z " ++
        s!"{(p.ventHoseOutletZ.map fmt3).getD "not declared"}" }

def T_5_5_1 : CheckEntry := evidenceEntry "T.5.5.1" "cooling and lubrication systems sealed: evidence"
def T_5_5_2 : CheckEntry := evidenceEntry "T.5.5.2" "no leak when tilted to 45°: evidence"
def T_5_5_3 : CheckEntry := evidenceEntry "T.5.5.3" "leaks do not collect at or contact the driver: evidence"
def T_5_5_5 : CheckEntry := evidenceEntry "T.5.5.5" "no absorbent material or open collection devices: evidence"
def T_5_6_2_a : CheckEntry := evidenceEntry "T.5.6.2.a" "catch cans hold boiling water without deformation: evidence"
def T_5_6_2_c : CheckEntry := evidenceEntry "T.5.6.2.c" "catch cans positively retained, no tie wraps or tape: evidence"

end Chassis
