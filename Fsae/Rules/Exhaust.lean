import Fsae.Rules.Fluids

/-!
# Exhaust protection (IC.7) and thermal protection (T.1.6)

Parts are boxes. The gap between two boxes is their closest-point distance
(per-axis gaps, squared and summed), compared exactly. T.1.6.3.b's air gap is
read as a gap of at least 25 mm, which also gives T.1.6.3.a's "no direct
contact". Radiation shielding (T.1.6.3.c) and material thicknesses are not in
the format and need evidence.
-/

namespace Fsae

/-- The gap between two closed intervals (0 when they meet). -/
def ivGap (lo hi lo' hi' : Rat) : Rat := max 0 (max (lo' - hi) (lo - hi'))

/-- The squared closest-point distance between two boxes. -/
def boxGap2 (a b : Part) : Rat :=
  ivGap a.min.x a.max.x b.min.x b.max.x ^ 2 + ivGap a.min.y a.max.y b.min.y b.max.y ^ 2 +
    ivGap a.min.z a.max.z b.min.z b.max.z ^ 2

/-- At least 25 mm of air between the boxes. -/
def gap25 (a b : Part) : Bool := decide (625 ≤ boxGap2 a b)

def exhausts (d : Design) : List Part := d.parts.filter (·.role == .exhaust)

/-! ## IC.7.1.1 -/

def oilSystems : List CatchSystem := [.engineOil, .differential, .gearbox]

/-- Flammable (fuel and oil systems) or thermally sensitive (batteries, brake fluid parts, composites). -/
def sensitive (p : Part) : Bool :=
  p.role == .fuelSystem || p.role == .lowVoltageBattery || p.role == .brakeMasterCylinder ||
    p.role == .brakeReservoir || p.material == some .composite ||
    (p.role == .catchCan && match p.catchSystem with
      | some s => oilSystems.contains s
      | none => false)

/-- Possibly flammable or sensitive: bodywork, an aerodynamic device or a floor panel of undeclared or other material may be
composite, and a part tagged `other` may hold oil or be electrical. -/
def maybeSensitive (p : Part) : Bool :=
  p.role == .other || ((p.role == .bodywork || p.role == .aeroDevice || p.role == .floorCloseout) && p.material != some .composite &&
    p.material != some .steel && p.material != some .aluminum)

def sepTri (e p : Part) : Tri :=
  if gap25 e p then .yes else if sensitive p then .no else if maybeSensitive p then .unknown else .yes

def exhaustSepTri (d : Design) : Tri :=
  if (exhausts d).isEmpty then .unknown
  else Tri.all (exhausts d) fun e => Tri.all d.parts (sepTri e)

def gapStr (a b : Part) : String := fmtF3 (ratF (boxGap2 a b)).sqrt

def IC_7_1_1 : CheckEntry where
  id := "IC.7.1.1"
  statement := "every exhaust box has an air gap of at least 25 mm (T.1.6.3.b; no contact, T.1.6.3.a) to every fuel " ++
    "system part, oil catch can (engine oil, differential, gearbox), battery, brake master cylinder or reservoir, and " ++
    "part declared composite (bodywork or a floor panel of undeclared material, or a part tagged other, within 25 mm " ++
    "is undetermined); the engine, the exhaust's mount, is excluded; radiation shielding (T.1.6.3.c) needs evidence"
  decide := exhaustSepTri
  explain d :=
    if (exhausts d).isEmpty then [({ subject := "exhaust", verdict := .unknown, detail := "no exhaust part" } : Finding)]
    else (exhausts d).flatMap fun e =>
      (d.parts.filter fun p => (sensitive p || maybeSensitive p) && !gap25 e p).map fun p =>
        { subject := s!"{e.name} to {p.name}", verdict := sepTri e p, detail := s!"gap {gapStr e p} mm (at least 25)" }

/-! ## T.1.6.3 heat sources and the places the driver could contact -/

def heatSource (p : Part) : Bool :=
  p.role == .exhaust || p.role == .engine || p.role == .coolant ||
    (p.role == .catchCan && p.catchSystem == some .coolant)

def contactPlace (p : Part) : Bool := p.role == .seat || p.role == .firewall || p.role == .floorCloseout

def heatPairs (d : Design) : List (Part × Part) :=
  (d.parts.filter heatSource).flatMap fun h => (d.parts.filter contactPlace).map (h, ·)

def heatTri (d : Design) : Tri :=
  if (d.parts.filter contactPlace).isEmpty then .unknown
  else Tri.all (heatPairs d) fun p => Tri.ofBool (gap25 p.1 p.2)

def T_1_6_3 : CheckEntry where
  id := "T.1.6.3"
  statement := "every heat source (exhaust, engine, coolant part, coolant catch can) has an air gap of at least 25 mm " ++
    "(T.1.6.3.b; no contact, T.1.6.3.a) to the seat and to every firewall and floor closeout part, the places the " ++
    "driver could contact; radiation shielding (T.1.6.3.c), undrawn hoses and other surfaces need evidence"
  decide := heatTri
  explain d := (heatPairs d).filter (fun p => !gap25 p.1 p.2) |>.map fun p =>
    { subject := s!"{p.1.name} to {p.2.name}", verdict := .no, detail := s!"gap {gapStr p.1 p.2} mm (at least 25)" }

/-! ## IC.7.2.3 -/

def mainHoopNodes (d : Design) : List Vec3 :=
  (d.withRole .mainHoop).flatMap fun m => m.segments.flatMap fun s => [d.pos s.start, d.pos s.stop]

/-- The box is wholly behind (or level with) every Main Hoop node. -/
def behindHoop (d : Design) (p : Part) : Bool := (mainHoopNodes d).all fun n => decide (p.max.x ≤ n.x)

def hoopTri (d : Design) : Tri :=
  if (exhausts d).isEmpty || (mainHoopNodes d).isEmpty then .unknown
  else if (exhausts d).all (behindHoop d) then .yes else .unknown

def IC_7_2_3 : CheckEntry where
  id := "IC.7.2.3"
  statement := "every exhaust box is wholly behind the Main Hoop (box max.x at most the x of every Main Hoop node), " ++
    "so no exhaust part protrudes ahead of it (otherwise undetermined: shielding is not in the format)"
  decide := hoopTri
  explain d := (exhausts d).map fun p =>
    { subject := p.name, verdict := if behindHoop d p then .yes else .unknown,
      detail := s!"box max.x {fmt3 p.max.x}" }

/-! ## Evidence -/

def T_1_6_1 : CheckEntry := evidenceEntry "T.1.6.1" "the driver cannot contact surfaces above 60 °C: evidence"
def IC_7_2_1 : CheckEntry := evidenceEntry "IC.7.2.1" "exhaust routed to keep fumes from the driver: evidence"
def IC_7_2_4 : CheckEntry := evidenceEntry "IC.7.2.4" "no fibrous or absorbent wrap on the exhaust: evidence"
def IC_7_3_2 : CheckEntry := evidenceEntry "IC.7.3.2" "manually adjustable tuning devices need tools: evidence"
def IC_7_4 : CheckEntry := evidenceEntry "IC.7.4" "no breather to the exhaust, no vacuum device on it: evidence"

end Fsae
