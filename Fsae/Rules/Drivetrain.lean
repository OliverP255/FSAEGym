import Fsae.Rules.Exhaust

/-!
# Drivetrain shields and guards (T.5.2)

One entry per clause, so that no clause hides behind another's pass. The chain (`suspension.json`)
gives the sprocket centres, each sprocket's radius to the outer edge of the chain on it, the
chain's width and its plane. A shield is a box tagged `chainGuard`, the envelope of a curved part:
a box can show that the shield's envelope spans the chain, its width and its centring, but not where its
own ends stop, nor whether its bottom is closed. Those, thickness, gaps, fasteners and finger guards
need evidence.
-/

namespace Fsae

def guards (d : Design) : List Part := partsWith d .chainGuard

/-- The chain's rearmost and foremost x, highest z, and the lowest point of either sprocket. -/
def ChainData.xLo (c : ChainData) : Rat := min (c.drive.center.x - c.drive.radius) (c.driven.center.x - c.driven.radius)
def ChainData.xHi (c : ChainData) : Rat := max (c.drive.center.x + c.drive.radius) (c.driven.center.x + c.driven.radius)
def ChainData.top (c : ChainData) : Rat := max (c.drive.center.z + c.drive.radius) (c.driven.center.z + c.driven.radius)
def ChainData.low (c : ChainData) : Rat := min (c.drive.center.z - c.drive.radius) (c.driven.center.z - c.driven.radius)

/-- The box's fore-aft span contains `x`. -/
def spansX (g : Part) (x : Rat) : Bool := decide (g.min.x ≤ x) && decide (x ≤ g.max.x)

/-- A check on the chain and the shield's pieces; undetermined without either. -/
def onShield (d : Design) (f : ChainData → List Part → Tri) : Tri :=
  match d.chain with
  | none => .unknown
  | some c => if (guards d).isEmpty then .unknown else f c (guards d)

def shieldFindings (d : Design) (f : ChainData → List Part → List Finding) : List Finding :=
  match d.chain with
  | none => [{ subject := "chain guard", verdict := .unknown, detail := "no chain data (use --suspension)" }]
  | some c =>
    if (guards d).isEmpty then
      [{ subject := "chain guard", verdict := .unknown, detail := "no part is tagged chainGuard" }]
    else f c (guards d)

/-! ## T.5.2.2.a solid material -/

def solidTri (g : Part) : Tri :=
  match g.construction with
  | some .solid => .yes
  | some .other => .no
  | none => .unknown

def T_5_2_2_a : CheckEntry where
  id := "T.5.2.2.a"
  statement := "every chainGuard box declares construction solid (not perforated)"
  decide d := onShield d fun _ gs => Tri.all gs solidTri
  explain d := shieldFindings d fun _ gs => gs.map fun g =>
    { subject := g.name, verdict := solidTri g,
      detail := match g.construction with
        | some .solid => "declared solid"
        | some .other => "declared not solid"
        | none => "no construction declared" }

/-! ## T.5.2.2.b coverage -/

def coverTri (c : ChainData) (gs : List Part) : Tri :=
  if gs.any fun g => spansX g c.xLo && spansX g c.xHi && decide (c.top ≤ g.max.z) then .yes
  else if decide (c.xLo ≤ c.xHi) && (gs.all (fun g => !spansX g c.xLo) || gs.all (fun g => !spansX g c.xHi)) then .no
  else if gs.all fun g => decide (g.max.z < c.top) then .no
  else .unknown

def T_5_2_2_b : CheckEntry where
  id := "T.5.2.2.b"
  statement := "the chainGuard boxes span the chain fore and aft, from the rearmost to the foremost edge of the " ++
    "sprockets, and one reaches the top of the chain; one box spanning it all passes, an end or the top that no box " ++
    "reaches fails, several pieces that meet only between the ends are undetermined. A sprocket's declared radius " ++
    "must reach the outer edge of the chain on it"
  decide d := onShield d coverTri
  explain d := shieldFindings d fun c gs => gs.map fun g =>
    { subject := g.name, verdict := coverTri c [g],
      detail := s!"box x [{fmt3 g.min.x}, {fmt3 g.max.x}], top {fmt3 g.max.z}; chain x [{fmt3 c.xLo}, {fmt3 c.xHi}], " ++
        s!"top {fmt3 c.top}" }

/-! ## T.5.2.2.c the ends reach low enough -/

def reachesLow (c : ChainData) (gs : List Part) (x : Rat) : Bool :=
  gs.any fun g => spansX g x && decide (g.min.z ≤ c.low)

def T_5_2_2_c : CheckEntry where
  id := "T.5.2.2.c"
  statement := "at each end of the chain a chainGuard box reaches down to the lowest point of the sprockets (declared " ++
    "radius, to the outer edge of the chain) or lower; a box is an envelope, so that the shield's own two ends reach " ++
    "that low needs evidence"
  decide d := onShield d fun c gs => Tri.ofBool (reachesLow c gs c.xLo && reachesLow c gs c.xHi)
  explain d := shieldFindings d fun c gs =>
    [("rear end", c.xLo), ("front end", c.xHi)].map fun (n, x) =>
      { subject := n, verdict := Tri.ofBool (reachesLow c gs x),
        detail := s!"lowest sprocket point z {fmt3 c.low}; boxes at x {fmt3 x} go down to z " ++
          ", ".intercalate ((gs.filter (spansX · x)).map fun g => fmt3 g.min.z) }

/-! ## T.5.2.2.d components below the chain -/

/-- Roles that are none of fuel, brake lines, control, pressurized or electrical components. Every other
role counts, `other`, the engine and coolant parts included: a box does not say what it carries. -/
def harmlessBelow (r : PartRole) : Bool :=
  [PartRole.antiIntrusionPlate, .impactAttenuator, .seat, .firewall, .chainGuard, .headRestraint, .bodywork,
   .aeroDevice, .catchCan, .exhaust, .jackingPoint, .floorCloseout].contains r

/-- The part meets the shield's plan rectangle (touching counts) and has some of it below the shield's top. -/
def belowShield (g p : Part) : Bool :=
  decide (p.min.x ≤ g.max.x) && decide (g.min.x ≤ p.max.x) && decide (p.min.y ≤ g.max.y) && decide (g.min.y ≤ p.max.y) &&
    decide (p.min.z < g.max.z)

/-- Point roles that are switches, lights or controls. -/
def electricalPoint (r : PointRole) : Bool :=
  [PointRole.brakeLight, .primaryMasterSwitch, .control, .brakeOverTravelSwitch, .inertiaSwitch].contains r

def pointBelow (g : Part) (p : NamedPoint) : Bool :=
  decide (g.min.x ≤ p.at_.x) && decide (p.at_.x ≤ g.max.x) && decide (g.min.y ≤ p.at_.y) && decide (p.at_.y ≤ g.max.y) &&
    decide (p.at_.z < g.max.z)

def clearBelow (d : Design) (g : Part) : Bool :=
  d.parts.all (fun p => harmlessBelow p.role || !belowShield g p) &&
    d.points.all fun p => !electricalPoint p.role || !pointBelow g p

def T_5_2_2_d : CheckEntry where
  id := "T.5.2.2.d"
  statement := "no drawn part that could be a fuel, brake, control, pressurized or electrical component is below the " ++
    "chain: none meets a chainGuard box's plan rectangle with any of it below that box's top (every role but the " ++
    "plate, attenuator, seat, firewall, guard, head restraint, bodywork, aero device, catch can, exhaust, jacking " ++
    "point and floor closeout counts, and so do switch, light and control points); if one is there the shield must cover the chain's " ++
    "bottom, which a box cannot show. Undrawn brake lines, hoses and wiring need evidence"
  decide d := onShield d fun _ gs => if gs.all (clearBelow d) then .yes else .unknown
  explain d := shieldFindings d fun _ gs => gs.flatMap fun g =>
    let ps := (d.parts.filter fun p => !harmlessBelow p.role && belowShield g p).map (·.name) ++
      (d.points.filter fun p => electricalPoint p.role && pointBelow g p).map (·.name)
    if ps.isEmpty then [{ subject := g.name, verdict := .yes, detail := "no such drawn part or point below it" }]
    else ps.map fun n =>
      { subject := s!"{n} below {g.name}", verdict := .unknown,
        detail := "boxes overlap in plan and it reaches below the guard's top: show that it is clear of the chain or that " ++
          "the shield covers the chain's bottom" }

/-! ## T.5.2.7 chain shields -/

def steelTri (g : Part) : Tri :=
  match g.material with
  | some .steel => .yes
  | some _ => .no
  | none => .unknown

def T_5_2_7_a : CheckEntry where
  id := "T.5.2.7.a"
  statement := "every chainGuard box declares material steel; the 2.66 mm minimum thickness is not in the format and " ++
    "needs evidence"
  decide d := onShield d fun _ gs => Tri.all gs steelTri
  explain d := shieldFindings d fun _ gs => gs.map fun g =>
    { subject := g.name, verdict := steelTri g,
      detail := match g.material with
        | some .steel => "declared steel"
        | some _ => "declared a material other than steel"
        | none => "no material declared" }

def T_5_2_7_b : CheckEntry where
  id := "T.5.2.7.b"
  statement := "every chainGuard box is at least three chain widths wide (y)"
  decide d := onShield d fun c gs => Tri.all gs fun g => Tri.ofBool (decide (3 * c.widthMm ≤ g.max.y - g.min.y))
  explain d := shieldFindings d fun c gs => gs.map fun g =>
    { subject := g.name, verdict := Tri.ofBool (decide (3 * c.widthMm ≤ g.max.y - g.min.y)),
      detail := s!"{fmt3 (g.max.y - g.min.y)} mm wide (3 × {fmt3 c.widthMm})",
      value := some (ratF (g.max.y - g.min.y)), bound := some (.atLeast (ratF (3 * c.widthMm))), unit := "mm" }

/-- The box's mid-plane is within `onTol` of the chain plane. -/
def centredOn (c : ChainData) (g : Part) : Bool :=
  decide ((g.min.y + g.max.y) / 2 - c.planeY ≤ onTol) && decide (c.planeY - (g.min.y + g.max.y) / 2 ≤ onTol)

def T_5_2_7_c : CheckEntry where
  id := "T.5.2.7.c"
  statement := "the mid-plane (y) of every chainGuard box is within onTol (the exporter's merge tolerance) of the chain plane"
  decide d := onShield d fun c gs => Tri.all gs fun g => Tri.ofBool (centredOn c g)
  explain d := shieldFindings d fun c gs => gs.map fun g =>
    { subject := g.name, verdict := Tri.ofBool (centredOn c g),
      detail := s!"mid-plane y {fmt3 ((g.min.y + g.max.y) / 2)}, chain plane y {fmt3 c.planeY}" }

/-! ## Evidence -/

def T_5_2_1 : CheckEntry := evidenceEntry "T.5.2.1"
  "every exposed high speed final drivetrain part (sprockets, gears, clutch) has a scatter shield: evidence"
def T_5_2_5 : CheckEntry := evidenceEntry "T.5.2.5" "gaps between the pieces of a scatter shield under 3 mm: evidence"
def T_5_2_7_d : CheckEntry := evidenceEntry "T.5.2.7.d" "the shield stays aligned with the chain under all conditions: evidence"
def T_5_2_9 : CheckEntry := evidenceEntry "T.5.2.9"
  "shield and guard fasteners are Critical Fasteners of at least 6 mm or 1/4 inch diameter: evidence"
def T_5_2_10_a : CheckEntry := evidenceEntry "T.5.2.10.a"
  "finger guards cover the drivetrain parts that spin with the vehicle stationary and the engine running: evidence"
def T_5_2_10_b : CheckEntry := evidenceEntry "T.5.2.10.b" "finger guard material resists finger forces: evidence"
def T_5_2_10_c : CheckEntry := evidenceEntry "T.5.2.10.c" "no 12 mm diameter object passes through a finger guard: evidence"
def T_3_1_8 : CheckEntry := evidenceEntry "T.3.1.8"
  "the Brake System is shielded from drivetrain failure and minor collisions: evidence"
def IC_2_3_3_a : CheckEntry := evidenceEntry "IC.2.3.3.a" "intake supports to the engine are rigid: evidence"
def IC_2_3_3_b : CheckEntry := evidenceEntry "IC.2.3.3.b"
  "intake supports to the Chassis isolate engine movement and chassis flex: evidence"
def IC_5_3_1_a : CheckEntry := evidenceEntry "IC.5.3.1.a"
  "a rigid Fuel Tank is securely attached and chassis flex does not load it: evidence"
def IC_5_3_1_b : CheckEntry := evidenceEntry "IC.5.3.1.b"
  "a rigid Fuel Tank carries no load from the Roll Hoops, suspension, engine or gearbox mounts: evidence"

end Fsae
