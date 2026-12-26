import Fsae.Systems

/-!
# The `Design` data model

This is the Lean side of `design.json` (see `docs/design-json.md`). A `Design` as
parsed is only *structurally* typed; `Fsae.Design.WellFormed` (in
`Fsae/WellFormed.lean`) states the invariants every later rule may assume.

A *member* is one piece of tubing, exactly as the rulebook defines a Frame Member
(F.1.2: "a minimum representative single piece of uncut, continuous tubing").
Its centreline is a chain of straight and circular-arc segments. A tube built
from several welded pieces is several members.
-/

namespace Fsae

/-- The job a tube does. Each role corresponds to one row of rule F.3.2.1
(see `Role.f321Row`), plus the F.3.3 `nonStructural` case. -/
inductive Role where
  | frontBulkhead | frontBulkheadSupport | frontBulkheadDiagonal
  | frontHoop | frontHoopBrace
  | sideImpactUpper | sideImpactLower | sideImpactDiagonal
  | mainHoop | mainHoopBrace | mainHoopBraceSupport
  | headRestraintProtection
  | shoulderHarnessBar | shoulderHarnessBarBrace
  | harnessAttachment | seatProtection
  | componentProtection | structural | nonStructural
  deriving DecidableEq, Repr, Inhabited

inductive Material where
  | steel | aluminum
  deriving DecidableEq, Repr, Inhabited

inductive Shape where
  | round | square
  deriving DecidableEq, Repr, Inhabited

/-- Tube cross-section. `od` is the outside diameter (round) or outside width
(square). Millimetres. -/
structure Section where
  shape : Shape
  od : Rat
  wall : Rat
  deriving DecidableEq, Repr, Inhabited

/-- One piece of a member's centreline. Node references are indices into
`Design.nodes`. An arc is the unique circular arc that starts at `start`,
passes through `via`, and ends at `stop`. -/
inductive Segment where
  | line (start stop : Nat)
  | arc (start : Nat) (via : Vec3) (stop : Nat)
  deriving DecidableEq, Repr, Inhabited

def Segment.start : Segment → Nat
  | .line a _ => a
  | .arc a _ _ => a

def Segment.stop : Segment → Nat
  | .line _ b => b
  | .arc _ _ b => b

structure Member where
  id : String
  role : Role
  material : Material
  profile : Section
  segments : List Segment
  /-- CAD entity identifiers (Fusion entity tokens) the member came from,
  so a failing rule can be traced back to the model. Not checked. -/
  sourceIds : List String
  deriving DecidableEq, Repr, Inhabited

structure Node where
  id : String
  pos : Vec3
  deriving DecidableEq, Repr, Inhabited

inductive WheelPosition where
  | FL | FR | RL | RR
  deriving DecidableEq, Repr, Inhabited

/-- A tyre, modelled as its outer circle in the wheel's centre plane. -/
structure Wheel where
  position : WheelPosition
  center : Vec3
  /-- Axle direction (normal of the wheel's centre plane). Need not be unit length. -/
  axis : Vec3
  radius : Rat
  width : Rat
  deriving DecidableEq, Repr, Inhabited

/-- The steering wheel, modelled as the circle swept by the outer edge of the
rim. Because it is the swept outline, it covers every angular position. -/
structure SteeringWheel where
  center : Vec3
  /-- Normal of the wheel plane (along the steering column). Need not be unit length. -/
  normal : Vec3
  outerRadius : Rat
  deriving DecidableEq, Repr, Inhabited

/-- The F.5.6.5 driver template (95th percentile male), as placed in the car per
F.5.6.6: the centres of its hip, shoulder and head circles. The template is
two-dimensional and sits in a side-view plane (y = const). Its circle sizes
(200, 200 and 300 mm diameter) are fixed by the rule, so only the centres are
recorded. Millimetres. -/
structure DriverTemplate where
  hip : Vec3
  shoulder : Vec3
  head : Vec3
  deriving DecidableEq, Repr, Inhabited

inductive Powertrain where
  | IC | EV
  deriving DecidableEq, Repr, Inhabited

inductive Construction where
  | tubeFrame
  deriving DecidableEq, Repr, Inhabited

structure Vehicle where
  powertrain : Powertrain
  construction : Construction
  deriving DecidableEq, Repr, Inhabited

inductive CertUnit where
  | mm | deg | N | kN | g | J | kg | MPa | GPa | s | percent
  deriving DecidableEq, Repr, Inhabited

/-- Evidence from outside CAD (FEA, physical test, supplier data) for a rule
that geometry alone cannot settle. Lean checks the number against the rule's
limit; it does not reproduce the analysis. -/
structure Certificate where
  rule : String
  quantity : String
  value : Rat
  unit : CertUnit
  subject : Option String
  source : String
  deriving DecidableEq, Repr, Inhabited

structure Source where
  tool : String
  document : String
  exporter : String
  exportedAt : String
  deriving DecidableEq, Repr, Inhabited

/-! ## Car layout parts

A car layout (`layout.json`, parsed by `Fsae/Layout.lean`) places components
as axis-aligned boxes and points before the frame exists. Rules read only the
`role` and the typed fields below, never a part's name. -/

inductive PartRole where
  | antiIntrusionPlate | impactAttenuator | pedalBox
  /-- A non-crushable item near the pedals (F.8.6.3.c): master cylinder, reservoir, battery. -/
  | nonCrushable
  /-- The driver's seat (T.1.5.1). -/
  | seat
  /-- A low voltage battery or onboard power supply (T.9.2.1). -/
  | lowVoltageBattery
  /-- A vehicle control's envelope over every operational position (T.1.4.4). -/
  | control
  /-- Part of the engine air system: throttle, air box, plenum, restrictor (IC.1.2). -/
  | airIntake
  /-- Part of the fuel control, delivery or storage system (IC.1.2). -/
  | fuelSystem
  /-- A firewall panel separating the driver from hazardous systems (T.1.8). -/
  | firewall
  /-- The final drivetrain scatter shield (T.5.2). -/
  | chainGuard
  /-- The head restraint padding (T.2.8). -/
  | headRestraint
  /-- The engine block envelope, for firewall line-of-sight (T.1.8). -/
  | engine
  /-- A liquid cooling system component, for firewall line-of-sight (T.1.8). -/
  | coolant
  /-- A brake master cylinder or brake fluid reservoir (T.3.1); also non-crushable (F.8.6.3.c). -/
  | brakeMasterCylinder | brakeReservoir
  /-- Bodywork, nose cone or side pod (F.8.6.1, T.7). -/
  | bodywork
  /-- An Aerodynamic Device (T.7.1.1, T.7.2.2): wing, undertray, splitter, endplate, vane. -/
  | aeroDevice
  /-- A catch can retaining fluid from a powertrain vent (T.5.6). -/
  | catchCan
  /-- Part of the exhaust system: header, collector or silencer (IC.7). -/
  | exhaust
  /-- The rear Jacking Point (VE.2.1): the envelope of its frame tube, used to find that tube. -/
  | jackingPoint
  /-- A Floor Closeout panel under the driver compartment (T.1.7). -/
  | floorCloseout
  /-- The steering column (T.1.1.4.a: may be removed for the T.1.1 template). -/
  | steeringColumn
  /-- The steering rack (V.3.2.6). -/
  | steeringRack
  | other
  deriving DecidableEq, Repr, Inhabited

inductive PartMaterial where
  | steel | aluminum | composite | other
  deriving DecidableEq, Repr, Inhabited

inductive PartConstruction where
  | solid | other
  deriving DecidableEq, Repr, Inhabited

inductive AttenuatorKind where
  | standardHoneycomb | standardFoam | custom
  deriving DecidableEq, Repr, Inhabited

/-- An axis-aligned box `min ≤ p ≤ max` (componentwise), mm. -/
inductive BrakeCircuit where
  | front | rear
  deriving DecidableEq, Repr, Inhabited

inductive FuelComponent where
  | tank | fillerNeck | sightTube | other
  deriving DecidableEq, Repr, Inhabited

/-- Which part of the exhaust system a box is (IC.7). -/
inductive ExhaustComponent where
  | header | collector | silencer | other
  deriving DecidableEq, Repr, Inhabited

/-- The system a catch can serves (T.5.6). -/
inductive CatchSystem where
  | coolant | engineOil | differential | gearbox | other
  deriving DecidableEq, Repr, Inhabited

/-- What part of the air intake system this is (IC.2.4, IC.3.1). -/
inductive IntakeComponent where
  | airFilter | throttleBody | carburetor | restrictor | compressor | intercooler | plenum | runner | other
  deriving DecidableEq, Repr, Inhabited

inductive FuelType where
  | gasoline | e85
  deriving DecidableEq, Repr, Inhabited

structure Part where
  name : String
  role : PartRole
  min : Vec3
  max : Vec3
  material : Option PartMaterial := none
  construction : Option PartConstruction := none
  kind : Option AttenuatorKind := none
  /-- For a pedal box: the box is the envelope of the pedals at full travel and
  every adjustment position (F.8.6.3). -/
  coversFullTravel : Bool := false
  /-- Brake circuit of a master cylinder or reservoir (T.3.1.3–4). -/
  circuit : Option BrakeCircuit := none
  /-- What part of the fuel system this is (F.9, IC.5). -/
  fuelComponent : Option FuelComponent := none
  /-- Inner diameter of a filler neck (IC.5.4.1), mm. -/
  innerDiameterMm : Option Rat := none
  /-- Filler neck axis from vertical (IC.5.4.2.a), degrees; absent means vertical. -/
  axisFromVerticalDeg : Option Rat := none
  /-- A clear filler neck that also serves as the sight tube (IC.5.4.4). -/
  clear : Bool := false
  /-- What part of the air intake system this is. -/
  intakeComponent : Option IntakeComponent := none
  /-- Position along the intake airflow: larger is further downstream (nearer the engine). -/
  flowOrder : Option Rat := none
  /-- The fuel the restrictor is sized for (IC.2.4.3). -/
  fuel : Option FuelType := none
  /-- Bodywork: the smallest radius of its forward facing edges (T.7.2.4), mm. -/
  forwardEdgeRadiusMm : Option Rat := none
  /-- Catch can: the system it serves, its capacity and that system's fluid (litres), and its vent hose
  (T.5.6). -/
  catchSystem : Option CatchSystem := none
  capacityL : Option Rat := none
  systemFluidL : Option Rat := none
  ventHoseInnerDiameterMm : Option Rat := none
  ventHoseOutletZ : Option Rat := none
  /-- Exhaust: which part of the system (IC.7). -/
  exhaustComponent : Option ExhaustComponent := none
  deriving DecidableEq, Repr, Inhabited

inductive PointRole where
  | brakeLight | primaryMasterSwitch
  /-- A vehicle control drawn as a point, e.g. the Cockpit Main Switch (T.1.4.4). -/
  | control
  /-- Harness anchors (T.2): where each belt is mounted. -/
  | lapBeltAnchor | shoulderBeltAnchor | antiSubmarineBeltAnchor
  /-- Where the anti-submarine belts leave the driver (T.2.7.2). -/
  | groin
  /-- An Exhaust Outlet (IC.7.2.2). -/
  | exhaustOutlet
  /-- A point on the steering wheel (T.1.1.4.a, T.1.2.3.b: the wheel may be removed). -/
  | steeringWheel
  /-- Where the Brake Over Travel Switch and the Inertia Switch are mounted (T.3.3, T.9.4). -/
  | brakeOverTravelSwitch | inertiaSwitch
  /-- A drain hole (T.5.5.4): its centre at the exit, on the underside of the structure or pan. -/
  | drainHole
  | other
  deriving DecidableEq, Repr, Inhabited

structure NamedPoint where
  name : String
  role : PointRole
  at_ : Vec3
  /-- A drain hole's diameter (mm). -/
  diameterMm : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

structure Sprocket where
  center : Vec3
  radius : Rat
  deriving DecidableEq, Repr, Inhabited

structure ChainData where
  planeY : Rat
  widthMm : Rat
  drive : Sprocket
  driven : Sprocket
  deriving DecidableEq, Repr, Inhabited

structure WheelTravel where
  id : String
  bump : Rat
  droop : Rat
  /-- Steering axis: lower and upper ball joint centres at static ride height (front corners). -/
  kingpinLower : Option Vec3 := none
  kingpinUpper : Option Vec3 := none
  /-- Steering stop angles (degrees) about the steering axis; left turns the wheel's front toward +y. -/
  maxLeftDeg : Option Rat := none
  maxRightDeg : Option Rat := none
  /-- Declared steering free play at the steering wheel (degrees, V.3.2.5). -/
  freePlayDeg : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

/-! ## Low voltage circuit (`fsae-lv-circuit`)

Nets are named. Grounds are not drawn: every load returns to chassis ground. -/

inductive SourceKind where
  | battery | alternator
  deriving DecidableEq, Repr, Inhabited

structure CSource where
  id : String
  kind : SourceKind
  positive : String
  deriving DecidableEq, Repr, Inhabited

inductive SwitchKind where
  | primaryMasterSwitch | cockpitMainSwitch | brakeOverTravelSwitch | inertiaSwitch | bspd | pushButton | other
  deriving DecidableEq, Repr, Inhabited

inductive SwitchType where
  | pushPull | pushRotate | flip | rotary | other
  deriving DecidableEq, Repr, Inhabited

structure CSwitch where
  id : String
  kind : SwitchKind
  /-- Actuation "direct": the switch's own contacts carry the circuit (not a relay or logic). -/
  direct : Bool
  normallyClosed : Bool
  contacts : List (String × String)
  type : Option SwitchType := none
  diameterMm : Option Rat := none
  latching : Option Bool := none
  driverResettable : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

structure CFuse where
  id : String
  ratingA : Rat
  a : String
  b : String
  deriving DecidableEq, Repr, Inhabited

inductive RelayKind where
  | relay | solenoid
  deriving DecidableEq, Repr, Inhabited

structure CRelay where
  id : String
  kind : RelayKind
  coil : String
  contacts : List (String × String)
  deriving DecidableEq, Repr, Inhabited

structure CController where
  id : String
  supply : String
  outputs : List String
  deriving DecidableEq, Repr, Inhabited

inductive LoadKind where
  | fuelPump | ignition | injectors | starter | brakeLight | electronicThrottle | other
  deriving DecidableEq, Repr, Inhabited

structure CLoad where
  id : String
  kind : LoadKind
  supply : String
  switchedBy : Option String := none
  deriving DecidableEq, Repr, Inhabited

structure Circuit where
  sources : List CSource
  switches : List CSwitch
  fuses : List CFuse
  relays : List CRelay
  controllers : List CController
  loads : List CLoad
  deriving DecidableEq, Repr, Inhabited

structure Design where
  source : Source
  vehicle : Vehicle
  nodes : List Node
  members : List Member
  steeringWheel : Option SteeringWheel
  wheels : List Wheel
  certificates : List Certificate
  driverTemplate : Option DriverTemplate := none
  /-- Layout components (empty for a frame design.json). -/
  parts : List Part := []
  /-- Layout points (empty for a frame design.json). -/
  points : List NamedPoint := []
  chain : Option ChainData := none
  wheelTravel : List WheelTravel := []
  /-- The low voltage circuit (`--circuit`). -/
  circuit : Option Circuit := none
  /-- Lines, fasteners and specifications (`systems.json`). -/
  systems : Option Systems := none
  deriving DecidableEq, Repr, Inhabited

namespace Design

/-- Position of node `i` (the origin if `i` is out of range; `WellFormed` rules that out). -/
def pos (d : Design) (i : Nat) : Vec3 :=
  match d.nodes[i]? with
  | some n => n.pos
  | none => Vec3.zero

/-- Node id for messages. -/
def nodeName (d : Design) (i : Nat) : String :=
  match d.nodes[i]? with
  | some n => n.id
  | none => s!"#<bad node index {i}>"

end Design

/-! ## String forms used in `design.json`

Each enum has `toString`/`ofString?` and a proof that they round-trip, so the
parser and the canonical printer cannot disagree. -/

def Role.all : List Role :=
  [.frontBulkhead, .frontBulkheadSupport, .frontBulkheadDiagonal, .frontHoop, .frontHoopBrace,
   .sideImpactUpper, .sideImpactLower, .sideImpactDiagonal, .mainHoop, .mainHoopBrace,
   .mainHoopBraceSupport, .headRestraintProtection, .shoulderHarnessBar,
   .shoulderHarnessBarBrace, .harnessAttachment, .seatProtection, .componentProtection,
   .structural, .nonStructural]

def Role.toString : Role → String
  | .frontBulkhead => "frontBulkhead"
  | .frontBulkheadSupport => "frontBulkheadSupport"
  | .frontBulkheadDiagonal => "frontBulkheadDiagonal"
  | .frontHoop => "frontHoop"
  | .frontHoopBrace => "frontHoopBrace"
  | .sideImpactUpper => "sideImpactUpper"
  | .sideImpactLower => "sideImpactLower"
  | .sideImpactDiagonal => "sideImpactDiagonal"
  | .mainHoop => "mainHoop"
  | .mainHoopBrace => "mainHoopBrace"
  | .mainHoopBraceSupport => "mainHoopBraceSupport"
  | .headRestraintProtection => "headRestraintProtection"
  | .shoulderHarnessBar => "shoulderHarnessBar"
  | .shoulderHarnessBarBrace => "shoulderHarnessBarBrace"
  | .harnessAttachment => "harnessAttachment"
  | .seatProtection => "seatProtection"
  | .componentProtection => "componentProtection"
  | .structural => "structural"
  | .nonStructural => "nonStructural"

def Role.ofString? (s : String) : Option Role := Role.all.find? (·.toString == s)

/-- The F.3.2.1 table row that sets this role's minimum steel size.
`f` (Bent Upper Side Impact Member) is not a role: it applies to a
`sideImpactUpper` member that has a bend, which is a geometric fact. -/
def Role.f321Row : Role → Option Char
  | .frontBulkhead => some 'a'
  | .frontBulkheadSupport => some 'b'
  | .frontBulkheadDiagonal => some 'b'   -- F.8.4.3.a: "meets F.3.2.1.b"
  | .frontHoop => some 'c'
  | .frontHoopBrace => some 'd'
  | .sideImpactUpper => some 'e'
  | .sideImpactLower => some 'e'
  | .sideImpactDiagonal => some 'e'
  | .mainHoop => some 'g'
  | .mainHoopBrace => some 'h'
  | .headRestraintProtection => some 'h' -- F.5.10.1.b
  | .mainHoopBraceSupport => some 'i'
  | .harnessAttachment => some 'j'
  | .shoulderHarnessBar => some 'k'
  | .shoulderHarnessBarBrace => some 'l'
  | .seatProtection => some 'e'          -- T.1.5.1.b
  | .componentProtection => some 'n'
  | .structural => some 'o'
  | .nonStructural => none               -- F.3.3

def Material.toString : Material → String
  | .steel => "steel"
  | .aluminum => "aluminum"

def Material.ofString? : String → Option Material
  | "steel" => some .steel
  | "aluminum" => some .aluminum
  | _ => none

def Shape.toString : Shape → String
  | .round => "round"
  | .square => "square"

def Shape.ofString? : String → Option Shape
  | "round" => some .round
  | "square" => some .square
  | _ => none

def WheelPosition.toString : WheelPosition → String
  | .FL => "FL" | .FR => "FR" | .RL => "RL" | .RR => "RR"

def WheelPosition.ofString? : String → Option WheelPosition
  | "FL" => some .FL | "FR" => some .FR | "RL" => some .RL | "RR" => some .RR
  | _ => none

def Powertrain.toString : Powertrain → String
  | .IC => "IC" | .EV => "EV"

def Powertrain.ofString? : String → Option Powertrain
  | "IC" => some .IC | "EV" => some .EV
  | _ => none

def Construction.toString : Construction → String
  | .tubeFrame => "tubeFrame"

def Construction.ofString? : String → Option Construction
  | "tubeFrame" => some .tubeFrame
  | _ => none

def CertUnit.toString : CertUnit → String
  | .mm => "mm" | .deg => "deg" | .N => "N" | .kN => "kN" | .g => "g" | .J => "J"
  | .kg => "kg" | .MPa => "MPa" | .GPa => "GPa" | .s => "s" | .percent => "%"

def CertUnit.ofString? : String → Option CertUnit
  | "mm" => some .mm | "deg" => some .deg | "N" => some .N | "kN" => some .kN
  | "g" => some .g | "J" => some .J | "kg" => some .kg | "MPa" => some .MPa
  | "GPa" => some .GPa | "s" => some .s | "%" => some .percent
  | _ => none

theorem Role.ofString?_toString (r : Role) : Role.ofString? r.toString = some r := by
  cases r <;> rfl
theorem Material.ofString?_toString (m : Material) : Material.ofString? m.toString = some m := by
  cases m <;> rfl
theorem Shape.ofString?_toString (s : Shape) : Shape.ofString? s.toString = some s := by
  cases s <;> rfl
theorem WheelPosition.ofString?_toString (p : WheelPosition) :
    WheelPosition.ofString? p.toString = some p := by
  cases p <;> rfl
theorem Powertrain.ofString?_toString (p : Powertrain) :
    Powertrain.ofString? p.toString = some p := by
  cases p <;> rfl
theorem Construction.ofString?_toString (c : Construction) :
    Construction.ofString? c.toString = some c := by
  cases c <;> rfl
theorem CertUnit.ofString?_toString (u : CertUnit) : CertUnit.ofString? u.toString = some u := by
  cases u <;> rfl

/-- Every role is listed in `Role.all` (so `ofString?` can reach it). -/
theorem Role.mem_all (r : Role) : r ∈ Role.all := by
  cases r <;> simp [Role.all]

end Fsae
