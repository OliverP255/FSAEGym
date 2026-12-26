import Fsae.Vec3

/-!
# Car systems (`systems.json`, format `fsae-car-systems` v1)

What boxes cannot hold. A line is a centreline of straight runs between the points of `path`, with an
outer diameter. Rules read the typed fields, never an `id` or a free text field.
-/

namespace Fsae

inductive LineSystem where
  | brakeFront | brakeRear | fuelSupply | fuelReturn | fuelVent | coolant | coolantVent | oilVent
  | throttleCable | clutchCable | wiring
  deriving DecidableEq, Repr, Inhabited

inductive LineConstruction where
  | steelTube | stainlessBraidedPtfe | metalBraidedHose | reinforcedRubberHose | rubberHose | plasticTube
  | steelBowdenCable | sheathedCopperCable | other
  deriving DecidableEq, Repr, Inhabited

/-- `beadedTube` is an annular bulb (IC.5.7.4.a). -/
inductive LineFittings where
  | threaded | barbed | beadedTube | connector | other
  deriving DecidableEq, Repr, Inhabited

/-- `fuelLine`: a full 360° wrap, a nut and bolt, and rolled edges (IC.5.7.4.b). -/
inductive LineClamps where
  | fuelLine | constantTension | wormGear | other
  deriving DecidableEq, Repr, Inhabited

/-- Where a line passes a firewall box, by the box's name. -/
structure Grommet where
  firewall : String
  at_ : Vec3
  deriving DecidableEq, Repr, Inhabited

structure SystemLine where
  id : String
  system : LineSystem
  odMm : Rat
  idMm : Rat
  construction : LineConstruction
  fittings : Option LineFittings := none
  clamps : Option LineClamps := none
  abrasionProtected : Option Bool := none
  path : List Vec3
  grommets : List Grommet := []
  checkValve : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

/-- What a fastener or bracket holds. -/
inductive PartUse where
  | suspension | steering | brake | brakePedal | lapBelt | shoulderBelt | antiSubmarineBelt | harnessBracket | seat
  | headRestraint | fuelRail | intake | scatterShield | engineMount | drivetrain | primaryStructure
  | impactAttenuator | other
  deriving DecidableEq, Repr, Inhabited

inductive GradeStandard where
  | metricClass | SAE | AN | MS | other
  deriving DecidableEq, Repr, Inhabited

/-- `socketCap`: cap head with a hexagonal recess. -/
inductive FastenerHead where
  | hex | socketCap | buttonHead | flatHead | torx | other
  deriving DecidableEq, Repr, Inhabited

inductive FastenerLocking where
  | safetyWire | cotterPin | prevailingTorqueNut | nylonLockNut | allMetalLockNut
  | lockWasher | nylonPatchBolt | threadLocker | none | other
  deriving DecidableEq, Repr, Inhabited

/-- One group of equal fasteners. -/
structure Fastener where
  id : String
  use : PartUse
  count : Rat
  diameterMm : Rat
  standard : GradeStandard
  grade : String
  head : FastenerHead
  countersunk : Option Bool := none
  locking : FastenerLocking
  lockingVisible : Option Bool := none
  maxTemperatureC : Option Rat := none
  /-- Full threads projecting beyond the nut. -/
  threadsBeyondNut : Option Rat := none
  /-- The belt manufacturer's bolt diameter (T.2.5.8, T.2.6.4, T.2.7.5). -/
  manufacturerDiameterMm : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

inductive ShearKind where
  | single | double
  deriving DecidableEq, Repr, Inhabited

inductive BracketAttachment where
  | welded | bolted | other
  deriving DecidableEq, Repr, Inhabited

/-- One group of equal brackets, each of `plates` equal plates with one hole. -/
structure Bracket where
  id : String
  use : PartUse
  belts : Option Rat := none
  shear : ShearKind
  plates : Rat
  thicknessMm : Rat
  holeMm : Rat
  /-- From the hole's centre to the nearest free edge. -/
  edgeDistanceMm : Rat
  widthMm : Rat
  /-- Length of the plate's base on the tube. -/
  baseMm : Rat
  yieldMPa : Option Rat := none
  ultimateMPa : Option Rat := none
  attachment : BracketAttachment
  weldedBothSides : Option Bool := none
  /-- Bolts from the bracket to the chassis, when bolted. -/
  boltCount : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

inductive JointKind where
  | rodEnd | sphericalBearing | clevis | welded | other
  deriving DecidableEq, Repr, Inhabited

inductive JointMounting where
  | doubleShear | singleShear | other
  deriving DecidableEq, Repr, Inhabited

structure LinkEnd where
  joint : JointKind
  mounting : JointMounting
  jamNut : Option Bool := none
  /-- Outer diameter of the bolt head or washer that captures the bearing. -/
  captureOdMm : Option Rat := none
  /-- Inner diameter of the bearing's housing. -/
  housingIdMm : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

structure SystemLink where
  id : String
  use : PartUse
  a : Vec3
  b : Vec3
  ends : List LinkEnd
  deriving DecidableEq, Repr, Inhabited

inductive BeltAttachment where
  | boltToTab | boltThroughInsert | clipToEye | wrapAroundBar | wrapAroundTube | other
  deriving DecidableEq, Repr, Inhabited

structure Systems where
  lines : List SystemLine := []
  fasteners : List Fastener := []
  brackets : List Bracket := []
  links : List SystemLink := []
  lapAttachment : Option BeltAttachment := none
  shoulderAttachment : Option BeltAttachment := none
  antiSubmarineAttachment : Option BeltAttachment := none
  /-- Bolted joints in the Primary Structure. -/
  boltedPrimaryJoints : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

end Fsae
