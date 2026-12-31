import Fsae.Vec3

/-!
# Car systems (`systems.json`, format `fsae-car-systems` v1)

What boxes cannot hold. A line is a centreline of straight runs between the points of `path`, with an
outer diameter. Rules read the typed fields, never an `id` or a free text field.
-/

namespace Fsae

inductive WheelPosition where
  | FL | FR | RL | RR
  deriving DecidableEq, Repr, Inhabited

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

/-- One hydraulic circuit. `reservoir` and `masterCylinder` name boxes of the layout. -/
structure HydraulicCircuit where
  id : String
  wheels : List WheelPosition
  reservoir : String
  masterCylinder : String
  boreMm : Rat
  /-- Share of the pushrod force that the balance bar gives this circuit. -/
  balanceShare : Rat
  deriving DecidableEq, Repr, Inhabited

inductive BrakeControl where
  | singlePedal | other
  deriving DecidableEq, Repr, Inhabited

inductive PedalMaterial where
  | steel | aluminum | titanium | other
  deriving DecidableEq, Repr, Inhabited

inductive PedalConstruction where
  | fabricated | machined | cast | other
  deriving DecidableEq, Repr, Inhabited

/-- The pivot is at one end, the pad at the other, the pushrod between. -/
structure BrakePedal where
  material : PedalMaterial
  construction : PedalConstruction
  padToPivotMm : Rat
  pushrodToPivotMm : Rat
  driverForceN : Rat
  plates : Rat
  plateThicknessMm : Rat
  plateDepthMm : Rat
  yieldMPa : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

inductive LightColour where
  | red | black | other
  deriving DecidableEq, Repr, Inhabited

inductive LightShape where
  | rectangular | triangular | round | other
  deriving DecidableEq, Repr, Inhabited

structure BrakeLight where
  colour : LightColour
  background : LightColour
  shape : LightShape
  shiningAreaCm2 : Rat
  widthMm : Rat
  heightMm : Rat
  ledSpacingMm : Option Rat := none
  diffuser : Option Bool := none
  ledRows : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

structure BrakeSpec where
  operatedBy : BrakeControl
  byWire : Option Bool := none
  circuits : List HydraulicCircuit
  pistonDiameterMm : Rat
  pistonsPerPad : Rat
  padsPerCaliper : Rat
  padFriction : Rat
  effectiveRadiusMm : Rat
  tyreRadiusMm : Rat
  tyreFriction : Rat
  massKg : Rat
  cgHeightMm : Rat
  rearWeightFraction : Rat
  wheelbaseMm : Rat
  pedal : BrakePedal
  lineBurstMPa : Rat
  hoseBurstMPa : Rat
  light : Option BrakeLight := none
  deriving DecidableEq, Repr, Inhabited

/-! ## Driver equipment, steering, suspension and wheels

Every field is optional: a missing one leaves its rule undetermined. -/

inductive HarnessStandard where
  | sfi16_1 | sfi16_5 | fia8853_2016 | other
  deriving DecidableEq, Repr, Inhabited
inductive BeltAdjuster where
  | tiltLock | other
  deriving DecidableEq, Repr, Inhabited
inductive ShoulderType where
  | separateStraps | hType | yType | other
  deriving DecidableEq, Repr, Inhabited

structure HarnessSpec where
  points : Option Rat := none
  standard : Option HarnessStandard := none
  labelled : Option Bool := none
  expiryYear : Option Rat := none
  modified : Option Bool := none
  lapAdjuster : Option BeltAdjuster := none
  antiSubmarineAdjuster : Option BeltAdjuster := none
  antiSubmarineSets : Option Rat := none
  shoulderType : Option ShoulderType := none
  lapPivotsFreely : Option Bool := none
  /-- The frame member the anti-submarine belts wrap around. -/
  antiSubmarineTube : Option String := none
  beltCanTouchGround : Option Bool := none
  touchesSeatOrStructure : Option Bool := none
  seatOpeningsRolled : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

inductive RestraintFoam where
  | sfi45_2 | conforCF45 | conforCF45M | other
  deriving DecidableEq, Repr, Inhabited

structure HeadRestraintSpec where
  foam : Option RestraintFoam := none
  nearVertical : Option Bool := none
  itemsAttached : Option Bool := none
  /-- The frame members that carry the Head Restraint. -/
  strutMembers : List String := []
  /-- Distance from the struts to the front face of the padding, mm. -/
  eccentricityMm : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

inductive SteeringActuation where
  | mechanical | other
  deriving DecidableEq, Repr, Inhabited
inductive RimShape where
  | nearRound | nearOval | other
  deriving DecidableEq, Repr, Inhabited

structure SteeringSpec where
  actuation : Option SteeringActuation := none
  electric : Option Bool := none
  rigidLinkage : Option Bool := none
  bondedJoints : Option Bool := none
  jointsVisible : Option Bool := none
  rearWheelSteering : Option Bool := none
  quickDisconnect : Option Bool := none
  gloves : Option Bool := none
  rimShape : Option RimShape := none
  concave : Option Bool := none
  continuous : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

/-- The springs of one axle. Masses are of the car with its driver. -/
structure AxleSpring where
  front : Bool
  rateNPerMm : Rat
  preloadMm : Rat
  /-- Damper travel per wheel travel. -/
  motionRatio : Rat
  axleMassKg : Rat
  unsprungPerCornerKg : Rat
  /-- Lowest and highest height of the roll centre above the ground, over the whole wheel travel. -/
  rollCentreMinMm : Option Rat := none
  rollCentreMaxMm : Option Rat := none
  /-- The anti-roll bar's force at a wheel for each mm the axle's two wheels are apart in travel; 0 without a bar. -/
  antiRollNPerMm : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

inductive Metal where
  | steel | aluminum | titanium | other
  deriving DecidableEq, Repr, Inhabited

structure WheelSpec where
  rimDiameterMm : Option Rat := none
  lugsPerWheel : Option Rat := none
  nutMaterial : Option Metal := none
  customLugBolts : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

/-- The wet set: declared as none, or with a tread depth. -/
inductive WetTyres where
  | noSet | set (treadDepthMm : Option Rat)
  deriving DecidableEq, Repr, Inhabited

structure TyreSpec where
  wet : Option WetTyres := none
  modified : Option Bool := none
  warmers : Option Bool := none
  enhancers : Option Bool := none
  pressureKPa : Option Rat := none
  pressureMinKPa : Option Rat := none
  pressureMaxKPa : Option Rat := none
  /-- Stiffness of one tyre, at the pressure and loads of the tilt test. -/
  verticalNPerMm : Option Rat := none
  lateralNPerMm : Option Rat := none
  /-- How far the centre of a tyre's load is downhill of the middle of its contact patch, least and most, at 60°. -/
  loadShiftMinMm : Option Rat := none
  loadShiftMaxMm : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

structure CockpitSpec where
  pedalReturns : Option Bool := none
  pedalStop : Option Bool := none
  mechanismCovered : Option Bool := none
  shieldsRemovable : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

inductive AttenuatorKind where
  | standardHoneycomb | standardFoam | custom
  deriving DecidableEq, Repr, Inhabited

/-! ## Powertrain, electrical system and firewall -/

inductive Fixing where
  | boltedBracket | welded | hoseClamp | tie | tape | safetyWire | other
  deriving DecidableEq, Repr, Inhabited
inductive Support where
  | rigid | isolated | none | other
  deriving DecidableEq, Repr, Inhabited
inductive ThrottleBody where
  | butterfly | barrel | other
  deriving DecidableEq, Repr, Inhabited
inductive Aspiration where
  | natural | forced
  deriving DecidableEq, Repr, Inhabited
inductive RailKind where
  | unmodifiedOem | metal | plastic | carbonFiber | rapidPrototyped | other
  deriving DecidableEq, Repr, Inhabited
inductive Coolant where
  | plainWater | other
  deriving DecidableEq, Repr, Inhabited
inductive Chemistry where
  | leadAcid | lithium | other
  deriving DecidableEq, Repr, Inhabited
inductive MasterType where
  | rotary | other
  deriving DecidableEq, Repr, Inhabited
inductive KeyAxis where
  | lateral | longitudinal | vertical | other
  deriving DecidableEq, Repr, Inhabited

structure IntakeSpec where
  returnSprings : Option Rat := none
  tpsAsSpring : Option Bool := none
  failsClosed : Option Bool := none
  body : Option ThrottleBody := none
  aspiration : Option Aspiration := none
  manifold : Option Fixing := none
  engineSupport : Option Support := none
  chassisSupport : Option Support := none
  restrictorFixed : Option Bool := none
  restrictorInBarrel : Option Bool := none
  breatherToIntake : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

structure FuelSpec where
  tankRigid : Option Bool := none
  variableCapacity : Option Bool := none
  carriesLoad : Option Bool := none
  fillable : Option Bool := none
  beadedEnds : Option Bool := none
  levelLineMm : Option Rat := none
  levelLinePermanent : Option Bool := none
  levelVisible : Option Bool := none
  canAccess : Option Bool := none
  pressureBar : Option Rat := none
  rail : Option RailKind := none
  railFixing : Option Fixing := none
  deriving DecidableEq, Repr, Inhabited

structure CoolingSpec where
  coolant : Option Coolant := none
  additives : Option Bool := none
  sealed_ : Option Bool := none
  canMaterial : Option Metal := none
  canFixing : Option Fixing := none
  deriving DecidableEq, Repr, Inhabited

structure ExhaustSpec where
  wrapped : Option Bool := none
  adjustable : Option Bool := none
  breather : Option Bool := none
  vacuum : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

structure ShieldSpec where
  material : Option Metal := none
  thicknessMm : Option Rat := none
  gapMm : Option Rat := none
  meshMm : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

structure ElectricalSpec where
  maximumV : Option Rat := none
  starter : Option Bool := none
  chemistry : Option Chemistry := none
  wetCell : Option Bool := none
  terminalInsulated : Option Bool := none
  dischargeA : Option Rat := none
  tripA : Option Rat := none
  inCompartment : Option Bool := none
  masterType : Option MasterType := none
  masterRigid : Option Bool := none
  masterAxis : Option KeyAxis := none
  onHorizontal : Option Bool := none
  onMarked : Option Bool := none
  offMarked : Option Bool := none
  masterSymbol : Option Bool := none
  cockpitSymbol : Option Bool := none
  cockpitUnobstructed : Option Bool := none
  inertiaResettable : Option Bool := none
  inertiaRigid : Option Bool := none
  inertiaRemovable : Option Bool := none
  /-- The deceleration at which the Inertia Switch trips, from and to (g). -/
  triggerG : Option (Rat × Rat) := none
  deriving DecidableEq, Repr, Inhabited

structure FirewallSpec where
  rigid : Option Bool := none
  nonflammable : Option Bool := none
  permeable : Option Bool := none
  jointsSealed : Option Bool := none
  overlapMm : Option Rat := none
  sealStressed : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

/-! ## Front structure, identification and equipment -/

inductive PlateFixing where
  | welded | bolted | bonded | laminated | other
  deriving DecidableEq, Repr, Inhabited

structure AttenuatorSpec where
  kind : Option AttenuatorKind := none
  fixing : Option PlateFixing := none
  bondAreaMm2 : Option Rat := none
  /-- The adhesive's reference shear strength, before the 50% reduction of F.5.5.3. -/
  adhesiveMPa : Option Rat := none
  plateFixing : Option PlateFixing := none
  weldLengthMm : Option Rat := none
  weldGapMm : Option Rat := none
  objectsForward : Option (List String) := none
  deriving DecidableEq, Repr, Inhabited

structure FrameSpec where
  openEndsCapped : Option Bool := none
  /-- Holes of 4 mm or more in regulated tubing. -/
  holes : Option (List String) := none
  externalItems : Option (List String) := none
  deriving DecidableEq, Repr, Inhabited

structure IdentitySpec where
  places : Option (List String) := none
  heightMm : Option Rat := none
  strokeMm : Option Rat := none
  spacingMm : Option Rat := none
  font : Option String := none
  colour : Option String := none
  background : Option String := none
  shape : Option String := none
  marginMm : Option Rat := none
  extraCharacters : Option Bool := none
  obscured : Option Bool := none
  nameHeightMm : Option Rat := none
  nameSides : Option (List String) := none
  nameContrast : Option Bool := none
  logo : Option (List String) := none
  stickerWidthMm : Option Rat := none
  stickerHeightMm : Option Rat := none
  jackColour : Option String := none
  deriving DecidableEq, Repr, Inhabited

structure EquipmentSpec where
  pushRemovable : Option Bool := none
  pushPeople : Option Rat := none
  pushPulls : Option Bool := none
  pushStops : Option Bool := none
  extinguishers : Option Rat := none
  withPushBar : Option Rat := none
  inPaddock : Option Rat := none
  onVehicle : Option Bool := none
  capacityKg : Option Rat := none
  medium : Option String := none
  rating : Option String := none
  gauge : Option Bool := none
  cameraMounts : Option Rat := none
  helmetCamera : Option Bool := none
  helmet : Option String := none
  helmetClosed : Option Bool := none
  helmetVisor : Option Bool := none
  suit : Option String := none
  suitPieces : Option Rat := none
  suitLayers : Option Rat := none
  balaclava : Option String := none
  socks : Option String := none
  shoes : Option String := none
  leatherGloves : Option Bool := none
  armRestraints : Option String := none
  synthetics : Option Bool := none
  padding : Option String := none
  paddingMm : Option Rat := none
  deriving DecidableEq, Repr, Inhabited

/-- A mass and the position of its centre. -/
structure MassItem where
  name : String
  kg : Rat
  at_ : Vec3
  deriving DecidableEq, Repr, Inhabited

structure MassSpec where
  /-- Percentile of the driver whose mass is in the items. -/
  driverAboard : Option String := none
  fuelFull : Option Bool := none
  items : List MassItem := []
  deriving DecidableEq, Repr, Inhabited

/-- How far below its drawn place the car can come over the track (V.1.4.3), beyond the wheel travel. -/
structure GroundSpec where
  /-- How much further any tyre flattens than at rest, at most, with its wheel at full bump. -/
  tyreFlattenMm : Option Rat := none
  /-- How far below its drawn place any part can come by flex, wear or build tolerance. -/
  flexMm : Option Rat := none
  /-- A skirt or other device that touches the track by design or as the car moves. -/
  touchingDevices : Option Bool := none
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
  brakes : Option BrakeSpec := none
  harness : HarnessSpec := {}
  headRestraint : HeadRestraintSpec := {}
  steering : SteeringSpec := {}
  springs : List AxleSpring := []
  mass : MassSpec := {}
  mountingPointsVisible : Option Bool := none
  coversRemovable : Option Bool := none
  wheelSpec : WheelSpec := {}
  tyres : TyreSpec := {}
  ground : GroundSpec := {}
  cockpit : CockpitSpec := {}
  intake : IntakeSpec := {}
  fuel : FuelSpec := {}
  cooling : CoolingSpec := {}
  exhaust : ExhaustSpec := {}
  shield : ShieldSpec := {}
  electrical : ElectricalSpec := {}
  firewall : FirewallSpec := {}
  attenuator : AttenuatorSpec := {}
  frameDetails : FrameSpec := {}
  identity : IdentitySpec := {}
  equipment : EquipmentSpec := {}
  deriving DecidableEq, Repr, Inhabited

end Fsae
