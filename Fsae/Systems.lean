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

structure Systems where
  lines : List SystemLine
  deriving DecidableEq, Repr, Inhabited

end Fsae
