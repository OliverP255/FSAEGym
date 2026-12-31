# Car systems: `systems.json` and `systems-check`

`systems.json` holds what a box cannot: the route and specification of every line, hose, cable and wiring loom, and the car's fasteners, brackets, links, brakes, driver equipment, steering, springs, wheels, powertrain, electrical system, identification and safety equipment. `systems-check` reads it together with the layout and the frame.

```bash
lake exe systems-check reference_car/car-systems/systems.json \
  --layout reference_car/car-layout/layout.json \
  --frame reference_car/car-frame/design.json \
  --suspension reference_car/car-frame/suspension.json    # --json, --strict; --rules lists the readings
```

Exit codes: 0 no rule fails, 1 a rule fails, 2 a usage or file error, 3 a file was rejected (stderr says why). Top-level sections that no check reads yet are named on stderr.

`--parts parts.json` decides the rules on the real parts instead of the layout's boxes: [real-parts.md](real-parts.md).

## Format

`"format": "fsae-car-systems"`, `"formatVersion": 1`. Coordinates and lengths are in millimetres, in the layout's axes. Unknown keys in a line are rejected.

| `lines[]` key | |
|---|---|
| `id` | unique name |
| `system` | `brakeFront`, `brakeRear`, `fuelSupply`, `fuelReturn`, `fuelVent`, `coolant`, `coolantVent`, `oilVent`, `throttleCable`, `clutchCable`, `wiring` |
| `odMm`, `idMm` | outer and inner diameter, 0 < `idMm` < `odMm` |
| `construction` | `steelTube`, `stainlessBraidedPtfe`, `metalBraidedHose`, `reinforcedRubberHose`, `rubberHose`, `plasticTube`, `steelBowdenCable`, `sheathedCopperCable`, `other` |
| `path` | the centreline, at least two points, straight between them |
| `fittings` (optional) | `threaded`, `barbed`, `beadedTube`, `connector`, `other` |
| `clamps` (optional) | `fuelLine`, `constantTension`, `wormGear`, `other` |
| `abrasionProtected`, `checkValve` (optional) | true or false |
| `grommets` (optional) | `[{"firewall": name of the firewall or floorCloseout box, "at": [x, y, z]}]` |
| `securedToVehicle`, `exitsOutsideBodywork`, `basis`, `note` (optional) | accepted, not used by any check |

A declared yes/no that only restates its rule never passes the rule: the result stays "needs evidence". Declared false fails.

### Fasteners, brackets, links

Every row of `fasteners[]` is a group of equal fasteners and is taken as critical (T.8.1). Lengths are in millimetres.

| `fasteners[]` key | |
|---|---|
| `id`, `count`, `diameterMm` | name, number, nominal diameter |
| `use` | `suspension`, `steering`, `brake`, `brakePedal`, `lapBelt`, `shoulderBelt`, `antiSubmarineBelt`, `harnessBracket` (bracket to chassis), `seat`, `headRestraint`, `fuelRail`, `intake`, `scatterShield`, `engineMount`, `drivetrain`, `primaryStructure`, `impactAttenuator`, `other` |
| `gradeStandard`, `grade` | `metricClass` with `"8.8"`, `SAE` with `"5"`, `AN`, `MS`, `other` |
| `head` | `hex`, `socketCap`, `buttonHead`, `flatHead`, `torx`, `other` |
| `locking` | `safetyWire`, `cotterPin`, `prevailingTorqueNut`, `nylonLockNut`, `allMetalLockNut`, `lockWasher`, `nylonPatchBolt`, `threadLocker`, `none`, `other` |
| `countersunk`, `lockingVisible` (optional) | true or false |
| `maxTemperatureC`, `threadsBeyondNut` (optional) | a number or null |
| `manufacturerDiameterMm` (optional) | the belt maker's bolt diameter |

| `brackets[]` key | |
|---|---|
| `id`, `use` | name; a use from the list above |
| `platesPerBracket`, `thicknessMm`, `holeMm`, `widthMm` | equal plates, each with one hole |
| `edgeDistanceMm` | from the hole's **centre** to the nearest free edge. The rule's "e" is from the hole's edge: the check takes off half of `holeMm`. Below 1.5 times `holeMm`, F.5.4.3 fails for `primaryStructure`, belt, `harnessBracket`, `brakePedal`, `seat` and `headRestraint` brackets, leaves other uses undetermined, and does not look at `suspension` |
| `baseMm` | length of the plate's base on the tube |
| `shear` | `single` or `double` |
| `attachment` | `welded`, `bolted`, `other`; bolted brackets need `boltCount` |
| `beltsPerBracket`, `yieldWeldedMPa`, `ultimateWeldedMPa`, `weldedBothSides` (optional) | read for harness brackets |

`links[]` are read for `id`, `system` (a use), `from`, `to` and `ends[]`: `joint` (`rodEnd`, `sphericalBearing`, `clevis`, `welded`, `other`), `mounting` (`doubleShear`, `singleShear`, `other`), `jamNut`, `captureOdMm`, `housingIdMm`. `harness` holds `lapAttachment`, `shoulderAttachment` and `antiSubmarineAttachment` (`boltToTab`, `boltThroughInsert`, `clipToEye`, `wrapAroundBar`, `wrapAroundTube`, `other`); of `frameDetails`, `boltedPrimaryJoints` (a number) is read.

### Brakes

`brakes` is one object. Every number must be positive, and the `balanceShare` values may add up to at most 1.

| key | |
|---|---|
| `operatedBy`, `brakeByWire` | `singlePedal` or `other`; true or false |
| `circuits[]` | `id`, `wheels` (`FL`, `FR`, `RL`, `RR`), `reservoir` and `masterCylinder` (names of layout boxes with roles `brakeReservoir` and `brakeMasterCylinder`), `masterCylinderBoreMm`, `balanceShare` (this circuit's part of the pushrod force) |
| `caliper` | `pistonDiameterMm`, `pistonsPerPad`, `padsPerCaliper`, `padFriction` |
| `rotor`, `tyre` | `effectiveRadiusMm`; `radiusMm`, `frictionCoefficient` |
| `car` | `massKg` with the driver, `cgHeightMm`, `rearWeightFraction`, `wheelbaseMm` |
| `pedal` | `material` (`steel`, `aluminum`, `titanium`, `other`), `construction` (`fabricated`, `machined`, `cast`, `other`), `padToPivotMm`, `pushrodToPivotMm`, `driverForceN`, `plates`, `plateThicknessMm`, `plateDepthMm`, `yieldMPa` (optional) |
| `lineBurstMPa`, `hoseBurstMPa` | burst pressures |
| `light` (optional) | `colour`, `background` (`red`, `black`, `other`), `shape` (`rectangular`, `triangular`, `round`, `other`), `shiningAreaCm2`, `widthMm`, `heightMm`, `ledSpacingMm`, `diffuser`, `ledRows` |

T.3.1.2.c is recomputed from these. With all four tyres at the friction limit μ, the front axle carries the static load plus μ h / L of the weight; a wheel locks when its caliper torque reaches μ × its load × the tyre's radius. `lockLoad_sum` in `FsaeProofs/Rules/BrakeSystem.lean` proves that the four loads add up to the weight.

### Driver equipment, steering, suspension, wheels

Every key is optional; a missing one leaves its rule undetermined. Other keys in these sections are accepted and not read.

| section | keys read |
|---|---|
| `harness` | `points`, `specification` (`SFI 16.1`, `SFI 16.5`, `FIA 8853/2016`, `other`), `labelled`, `expiryYear`, `modified`, `lapAdjuster` and `antiSubmarineAdjuster` (`tiltLock`, `other`), `antiSubmarineSets`, `shoulderType` (`separateStraps`, `hType`, `yType`, `other`), `lapPivotsFreely`, `antiSubmarineTube` (a frame member's id), `antiSubmarineBeltCanTouchGround`, `touchesSeatOrStructure`, `seatOpeningsRolled` |
| `headRestraint` | `foam` (`CONFOR CF45`, `CONFOR CF45M`, `SFI 45.2`, `other`), `nearVertical`, `itemsAttached`, `lateralLoadEccentricityMm`, `struts.members` (frame members' ids; their length and size come from the frame) |
| `steering` | `actuation` (`mechanical`, `other`), `electricallyOperated`, `rigidLinkage`, `bondedJoints`, `jointsVisible`, `rearWheelSteering`, `wheel`: `quickDisconnect`, `operableWithGloves`, `perimeter` (`nearRound`, `nearOval`, `other`), `concaveSections`, `continuousPerimeter` |
| `suspension` | `mountingPointsVisible`, `coversRemovable`, `springs[]`, one per axle: `axle` (`front`, `rear`), `springRateNPerMm`, `preloadMm`, `motionRatio` (damper travel per wheel travel), `axleMassWithDriverKg`, `unsprungPerCornerKg`, `rollCentreMinMm` and `rollCentreMaxMm` (the lowest and highest height of the axle's roll centre above the ground over the whole travel), and `antiRollNPerMm` (the anti-roll bar's force at a wheel for each mm the two wheels are apart in travel; 0 without a bar). A `sagMm` is ignored: the check works it out |
| `wheels` | `rimDiameterMm`, `lugsPerWheel`, `lugNutMaterial` (`steel`, `aluminum`, `titanium`, `other`), `customLugBolts` |
| `tyres` | `wet` (`null` for no wet set, or `{"treadDepthMm": …}`), `dry.modified`, `warmers`, `tractionEnhancers`, `pressureKPa`, `pressureMinKPa`, `pressureMaxKPa` (the maker's range), `verticalStiffnessNPerMm` and `lateralStiffnessNPerMm` (of one tyre, at the pressure and loads of the tilt test), `loadShiftMinMm` and `loadShiftMaxMm` (how far, at 60°, the centre of a tyre's load is downhill of the middle of its contact patch, at least and at most) |
| `groundClearance` | `tyreFlattenMm` (how much further any tyre flattens than at rest, at most, with its wheel at full bump), `flexMm` (how far below its drawn place any part can come by flex, wear or build tolerance), `touchingDevices` (true if a skirt or other device touches the track) |
| `cockpit` | `accelerator`: `returnsToZero`, `positiveStop`, `jammableMechanismCovered`; `movingPartsShielded.shieldsRemovable` |

### Intake, fuel, cooling, exhaust, scatter shield, electrical system, firewall

A key that takes true or false and only repeats its rule can fail the rule; it never passes it. Attachments are `boltedBracket`, `boltedBracketToHead`, `welded`, `hoseClamp`, `plasticTie`, `tieWrap`, `tape`, `safetyWire` or `other`: a bolted bracket passes, `welded` and `other` are undetermined, the rest fail.

| section | keys read |
|---|---|
| `throttle` | `body` (`butterfly`, `single butterfly`, `barrel`, `other`), `returnSpringsAtBody`, `tpsUsedAsSpring`, `failsClosed` |
| `intake` | `aspiration` (`natural`, `turbocharged`, `supercharged`), `manifoldAttachment`, `supportToEngine` and `supportToChassis` (`rigid`, `isolated`, `none`, `other`), `restrictorFixed`, `restrictorInBarrelThrottle`, `breatherRoutedToIntake` |
| `fuel` | `tank`: `rigid`, `variableCapacity`, `carriesStructuralLoad`, `fillableWithoutMoving`; `filler`: `beadedEnds`, `levelLineBelowTopMm`, `levelLinePermanent`, `visibleWithoutRemovingParts`, `directCanAccess`; `injection`: `pressureBar`, `rail` (`unmodified OEM`, `metal`, `plastic`, `carbonFiber`, `rapidPrototyped`, `other`), `railAttachment` |
| `cooling` | `coolant` (`plainWater`, `other`), `additives`, `sealed`, `catchCanMaterial` (`steel`, `aluminum`, `titanium`, `other`), `catchCanRetention` |
| `exhaust` | `wrapped`, `adjustable`, `breatherConnected`, `vacuumDeviceConnected` |
| `chainGuard` | `material`, `thicknessMm`, `maxGapMm`, `fingerGuardMeshOpeningMm` |
| `electrical` | `maximumVoltageV`, `onboardStarter`; `battery`: `chemistry` (`leadAcid`, `lithium`, `other`), `wetCell`, `positiveTerminalInsulated`, `maximumDischargeA`, `overcurrentTripA`, `inDriverCompartment`; `masterSwitch`: `type` (`rotary`, `other`), `axis` (`lateral`, `longitudinal`, `vertical`, `other`), `rigidlyMounted`, `onHorizontal`, `onMarked`, `offMarked`, `symbolAdjacent`; `cockpitSwitch`: `symbolAdjacent`, `unobstructed`; `inertiaSwitch`: `resettable`, `rigidlyAttached`, `removableForTest`, `triggerG` (`[from, to]`) |
| `firewall` | `rigid`, `nonflammable`, `permeable`, `jointsSealed`, `panelOverlapMm`, `sealStressed` |

### Attenuator, frame details, identification, equipment

Standards and flame resistant materials are compared as text with the names the rule lists, for example `Snell SA2020`, `SFI 3.2A/5`, `Nomex`. Any other text is undetermined.

| section | keys read |
|---|---|
| `attenuator` | `type` (`standardHoneycomb`, `standardFoam`, `custom`), `attachment` and `plateAttachment` (`welded`, `bolted`, `bonded`, `laminated`, `other`), `bondAreaMm2`, `adhesiveReferenceMPa` (before the 50% reduction of F.5.5.3), `plateWeldLengthMm`, `plateWeldGapMm` (0 if continuous), `objectsForwardOfPlate` |
| `frameDetails` | `boltedPrimaryJoints`, `openTubeEndsCapped`, `holesAtLeast4mm`, `externalItemsOnMainHoopBraces` |
| `identification` | `number`: `places`, `heightMm`, `strokeMm`, `spacingMm`, `font`, `numberColour`, `backgroundColour`, `backgroundShape`, `marginMm`, `extraCharacters`, `obscured`; `schoolNameHeightMm`, `schoolNameSides`, `schoolNameHighContrast`, `saeLogo`, `inspectionStickerArea` (`widthMm`, `heightMm`) |
| `jackingPoint` | `colour` |
| `pushBar` | `removable`, `people`, `canPull`, `canStop` |
| `extinguishers` | `count`, `withPushBar`, `inPaddock`, `mountedOnVehicle`, `capacityKg`, `medium` (`dryChemical`, `dryPowder`, `AFFF`, `halon`), `rating`, `gauge` |
| `camera` | `mounts`, `helmetMounted` |
| `driverEquipment` | `helmet`: `standard`, `closedFace`, `integralVisor`; `suit`: `standard`, `pieces`, `layers`; `balaclava`, `socks`, `shoes`, `gloves.allLeather`, `armRestraints`, `syntheticUndergarments` |
| `rollBarPadding` | `specification`, `thicknessMm` |

F.8.5.3.b is calculated as `bondAreaMm2` × `adhesiveReferenceMPa` × 0.5, and the area may be no larger than the rear face of the layout's `impactAttenuator` box. F.8.7.1 also uses the layout: no box but the attenuator and bodywork may reach ahead of the Anti Intrusion Plate.

## Geometry

A line is every point within `odMm`/2 of its centreline. The distance from a straight run to a box is bounded exactly from below and above; a run the bounds do not settle is halved, up to six times, and stays undetermined after that. `FsaeProofs/Rules/Lines.lean` proves that a run is clear exactly when both halves are.

### Tilt test (V.1.3.1, IN.11.2.2)

| `massProperties` key | |
|---|---|
| `driverAboard` | `"95th"`: the items include the 95th percentile driver. Any other value leaves the check undetermined |
| `fuelFull` | true: the items include a full tank |
| `items` | `[{"name", "kg", "at": [x, y, z]}]`, every mass of the car as tested, wheels and other unsprung parts included; `basis` and `note` are optional. The ground is z = 0 |

The check also reads the wheel travel (`--suspension`), each axle's springs, roll centre and anti-roll bar, and the tyres' stiffness and load shift.

The check adds up the mass, finds the CG and works out where the car comes to rest on its springs and tyres at every tilt from 0 to 60°, to the left and to the right:

- The body leans on its springs, anti-roll bars and links, up to the droop and bump stops. A spring that has gone loose holds nothing.
- Each tyre squashes under its load and gives sideways under the side force.
- Each tyre's load acts at its contact patch, moved downhill by the load shift. The shift is none on level ground and the given value at 60°.

The verdict is one of these:

- **Yes** when, at every tilt, there is a lean at which the uphill tyres are pressed no harder than their part of the load and the weight still turns the car back uphill. The car has come to rest before that lean.
- **Fails** when, at 60°, the weight turns the car over at every lean up to 30°.
- **Undetermined** when a value is missing, or when the ranges given allow both. With single values the limit is found to about 0.1 mm of CG height. A roll centre that moves by 20 to 40 mm leaves 1 to 2 mm.

A yes holds for every value in the ranges, and so does a fail. Without `loadShiftMinMm` and `loadShiftMaxMm` the shift may be anything from the middle of the tyre to its edge, which leaves a wide band undetermined. A tyre test gives the shift.

If springs or tyre stiffnesses are missing, the check still fails a car whose weight passes outside the downhill tyres' edges (or the greatest load shift, if given) with nothing giving at all. This one shortcut is argued from mechanics, not proved in Lean.

The calculation assumes:

- the tilt is slow, so the body does not swing;
- the frame does not twist, and the wheels do not camber;
- springs, anti-roll bars and tyres have one stiffness each, and an axle's roll centre moves its wheels sideways in proportion to their travel;
- an axle's two tyres share its side force in proportion to their loads, and none slides;
- the unsprung mass is at the wheels' contact points as far as its own movement goes. The CG counts all of the mass where it is.

A yes is reported as needs evidence, since only weighing and tests settle the masses and stiffnesses.

`FsaeProofs/Rules/Tilt.lean` states these mechanics as equations over the reals, with the true sine and cosine, and proves the yes (`stands_sound`) and the fail (`rolls_sound`). That coming to rest before such a lean follows from the balance of moments is mechanics and is not proved in Lean. `tests/python/tilt_solver.py` tests it: it solves the force balance of random cars by numbers, and must agree with every verdict. Only a car that falls within 0.1° of 60° may be undetermined.

### Contact with the track (V.1.4.3)

The check reads the part of the rule that is about the design: nothing but the tyres may touch the track "by design, fabrication or as a consequence of moving". The penalties and the officials' opinion of damage are exempt.

The body moves as a rigid body over the wheels, each wheel anywhere in its travel, with any heave, pitch and roll that allows. Each tyre can flatten by `tyreFlattenMm` more, and any part can come `flexMm` lower.

- **Yes** when no device is declared to touch, and every frame tube, drawn part and drawn point is off the ground at rest and in every such pose, with the flex.
- **Fails** when a device is declared to touch, or a drawn point is on or below the ground in one of those poses, without the flex. The report gives the point and how far the body is down there.
- **Undetermined** when only the flex, or the rounding of drawn boxes to a whole mm, brings a part to the ground, or when a value is missing.

A tube is tried at the ends of its straight pieces, so a bend that hangs lower than its ends is never failed there, only left undetermined. `FsaeProofs/Rules/GroundContact.lean` proves both verdicts.

### Lines of sight (T.1.8.2)

No straight segment, in any direction, may join the driver to a listed part without meeting a `firewall` or `floorCloseout` box. Bodywork, tubes and the seat do not count, and an opening in a panel is not modelled.

The driver is a set of boxes round the layout's `driver95` points, up to 100 mm above the helmet's bottom, which is 150 mm below the head's centre. The template is a side view, so the widths are assumptions:

| Part of the driver | x and z | Width (mm) |
|---|---|---|
| torso, four boxes from hip to shoulder | 100 mm to each side of that line, fore-aft and up-down | 500 |
| arms | from the shoulder forward to the rear end of the `steeringColumn` box, and at least 100 mm ahead of the hip; from 100 mm above the hip to 100 mm above the shoulder | 500 |
| neck | 100 mm behind and ahead of the head's centre and shoulder; from the shoulder to the helmet's bottom | 200 |
| head, two 50 mm layers | the 300 mm helmet circle | 224, then 284 |
| thighs | from the hip halfway to the feet; from 100 mm below to 250 mm above the hip | 400 |
| lower legs | on to the front of the `pedalBox` (915 mm ahead of the hip without one); from the lowest `floorCloseout` top to 250 mm above the hip | 400 |

The parts are the `engine`, `fuelSystem` and `coolant` boxes, `catchCan` boxes for coolant or engine oil, a `lowVoltageBattery` whose `chemistry` is `lithium`, and the `fuelSupply`, `fuelReturn`, `fuelVent`, `coolant`, `coolantVent` and `oilVent` lines at their full outer diameter. Parts that are not drawn need evidence.

- **Fails** when a segment between tried points (corners and middles of the boxes, five points along each run) misses every panel. The report gives both ends.
- **Yes** when an exact covering argument shows that every segment is blocked. Round the part it takes a room bounded by panel faces, finds where a segment could enter that room, and shows each such place to be on a panel or itself hidden. Parts are halved up to 12 times. `FsaeProofs/Rules/SightLines.lean` proves the argument for all real points.
- **Undetermined** when neither is found. Panels up to 25 mm thick bound the rooms; thicker ones still block.

The readings are listed in [rules-covered.md](rules-covered.md), last section.
