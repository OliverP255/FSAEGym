# Car systems: `systems.json` and `systems-check`

`systems.json` holds what a box cannot: the route and specification of every line, hose, cable and wiring loom, and the car's fasteners, brackets, links, brakes, harness, steering, springs and wheels. `systems-check` reads it together with the layout and the frame.

```bash
lake exe systems-check examples/car-systems/systems.json \
  --layout examples/car-layout/layout.json \
  --frame examples/car-frame/design.json \
  --suspension examples/car-frame/suspension.json    # --json, --strict; --rules lists the readings
```

Exit codes: 0 no rule fails, 1 a rule fails, 2 a usage or file error, 3 a file was rejected (stderr says why). Top-level sections that no check reads yet are named on stderr.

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
| `grommets` (optional) | `[{"firewall": name of the firewall box, "at": [x, y, z]}]` |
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
| `edgeDistanceMm` | from the hole's **centre** to the nearest free edge. The rule's "e" is from the hole's edge: the check takes off half of `holeMm` |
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
| `suspension` | `mountingPointsVisible`, `coversRemovable`, `springs[]`, one per axle: `axle` (`front`, `rear`), `springRateNPerMm`, `preloadMm`, `motionRatio` (damper travel per wheel travel), `axleMassWithDriverKg`, `unsprungPerCornerKg`. A `sagMm` is ignored: the check works it out |
| `wheels` | `rimDiameterMm`, `lugsPerWheel`, `lugNutMaterial` (`steel`, `aluminum`, `titanium`, `other`), `customLugBolts` |
| `tyres` | `wet` (`null` for no wet set, or `{"treadDepthMm": …}`), `dry.modified`, `warmers`, `tractionEnhancers`, `pressureKPa`, `pressureMinKPa`, `pressureMaxKPa` (the maker's range) |
| `cockpit` | `accelerator`: `returnsToZero`, `positiveStop`, `jammableMechanismCovered`; `movingPartsShielded.shieldsRemovable` |

## Geometry

A line is every point within `odMm`/2 of its centreline. The distance from a straight run to a box is bounded exactly from below and above; a run the bounds do not settle is halved, up to six times, and stays undetermined after that. `FsaeProofs/Rules/Lines.lean` proves that a run is clear exactly when both halves are.

The readings are listed in [rules-covered.md](rules-covered.md), last section.
