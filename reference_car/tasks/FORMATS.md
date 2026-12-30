# File formats for the tasks

For the model doing the tasks. Work in one folder, with these file names. All lengths are mm: x forward, y left, z up, ground z = 0, Main Hoop at x = 0.

| file | format | from |
|---|---|---|
| `parts_list.csv` | columns `category,tier,item,qty,unit_usd,line_usd,mass_kg` | T01 |
| `layout.json` | below, and `docs/car-layout-cad.md` | T02 |
| `design.json` | `docs/design-json.md`, `schema/design.schema.json` | T03 |
| `suspension.json` | below | T04 |
| `systems.json` | `docs/car-systems.md` | T04 on, one section at a time |
| `circuit.json` | below | T14 |

You can write the files directly or export them from CAD. Unknown keys and unknown values are rejected in `layout.json`, `design.json` and `circuit.json`.

```bash
lake exe fsae-check design.json
lake exe layout-check layout.json --frame design.json --suspension suspension.json --circuit circuit.json
lake exe systems-check systems.json --layout layout.json --frame design.json --suspension suspension.json
```

Leave out an option whose file does not exist yet. "Undetermined" usually means that a part or value is still missing. `docs/rules-covered.md` says what each rule check looks for.

## layout.json

```json
{"format": "fsae-car-layout", "formatVersion": 1, "source": "hand", "units": "mm",
 "axes": "x forward, y left, z up, ground z=0",
 "wheels": {"FL": {"center": [0, 0, 0], "radius": 0, "width": 0}},
 "driver95": {"hips": [0, 0], "shoulder": [0, 0], "head": [0, 0]},
 "boxes": {"any name": {"min": [0, 0, 0], "max": [1, 1, 1], "role": "other", "note": "ESTIMATE size"}},
 "points": {"any name": {"at": [0, 0, 0], "role": "other"}}}
```

`wheels` needs FL, FR, RL and RR. `driver95` points are `[x, z]` in side view. A box is the envelope of a part. The checkers read `role` and the fields below, never the name.

- **Box roles:** `antiIntrusionPlate`, `impactAttenuator`, `pedalBox`, `nonCrushable`, `seat`, `lowVoltageBattery`, `control`, `airIntake`, `fuelSystem`, `firewall`, `chainGuard`, `headRestraint`, `engine`, `coolant`, `brakeMasterCylinder`, `brakeReservoir`, `bodywork`, `aeroDevice`, `catchCan`, `exhaust`, `jackingPoint`, `floorCloseout`, `steeringColumn`, `steeringRack`, `other`
- **Point roles:** `brakeLight`, `primaryMasterSwitch`, `control`, `lapBeltAnchor`, `shoulderBeltAnchor`, `antiSubmarineBeltAnchor`, `groin`, `exhaustOutlet`, `steeringWheel`, `brakeOverTravelSwitch`, `inertiaSwitch`, `drainHole`, `other`
- **Any box, where it applies:** `material` (`steel`, `aluminum`, `composite`, `other`), `construction` (`solid`, `other`), `note`

| box role | extra fields |
|---|---|
| `impactAttenuator` | `kind`: `standardHoneycomb`, `standardFoam`, `custom` |
| `pedalBox` | `covers`: `fullTravelAndAdjustment` when the box holds the pedals at every position |
| `brakeMasterCylinder`, `brakeReservoir` | `circuit`: `front` or `rear` |
| `fuelSystem` | `fuelComponent`: `tank`, `fillerNeck`, `sightTube`, `other`; for the filler neck also `innerDiameterMm`, `axisFromVerticalDeg`, `clear` (true or false) |
| `airIntake` | `intakeComponent`: `airFilter`, `throttleBody`, `carburetor`, `restrictor`, `compressor`, `intercooler`, `plenum`, `runner`, `other`; `flowOrder` (1 is the first part the air meets); `innerDiameterMm`; `fuel`: `gasoline` or `e85` |
| `exhaust` | `component`: `header`, `collector`, `silencer`, `other` |
| `catchCan` | `system`: `coolant`, `engineOil`, `differential`, `gearbox`, `other`; `capacityL`, `systemFluidL`, `ventHoseInnerDiameterMm`, `ventHoseOutletZ` |
| `bodywork`, `aeroDevice` | `forwardEdgeRadiusMm` |

A `drainHole` point takes `diameterMm`.

## suspension.json

```json
{"format": "fsae-suspension", "formatVersion": 1, "source": "hand",
 "drive": "RWD",
 "corners": {"FL": {"wheelZStatic": 0, "wheelZFullBump": 0, "wheelZFullDroop": 0, "damperMinMm": 0, "damperMaxMm": 0,
                    "kingpinLower": [0, 0, 0], "kingpinUpper": [0, 0, 0],
                    "maxSteerLeftDeg": 0, "maxSteerRightDeg": 0, "steeringFreePlayDeg": 0}},
 "chain": {"planeY": 0, "widthMm": 1, "drive": {"center": [0, 0, 0], "radius": 1, "teeth": 1}, "driven": {"center": [0, 0, 0], "radius": 1, "teeth": 1}}}
```

- `drive` says which wheels are driven: `RWD`, `FWD` or `AWD`. It is required from T04 on; the file is rejected without it.
- `corners` needs FL, FR, RL and RR. `wheelZ...` is the height of the wheel centre. T04 needs the wheel and damper values.
- T05 adds the ball joints (`kingpinLower`, `kingpinUpper`), the largest steer angle each way and the free play, on the front corners only.
- T08 adds `chain`. `planeY` is the y of the chain's centre line, and each `radius` is to the outer edge of the chain on the sprocket. In `chain`, `drive` is the sprocket on the engine and `driven` the one on the differential. `teeth` is required on both: it sets the gear ratio. The sizes on sale are in `inputs/`.

## circuit.json

A list of parts joined by named nets (wires). A contact joins its two nets when it is closed. Do not draw grounds. Every `id` is used once, and every part can have a `note`.

```json
{"format": "fsae-lv-circuit", "formatVersion": 1, "sources": [], "switches": [], "fuses": [], "relays": [], "controllers": [], "loads": []}
```

| list | fields |
|---|---|
| `sources` | `id`; `kind`: `battery` or `alternator`; `positive` (net) |
| `switches` | `id`; `kind`: `primaryMasterSwitch`, `cockpitMainSwitch`, `brakeOverTravelSwitch`, `inertiaSwitch`, `bspd`, `pushButton`, `other`; `actuation`: `direct`, or anything else for a switch that works through a relay or logic; `normally`: `closed` or `open`; `contacts`: `[["NET1", "NET2"], ...]`; optional `type`: `pushPull`, `pushRotate`, `flip`, `rotary`, `other`; `diameterMm`; `latching`; `driverResettable` |
| `fuses` | `id`, `ratingA`, `from` and `to` (nets) |
| `relays` | `id`; `kind`: `relay` or `solenoid`; `coil` (net that energises it); `contacts` |
| `controllers` | `id`; `kind` (any text); `supply` (net); `outputs` (nets) |
| `loads` | `id`; `kind`: `fuelPump`, `ignition`, `injectors`, `starter`, `brakeLight`, `electronicThrottle`, `other`; `supply` (net); optional `switchedBy` (net) |
