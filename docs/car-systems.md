# Car systems: `systems.json` and `systems-check`

`systems.json` holds what a box cannot: the route and specification of every line, hose, cable and wiring loom. `systems-check` reads it together with the layout and the frame.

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

## Geometry

A line is every point within `odMm`/2 of its centreline. The distance from a straight run to a box is bounded exactly from below and above; a run the bounds do not settle is halved, up to six times, and stays undetermined after that. `FsaeProofs/Rules/Lines.lean` proves that a run is clear exactly when both halves are.

The readings are listed in [rules-covered.md](rules-covered.md), last section.
