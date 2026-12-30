# Car systems

What the frame (`../car-frame`), the layout boxes (`../car-layout`) and the circuit (`../electrical`) cannot hold: lines and hoses, suspension links, critical fasteners, brackets, brake sizing, and the specification of every bought or built part that a rule asks about.

| file | what |
|---|---|
| `systems.py` | the design data; writes `systems.json` |
| `systems.json` | format `fsae-car-systems` v1, read by the Lean check |
| `assembly.py` | draws the whole car in Fusion from the design data |
| `link_loads.py` | loads and strength of the wishbones, pushrods, tie rods and toe links |

```bash
python3 reference_car/car-systems/systems.py
```

Units are mm, N, MPa, kg, L, V, A and degrees, with the layout's axes (x forward, y left, z up, ground z = 0, Main Hoop x = 0).

## Format

- `lines[]`: `id`, `system` (`brakeFront`, `brakeRear`, `fuelSupply`, `fuelReturn`, `fuelVent`, `coolant`, `coolantVent`, `oilVent`, `throttleCable`, `clutchCable`, `wiring`), `odMm`, `idMm`, `construction`, `fittings`, `clamps`, `path` (centreline points, straight between them), `grommets` (firewall box and the point where the line passes it), `checkValve`, `exitsOutsideBodywork`.
- `links[]`: `from`, `to` (joint centres), tube size, `compressionN` and `tensionN` (worst load cases of `link_loads.py`), `bucklingN`, `yieldN`, `ends` (joint, thread, static load, single or double shear, jam nut).
- `fasteners[]`: one row per group of critical fasteners: `use`, `count`, `diameterMm`, `gradeStandard` and `grade`, `head`, `countersunk`, `locking`, `threadsBeyondNut`, `maxTemperatureC`, `shear`.
- `brackets[]`: plates, thickness, hole, edge distance, weld base, material strength and required load.
- `brakes`: circuits, calipers, rotor, tyre, car mass data and pedal, enough to recompute the lock-up and the 2000 N pedal load.
- The other sections are specifications, one per system.

## What a value means

A value is what the car must be built and bought to. It is not a measurement: nothing here has been built. `ESTIMATE` in a `basis` marks a value that is not from `inputs/`. A yes/no value that only repeats a rule is a build instruction and proves nothing until the real part is inspected.
