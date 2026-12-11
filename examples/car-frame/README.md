# Car frame, suspension and mass

The tube frame for the USD 20,000 car, drawn around `examples/car-layout/layout.json`.
mm; x forward, y left, z up; ground z = 0; Main Hoop at x = 0.

| file | what |
|---|---|
| `frame.py` | the frame's members (1 in 4130, the parts list's three walls), drawn in Fusion with `fsae_export.drawing` |
| `design.json` | the frame exported from Fusion (strict), checked by `chassis-check` and `layout-check --frame` |
| `suspension.py` | double wishbone hard points, pushrods, rockers and dampers; roll centres, camber, motion ratios |
| `mass.py` | mass, weight distribution and CG height against E-MASS, E-WDIST, E-CGH |
| `steering.py` | rack and tie rods, Ackermann, bump steer, full lock (E-STEER 28°) and the tyre's sweep |
| `brakes.py` | brake sizing: pedal force and balance-bar bias to lock all four wheels (T.3.1.2.c) |
| `suspension_json.py` | writes `suspension.json` (format fsae-suspension) for `layout-check --suspension` |

## Process

1. Edit the layout in Fusion (`docs/car-layout-cad.md`) and export `layout.json`.
2. In Fusion, with the frame document **car-frame 20k** active: `import frame; frame.redraw(); frame.export()`.
   `redraw()` clears that document and draws it again from `frame.py` and `layout.json` (wheels,
   driver template, steering wheel). In a new document use `frame.build()` instead. The frame has
   its own document: the frame exporter reads every `fsae` attribute in a design, so the layout's
   tagged bodies must not share it.
3. Check:
   ```bash
   lake exe chassis-check examples/car-frame/design.json
   lake exe layout-check examples/car-layout/layout.json --frame examples/car-frame/design.json
   python3 examples/car-frame/suspension.py
   python3 examples/car-frame/mass.py
   python3 examples/car-frame/steering.py
   python3 examples/car-frame/brakes.py
   python3 examples/car-frame/suspension_json.py
   python3 examples/parts-selection/select_parts.py --budget 20000
   ```

## Mounts

Pick-ups and mounts sit on welded tabs on the named tubes. Tab sizes and offsets are ESTIMATE.

| mount | on | where |
|---|---|---|
| front wishbones | FBS_L (lower, tab 25 up), FSU (upper) | x 1010 and 1310 / 1010 and 1230 |
| rear wishbones | RL (lower, tab 35 up), MHBS_U (upper) | x -500 and -740 |
| front rockers | bracket from FBS_U | pivot (1185, ±245, 470) |
| front dampers | tabs on FBS_U, fore-aft above it (outside the T.1.2 template) | x 988..1210, \|y\| 257..307 |
| rear rockers | tabs on MHBS_U at the RDX node | pivot (-520, ±230, 375) |
| rear dampers | centre bracket on RDX | (-520, ±58.5, 447) |
| engine, front | tabs on the Main Hoop legs and MH_BASE | engine front face x -40 |
| engine, rear lower | tabs on RL | x about -470, 27 mm brackets to the engine sides |
| engine, rear upper | tabs on MHBS_U | x about -470 |
| differential | carrier plates from REAR_X and REAR_XL | housing x -700..-540 |
| steering rack | brackets hung from FSU | x 1040..1080, rack ends y ±200 |
| impact attenuator | bolted through the plate to the Front Bulkhead (F.8.5) | plate x 1650 |

The engine mount positions are estimates: no engine CAD is held (`inputs/README.md`).

## Not yet done

- Suspension kinematics are a front-view (2D) estimate for camber; motion ratios are 3D.
- The rear pushrod passes 38.5 mm from the half-shaft axis (ESTIMATE shaft radius 15 mm).
- The dampers use 145.5..195.7 mm of their 143..200 mm stroke over ±28 mm wheel travel.
- Brake bias needs 74% front from a balance bar between two 0.625 in master cylinders (ESTIMATE pads, rotors, pedal ratio): near the end of a typical bar's range.
