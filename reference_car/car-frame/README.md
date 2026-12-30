# Car frame, suspension and mass

The tube frame for the USD 20,000 car, drawn around `reference_car/car-layout/layout.json`.
mm; x forward, y left, z up; ground z = 0; Main Hoop at x = 0.

| file | what |
|---|---|
| `frame.py` | the frame's members (1 in 4130, the parts list's three walls), drawn in Fusion with `fsae_export.drawing` |
| `design.json` | the frame exported from Fusion (strict), checked by `fsae-check` and `layout-check --frame` |
| `suspension.py` | double wishbone hard points, pushrods, rockers and dampers; roll centres, camber, motion ratios |
| `mass.py` | mass, weight distribution and CG height against E-MASS, E-WDIST, E-CGH |
| `steering.py` | rack and tie rods, Ackermann, bump steer, full lock (E-STEER 28°) and the tyre's sweep |
| `brakes.py` | brake sizing: pedal force and balance-bar bias to lock all four wheels (T.3.1.2.c) |
| `tilt.py` | tilt test: the angle at which the car rolls over (60° required), rigid and with the springs |
| `stiffness.py` | torsional stiffness of the frame (beam model) |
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
   lake exe fsae-check reference_car/car-frame/design.json
   lake exe layout-check reference_car/car-layout/layout.json --frame reference_car/car-frame/design.json
   python3 reference_car/car-frame/suspension.py
   python3 reference_car/car-frame/mass.py
   python3 reference_car/car-frame/steering.py
   python3 reference_car/car-frame/brakes.py
   python3 reference_car/car-frame/suspension_json.py
   python3 reference_car/parts-selection/select_parts.py --budget 20000
   ```

## Mounts

Pick-ups and mounts sit on welded tabs on the named tubes. Tab sizes and offsets are ESTIMATE. Every wishbone pivot is at
least 28 mm from the nearest tube axis, the room a 3/8 in rod end needs.

| mount | on | where |
|---|---|---|
| front wishbones | FBS_L (lower), FSU (upper); pivots 24 and 28 mm outboard of the tube | x 1060 and 1310 / 1010 and 1230 |
| rear wishbones | RL (lower, tab 62 up), MHBS_U (upper, 28 mm outboard, 12 mm below) | x -560 and -790 / -530 and -800 |
| rear toe links | bracket from RV | pivot (-790, ±282, 236) (`../car-systems/link_loads.py`) |
| front rockers | bracket from FBS_U | pivot (1185, ±245, 470) |
| front dampers | tabs on FBS_U, fore-aft above it (outside the T.1.2 template) | x 974..1210, \|y\| 236..295; reservoirs below |
| rear rockers | gusseted tabs on MHBS_U at the RDX node | pivot (-580, ±225, 395) |
| rear dampers | centre bracket on RDX | (-580, ±39, 453) |
| engine, front | box brackets on the cross braces EMF | block hangers (-197, 164, 276) and (-189, -164, 269) |
| engine, rear lower | tabs on EMR_X | cross bolt boss (-494, z 151), y -76..54 |
| engine, rear upper | tabs on RDX | cross bolt boss (-516, z 408), y -85..64 |
| differential | left carrier on the engine, right on tabs from REAR_X and REAR_XL (`../car-drivetrain/`) | housing x -760..-600 |
| steering rack | beam between the frame's sides, two split clamps (`../car-controls/`) | x 1040..1080, rack ends y ±200 |
| impact attenuator | bonded to the Anti Intrusion Plate, which is welded to the Front Bulkhead (F.8.2.3.a, F.8.5.2) | plate x 1650 |
| head restraint | 3 mm plate on the struts HRS, from the Shoulder Harness Bar to the hoop top (T.2.8.5) | x -19, y ±150 |

The engine positions come from a GrabCAD community model of the CBR600RR (`inputs/cad/SOURCES.md`, not
redistributed). Its author calls it "2nd generation"; the parts list has the 2013+ engine. Measure the
bought engine's four mounts before making brackets or welding EMR_X. The engine bay is braced each side
by MHBS_L crossed with EMF and EMA, which meet on it.

Short braces hold the rail at each rocker, because the pushrod and damper load it halfway along: RDB at the rear, from the ends of RDX
to the crossing of EMF, EMA and MHBS_L; FRB and FRP at the front, from FBS_U up to the Front Hoop Brace and down to the end of FSU.
`../car-suspension/frame_loads.py` loads the whole car. Without FRB and FRP the front rail reached 717 MPa in a 3 g bump times 1.3, past
4130's 435 MPa. Without RDB, and with thinner lower rails, the rear one reached 442 MPa. Now no tube passes 383 MPa.

## Not yet done

- Suspension kinematics are a front-view (2D) estimate for camber; motion ratios are 3D.
- The rear pushrod passes 6 mm clear of the half shaft's outer joint (65 mm RCV tripod housing; `../car-corners/rear_corner.py`) and 7 mm clear of the upper wishbone at the worst wheel position.
- Springs are 550 lb/in at a 0.5 motion ratio: 23 to 24 N/mm at the wheel, 28 to 30 mm of sag with the driver, 2.9 Hz. The droop travel depends on that sag, so weigh the car and check it before relying on V.3.1.1.
- The bare frame's torsional stiffness is about 1350 N m/deg (`stiffness.py`), 2.0 times the car's 670 N m/deg roll stiffness. There is no anti-roll bar.
- Brake bias needs 75% front from a balance bar between two 0.625 in master cylinders (ESTIMATE pads, rotors, pedal ratio): near the end of a typical bar's range.
