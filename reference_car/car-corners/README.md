# Car corners

Detailed design of the parts at each wheel, front and rear.

| file | what |
|---|---|
| `front_corner.py` | the left front corner as solids: hub, upright and rotor (made by the team), with the bearings, caliper and wheel they carry; masses, bearing and hub strength, clearances |
| `rear_corner.py` | the same for the left rear corner, with a driven hub and the half shaft's outer joint |
| `upright_fea.py` | stress in either upright under the load cases of `../car-systems/link_loads.py` (CalculiX) |
| `front_*.step`, `rear_*.step` | the made parts, written by the scripts' `--export` |

```bash
python3 front_corner.py --check
python3 rear_corner.py --check
python3 upright_fea.py front 4
python3 upright_fea.py rear 4
```

Run them in this folder. They need `build123d`; the stress analysis also needs `gmsh` and CalculiX's `ccx`. mm; origin at the wheel centre, x forward, y outboard, z up. The right corners mirror the left.

## Parts

| part | made or bought | what |
|---|---|---|
| wheel | bought | Keizer 10 in FSAE, 4 lugs on 4.25 in, 7 in wide (2 in outer and 5 in inner half), the width the tyre's grip was measured on; tyre centred on the wheel plane |
| caliper | bought | Wilwood GP200 120-16888, ahead of the axle |
| bearings | bought | two SKF JL 26749 F/710 tapered rollers, 32 x 53 x 14.5, back to back, preloaded by an M30 x 1.5 KM6 lock nut (front) or by the half shaft's stub nut against a spacer tube (rear) |
| joints | bought | 3/8 in COM-6 spherical bearings between two plates (double shear, V.3.1.5) |
| front hub | made | 7075-T6, one piece; four pressed-in M12 studs, rotor on four M8 bolts |
| rear hub | made | 4340 steel, one piece, with the 22-tooth VW Golf Mk1 spline for the half shaft; same studs, rotor bolts and bearings as the front |
| half shaft outer joint | bought | RCV's FSAE tripod housing D4484, 65 mm, whose stub fits the hub's spline; the rest of the half shaft is in `../car-drivetrain/` |
| upright | made | welded 4130: 2.5 x 0.25 in tube for the bearings, boxed legs of 1/4 in plate that widen at the tube, 5/16 in lower clevis plates, 10 mm caliper bracket |
| rotor | made | 7.0 in x 0.25 in plate |

Sizes of bought parts are read from the makers' drawings. Their CAD files are not in the repository, because the makers do not allow them to be passed on; the bearing sizes come from the open library bd_warehouse.

## Results

Loads are 1.3 times the cornering, braking, combined and (rear) drive cases at the tyre's road grip, and a 3 g bump. The grip falls with load: a friction coefficient of about 1.6 on the outer wheel in cornering, and 1.45 to 1.57 in braking and drive.

Front:

| check | result |
|---|---|
| mass | hub 0.57 kg, upright 1.86 kg, rotor 1.04 kg, two bearings 0.22 kg |
| bearings, static safety factor | 2.2 (braking) |
| hub, bending at the outer bearing | 218 MPa (cornering); 7075-T6 yields at 503 MPa |
| upright | 99.9% of the mesh points below 290 MPa in the worst case (braking and cornering). The highest single point is 423 MPa on a 4 mm mesh and 434 MPa on a 3 mm mesh, at the edge of 4130's yield of about 435 MPa (ESTIMATE, normalised) |
| caliper to rim | 8.9 mm |
| upright to rim | 7.8 mm |
| wishbones and tie rod to rim, over full steer and 28 mm of travel each way | 13.1 mm (rear arm of the lower wishbone) |
| links to upright, same | 2.4 mm (tie rod) |
| joint angle, same | 10.0 degrees |

Rear:

| check | result |
|---|---|
| mass | hub 0.86 kg, upright 1.86 kg, rotor 1.03 kg, two bearings 0.22 kg |
| bearings, static safety factor | 2.0 (cornering) |
| hub at the outer bearing | 313 MPa (cornering), 208 MPa (drive); 4340 heat treated yields at about 900 MPa (ESTIMATE) |
| upright | 99.9% of the mesh points below 270 MPa in the worst case (cornering). Peaks at sharp inside corners read 408 MPa on a 4 mm mesh and 484 MPa on a 3 mm mesh, above the 435 MPa yield (ESTIMATE); they rise as the mesh gets finer, so the real value depends on the weld's radius |
| caliper to rim | 8.9 mm |
| upright to rim | 4.6 mm |
| wishbones to rim, over 28 mm of travel each way | 18.5 mm |
| pushrod to the half shaft's outer joint, same | 6.1 mm (Golf joint) |
| links to upright, same | 4.0 mm |
| joint angle, same | 6.4 degrees |

The rear joints stand 20 and 30 mm ahead of the axle so that the pushrod passes ahead of the half shaft's outer joint. With the joints on the axle line it ran through the joint.

## Not settled

- **Welds.** The upright is analysed as one solid. The highest stresses are at inside corners, where the welds are. The 435 MPa yield is for normalised 4130 (ESTIMATE): normalise the upright after welding, then bore it for the bearings.
- **Studs and bolts.** Stud preload, press fits and the rotor bolts' clamping are not calculated.
- **Fatigue** is not calculated for any part.
- **Hub** strength is a hand calculation at the outer bearing's shoulder only. The rear spline is not calculated.
- **Rear hub's spline.** Its size, thread and length are taken from RCV's model of D4484. Measure a real one before making the hub.
- **Stub nut.** It sits in a 42 mm bore inside the rear hub. The Golf's M20 nut (30 mm across flats) leaves room for a socket up to about 41 mm outside; the larger 7/8 in nut of the RCV housing needs a thin-walled socket.
- **Rotor.** Wilwood's table for this caliper starts at an 8 in rotor. Ask Wilwood to confirm 7 in. An 8 in rotor would leave almost no gap to this rim.
- **Joint bearings.** The ball width (0.500 in) and the 13 degrees they can turn are ESTIMATE. The design uses 10.0 degrees.
- **Wheel seals** against dirt, and camber shims at the upper joint, are not drawn.
