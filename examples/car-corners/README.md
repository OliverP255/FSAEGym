# Car corners

Detailed design of the parts at each wheel. So far: the front corner. The rear corner is next.

| file | what |
|---|---|
| `front_corner.py` | the left front corner as solids: hub, upright and rotor (made by the team), with the bearings, caliper and wheel it carries; masses, bearing and hub strength, clearances |
| `front_upright_fea.py` | stress in the upright under the four load cases of `../car-systems/link_loads.py` (CalculiX) |
| `front_hub.step`, `front_upright.step`, `front_rotor.step` | the three made parts, written by `front_corner.py --export` |

```bash
python3 examples/car-corners/front_corner.py --check
python3 examples/car-corners/front_upright_fea.py 4
```

They need `build123d`; the stress analysis also needs `gmsh` and CalculiX's `ccx`. mm; origin at the wheel centre, x forward, y outboard, z up. The right corner mirrors the left.

## Parts

| part | made or bought | what |
|---|---|---|
| wheel | bought | Keizer 10 in FSAE, 4 lugs on 4.25 in, 8 in wide (2 in outer and 6 in inner half); tyre centred on the wheel plane |
| caliper | bought | Wilwood GP200 120-16888, ahead of the axle |
| bearings | bought | two SKF JL 26749 F/710 tapered rollers, 32 x 53 x 14.5, back to back, preloaded by an M30 x 1.5 KM6 lock nut |
| joints | bought | 3/8 in COM-6 spherical bearings between two plates (double shear, V.3.1.5) |
| hub | made | 7075-T6, one piece; four pressed-in M12 studs, rotor on four M8 bolts |
| upright | made | welded 4130: 2.5 x 0.25 in tube for the bearings, boxed legs of 4 and 6 mm plate, 8 mm caliper bracket |
| rotor | made | 7.0 in x 0.25 in plate |

Sizes of bought parts are read from the makers' drawings. Their CAD files are not in the repository, because the makers do not allow them to be passed on; the bearing sizes come from the open library bd_warehouse.

## Results

Loads are 1.3 times the 1.4 g cornering, 1.4 g braking, combined and 3 g bump cases.

| check | result |
|---|---|
| mass | hub 0.58 kg, upright 1.53 kg, rotor 1.04 kg, two bearings 0.22 kg |
| bearings, static safety factor | 2.7 (braking) |
| hub, bending at the outer bearing | 161 MPa (cornering); 7075-T6 yields at 503 MPa |
| upright | 99.9% of the mesh points below 335 MPa in the worst case (braking and cornering); 461 MPa at one spot by the lower bolt hole. 4130 yields at about 435 MPa (ESTIMATE, normalised). A 3 mm mesh gave the same to within 20 MPa |
| caliper to rim | 12.5 mm |
| upright to rim | 10.9 mm |
| wishbones and tie rod to rim, over full steer and 28 mm of travel each way | 4.2 mm (rear arm of the lower wishbone) |
| links to upright, same | 2.3 mm (tie rod) |
| joint angle, same | 7.9 degrees |

## Not settled

- **Welds.** The upright is analysed as one solid. The highest stresses are at inside corners, where the welds are. The 435 MPa yield is for normalised 4130 (ESTIMATE): normalise the upright after welding, then bore it for the bearings.
- **Studs and bolts.** Stud preload, press fits and the rotor bolts' clamping are not calculated.
- **Fatigue** is not calculated for any part.
- **Hub** strength is a hand calculation at the outer bearing's shoulder only.
- **Rotor.** Wilwood's table for this caliper starts at an 8 in rotor. Ask Wilwood to confirm 7 in. An 8 in rotor would leave about 3 mm to the rim.
- **Joint bearings.** The ball width (0.500 in) and the 13 degrees they can turn are ESTIMATE. The design uses 7.9 degrees.
- **Wheel seals** against dirt, and camber shims at the upper joint, are not drawn.
