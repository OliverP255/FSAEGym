# Suspension parts

Wishbones, pushrods, tie rods, rockers and their frame brackets, designed as solids.

```bash
python3 suspension_parts.py             # bending of the lower wishbone tubes
python3 suspension_parts.py --export    # also writes the parts as STEP files
python3 frame_loads.py                  # stress in the rear frame tubes from the rockers and dampers
```

Needs `build123d`. Points come from `../car-frame/suspension.py`, loads and tube sizes from `../car-systems/`.

| part | what |
|---|---|
| lower wishbones | 3/4 x 0.065 in 4130 tubes in a machined knuckle that holds the ball joint and the pushrod's bolt |
| upper wishbones, pushrods, tie rods, toe links | 5/8 x 0.049 in 4130 |
| rod ends | 3/8 in, with welded bungs and jam nuts, at the frame |
| rockers | two 7075 plates and a hub on bronze bushes, motion ratio 0.47 to 0.52 |
| brackets | 3 mm 4130 tabs, cut to the frame tubes they are welded to |

The front dampers run forwards from their rockers. The other way round, the pushrod's eye would swing into the spring in droop.

| lower wishbone tube | stress, pushrod load and its own | of yield (435 MPa) |
|---|---|---|
| front, fore | 260 MPa | 60% |
| front, aft | 216 MPa | 50% |
| rear, fore | 195 MPa | 45% |
| rear, aft | 216 MPa | 50% |

With 5/8 x 0.049 in tube the front one reached 434 MPa, before the car's mass was updated. That is why the lower arms are thicker.

`frame_loads.py` loads the frame's tubes with all four wheels' links, rockers and dampers at once, resisted by the car's masses. Every
case is at the tyres' grip limit or a 3 g bump, times 1.3.

| most stressed tubes | stress of 435 MPa | case |
|---|---|---|
| ASB_X, the floor cross tube | 383 MPa | braking and cornering |
| FSD, side diagonal at the front lower wishbone | 377 MPa | braking and cornering |
| FBS_U, front rail under the rocker | 358 MPa | 3 g bump, both front wheels |
| RV, rear upright | 357 MPa | braking and cornering |

It found the front rocker's rail at 717 MPa, which is why the braces FRB and FRP are there.

Not calculated: welds, which weaken 4130 beside them, brackets, rockers, fatigue.
