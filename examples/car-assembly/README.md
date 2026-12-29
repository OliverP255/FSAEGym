# Full car assembly

The whole car as solids, with real part CAD where there is some. Every part sits where the layout, frame, suspension and
systems files put it, so the assembly follows the design data and never holds a position of its own.

```bash
python3 build.py            # build every part, then write parts.json, fit.md and the pictures
python3 build.py --again    # the same checks and pictures from the parts built last time
python3 build.py --step     # also the whole car as one STEP file
```

| file | what |
|---|---|
| `parts.py` | every part: its shape, its place, where the CAD came from |
| `build.py` | builds the parts, covers each with boxes, looks for clashes, draws the pictures |
| `parts.json` | for each part, its exact extent, boxes that together contain its real shape, and points on it; the Lean checkers read it |
| `fit.md` | parts that stick out of their layout box, and parts that run into each other |
| `car-cad.png`, `car-cad-side.png`, `car-cad-body.png` | the car without panels, from the side, and with panels |

## Which parts are real CAD

`parts.json` says it for every part, in two fields:

- `geometry`: `makerCad` (from the manufacturer), `communityCad` (a GrabCAD user's model), `teamCad` (designed in this
  repository) or `simplified` (a plain shape of the right size).
- `match`: `exact` (the part in the parts list), `standIn` (a similar part) or `simplified`.

The makers' and community files may not be passed on. They stay in `inputs/cad/`, which git ignores, and
`inputs/cad/SOURCES.md` lists where to get each one. So does the STEP file of the whole car. Without them the script
still runs and uses plain shapes for those parts.

## Changes made to the CAD files

- **Engine:** cut off above z 535 and below z 60, which removes the airbox and throttle bodies and gives the flat sump.
  It is an older CBR600RR than the one in the parts list.
- **Damper:** the model is 210 mm between its eyes. Bare shaft was taken out and the spring pressed shorter to the
  length at ride height.
- **Master cylinders:** pushrod cut to 45 mm.

## Limits

- The clash check is at ride height with the wheels straight. Steering and wheel travel are checked for the corner parts
  only, in `../car-corners/`.
- Joints that are meant to touch are not reported; `expected()` in `build.py` lists them.
- Clashes are found from sampled points. A true depth can be a little more, and a very small overlap can be missed.
