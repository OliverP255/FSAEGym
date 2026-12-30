# Body

Bodywork, nose, side pod, firewalls, floor, head restraint, Anti Intrusion Plate and small mounts, designed as solids.

```bash
python3 body.py                # volumes and masses
python3 body.py --export       # also writes the parts as STEP files
python3 mounts.py --export     # battery box, ECU plate, radiator and seat brackets
```

Needs `build123d`. mm; the car's axes.

| part | what |
|---|---|
| front body and cockpit sides | 1.5 mm glass fibre, drawn from tube to tube and wrapped round each, so it follows the frame. Openings only round the suspension brackets, tie rods, brake hoses and frame braces (T.7.2.3) |
| hood step | the hood comes down to 496 mm just behind the front axle: ahead of it bodywork may be 500 mm high at most (T.7.7.1.b) |
| nose | 2 mm glass fibre round the attenuator, 40 mm radii at its front (T.7.2.4) |
| side pod | a rounded fairing ahead of the firewall and a louvred shell round the radiator behind it |
| firewalls | nine 1 mm aluminium panels with riveted angles, a rubber grommet round every line and a bead of fire sealant round every tube |
| floor | three 1.2 mm aluminium sheets cut to the frame's outline, with two drain holes |
| head restraint | 50 mm CONFOR CF45 on a 3 mm plate, clamped to its two struts by four split clamps |
| Anti Intrusion Plate | 2 mm steel, corners rounded to the bulkhead's outside |
| fasteners | quarter turns on tabs welded to the tubes |
| `mounts.py` | battery box, ECU plate, radiator and seat brackets |

The panels slope, so one box round each says too little for the two cockpit templates (T.1.1, T.1.2). Run the Lean checkers with
`--parts ../car-assembly/parts.json` for those.

**Before making the hood:** the Front Hoop Braces and the rocker braces FRB pass through it, and they are welded in, so as drawn it cannot be
fitted. Cut a slit from each hole to the nearest edge of the panel, close it with a riveted strip, and close the 5 mm gap round FRB with a
rubber edge (T.7.2.3 allows only small openings, round the suspension). The slits and strips are not drawn.

Not settled: no strength or airflow was calculated, and the radiator's inlet and outlet areas are not checked against its cooling need.
