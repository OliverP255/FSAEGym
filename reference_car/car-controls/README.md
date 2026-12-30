# Controls

Steering column, the beam that carries the rack, hand levers, switch panel and pedal box, designed as solids.

```bash
python3 controls.py             # strength and pedal travel
python3 controls.py --export    # also writes the parts as STEP files
```

Needs `build123d`. mm; the car's axes.

| part | what |
|---|---|
| steering column | 19 mm tube, bolted at the quick release and at the pinion, in one split bearing |
| column support | one 31.75 mm tube from the top of the Front Hoop, on the centreline inside the 50 mm band that T.1.2.3.f leaves free |
| rack beam | 25.4 mm tube across the frame, two split clamps for the rack |
| hand levers | clutch on the left, gears on the right, on a clamp round the column support, 40 mm ahead of the wheel's rim |
| switch panel | cockpit main switch, starter button and two lamps, outboard of both cockpit templates |
| pedals | brake with a Tilton balance bar into two Wilwood cylinders; throttle with its cable |
| sled and rails | the pedals and cylinders move together on two rails for driver size |

| check | result |
|---|---|
| brake pedal plates, 2000 N | 81 MPa of 435 (5.4 times) |
| pedal rails, 2000 N | 226 MPa (1.9 times) |
| column support, 600 N at the bearing | 148 MPa (2.9 times) |
| rack beam, both tie rods the same way | 160 MPa (2.7 times) |
| brake pedal travel | 60 mm, then the over-travel switch and a stop; the pad reaches x 1482 and the cylinders start at x 1522 (F.8.6.3 asks for 25 mm) |

F.8.6.3 is read as the distance from the pedal to the cylinders. The pushrod between them is not counted.

Not settled: the gear lever's cable ends at an ESTIMATE position of the gearbox's selector arm. Measure the engine.
