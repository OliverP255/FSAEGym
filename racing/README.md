# Experimental racing performance evaluator

The formal rule checkers establish geometric rule compliance; this package
estimates performance separately. A passing simulation is **not** a Lean
proof, and a passing rule check does not imply that a car is fast or safe.

## Run the reference car

From the repository root, with Python 3.9+:

```bash
python -m pip install -r racing/requirements.txt
# FASTEST_LAP points to an upstream Fastest-lap checkout.
TRACK="$FASTEST_LAP/database/tracks/lemans_alainprost_karting/lemans_alainprost_karting.xml"
python -m racing.simulate --backend qss --track "$TRACK" --step-m 1 --out /tmp/fsae-qss
python -m racing.simulate --backend fastest-lap --track "$TRACK" --step-m 3 \
    --fastest-module "$FASTEST_LAP/build" --out /tmp/fsae-fastest
python -m pytest tests/python/test_racing.py -q
```

For the native backend, build [Fastest-lap](https://github.com/juanmanzanero/fastest-lap)
following its upstream instructions; the tested source revision is
`0660208aaeea956c9d833cb32a0ae6b4d959ecb9`. The Python module directory
must contain the generated `fastest_lap.py` pointing at the built native C API
shared library. It may alternatively be installed on PYTHONPATH. No native
solver or upstream circuit data are vendored here. The independent QSS backend
requires only Python dependencies and a closed Fastest-lap-format track XML.
Use a fresh output directory for every invocation.

Each run exports vehicle.json (including parameter provenance), vehicle.xml
(Fastest-lap input), result.json (scalar metrics and the track checksum), and
profile.csv (arclength, speed and x/y position). The default backend is native
Fastest-lap, with an explicit QSS option; there is no silent fallback.

## Model and objective

Minimize elapsed time around a closed circuit,
\(T = \int_0^L (dt/ds)\,ds\), with periodic vehicle state, track boundaries,
and powertrain, steering, braking and tire-force constraints. Fastest-lap
uses its f1-3dof optimal-control model (longitudinal/lateral/yaw dynamics,
free racing line, combined tire forces and quasi-static load transfer);
this is a proxy for a Formula SAE car, not an F1 car specification. Boost
and aerodynamics downforce are zero, brake bias is fixed, and the 28 degree
steering bound is enforced. The original model's low-speed constraint is
relaxed to 3 m/s; this is a flying-lap evaluator, not a standing-start event.
The QSS model instead follows the centerline with a periodic forward/backward
speed envelope, a friction circle, longitudinal load transfer, rear-wheel
drive, braking limits, rolling resistance, and torque and power caps.

The simulated car is derived directly from the committed reference mass,
brake calculations and geometry, rather than an independently invented CAD
model. Available input values and assumptions are exported with each run.

| Parameter | Value | Provenance |
|---|---:|---|
| Running mass incl. driver | 328.62 kg | reference mass calculation incl. 95 kg driver |
| Wheelbase | 1.89 m | wheel center geometry |
| Front / rear track | 1.16 / 1.12 m | wheel center geometry |
| Rear static weight | 51.73% | mass calculation |
| CG height | 336 mm | mass calculation |
| Yaw inertia | approx. 151.9 kg m² | point-mass estimate |
| Wheel radius | 0.2055 m | layout |
| Restricted peak engine power | 62 kW | repository engine estimate |
| Peak wheel power | 55.8 kW | assumes 90% efficiency |
| Tire peak friction | 1.4 | repository design estimate |
| Front brake bias | approx. 73.16% | reference brake model |
| Drag area | 0.80 m² | provisional assumption |
| Downforce | 0 | reference non-aero assumption |

Missing for a calibrated simulator: measured tire force/slip/load/camber
maps, RPM/torque curve, gear and final-drive ratios, shift logic and losses,
differential characteristics, measured inertia and CG, brake torque and
thermal limits, aero coefficients versus speed/ride height, suspension
kinematics, roll stiffness and damping, road grip and actual event course.
The native backend is constant-power, without a measured torque map,
gearbox, rolling loss or detailed suspension. QSS has an idealized gearing
proxy and no lateral load transfer or dynamic tire model. The assumed tire
curve, roll balance and differential are not measured. These differences
mean the lap times are not an apples-to-apples solver validation.

## Initial execution

On the upstream Le Mans Alain Prost kart circuit (1,144.625 m; **not** an
FSAE competition track), using reference commit
`a7423687ee0349aaacdad8c4a0b480bacf63b94a`:

| Backend | Mesh target | Time | Peak speed |
|---|---:|---:|---:|
| Fastest-lap | 4 m | 50.686 s | 128.42 km/h |
| Fastest-lap | 3 m | 50.733 s | 128.65 km/h |
| QSS | 2 m | 54.691 s | 130.41 km/h |
| QSS | 1 m | 54.542 s | 130.64 km/h |

Native results were obtained using the upstream C API (successfully solved
by Ipopt); the 3/4 m results differ by about 0.047 s. QSS has an analytic
circle regression and tire-grip sensitivity test. These estimates establish
that the adapter runs, not that the vehicle can meet these times. Machine-
readable initial outputs are in reference-results.json. Native dependency
compilation was performed locally with CppAD, Lion, TinyXML2 and an Ipopt
library supplied by a CasADi wheel; a portable installer is not included.

## Benchmark extension

This is an independent reference-car CLI, not yet a generalized design
scorer. The next step is to derive parameters for every candidate design
and run both rule-check and simulation on a fixed set of development and
held-out competition-like courses. Minimize lap time only for independently
accepted feasible designs; keep unknown / needs-evidence outcomes explicit.
Compare equal-budget design loops using ordinary CAD constraint solving,
the same constraints numerically, and the same constraints with formal
verification. Use a common held-out compliance adjudicator, paired starts,
identical model/optimizer/budget, and report feasible-design rate, false
acceptances, lap time conditional on feasibility, runtime and repair cost.
An advantage from checking additional rules is coverage, not by itself an
advantage of formal verification.
