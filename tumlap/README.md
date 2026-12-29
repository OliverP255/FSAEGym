# Endurance lap-time simulator with tyre loads and rear-wheel drive

Gives the simulated time for the 22 km Formula SAE endurance event, like [`openlap/`](../openlap), but the
load on each tyre is calculated and only the driven wheels accelerate the car. Centre of gravity, wheelbase and
track width therefore affect the time. Its track file is a copy of the one in `openlap/`.
It stands alone for now and does not read the Lean checkers, Fusion models or the car's JSON files.

```bash
pip install -r requirements.txt
python endurance.py                    # the example car
python endurance.py my_car.json
python -m unittest test_endurance
```

| file | what |
|---|---|
| `endurance.py` | sets up the car and track, runs a flying lap and scales it to 22 km |
| `car.py` | TUM's tyre loads, tyre grip and gearbox |
| `lap.py` | TUM's solver: the speed along the track |
| `endurance_track_mis2024.txt` | distance [m] and curvature [1/m] of the centreline, traced from the 2024 Michigan endurance map |
| `example_car.json` | example car |

## Car parameters

| key | meaning |
|---|---|
| `mcar` | mass with driver, kg |
| `gripx`, `gripy` | tyre friction coefficients, longitudinal and lateral |
| `loadEff` | fraction of grip lost per 10 kN of vertical load on the whole car |
| `rtyre` | tyre radius, m |
| `rGearRat`, `reff` | overall gear ratios, driveline efficiency |
| `EngNm`, `EngRpm` | engine torque curve |
| `rho` | air density, kg/m³ |
| `drive` | driven wheels: `RWD`, `FWD` or `AWD` |
| `wheelbase`, `track_front`, `track_rear` | m |
| `rear_weight` | share of the weight on the rear axle |
| `h_cog` | height of the centre of gravity, m |
| `f_roll` | rolling resistance coefficient |
| `driver_margin` | m/s by which the driver stays below the cornering limit |

`setupName` and `mbrk` in the example file are not used.

Wings are not allowed for now, so the aerodynamics are fixed in `endurance.py` and a car file that sets them
(`clt`, `cx`, `afrcar`, `rear_downforce`) is refused. Every car has no downforce, a drag coefficient of 0.83 and a
frontal area of 0.9 m²: the 2003 Monash car without wings, measured in a wind tunnel (Wordley and Saunders,
*Aerodynamics for Formula SAE: Initial design and performance prediction*, SAE 2006-01-0806).

In `example_car.json` the wheelbase, track widths, weight distribution and centre of gravity are the reference
car's. The rest, including mass, grip, `f_roll` and `driver_margin`, are illustrative.

## Limits of the model

- It has not been compared with a real car. The tests only compare it with hand calculations.
- The tyre values are not measured. How much grip falls with load decides whether a higher centre of gravity
  is slower, so tyre data is needed before comparing designs.
- Handling stability is not modelled, so a shorter wheelbase can look faster than it would be.
- Braking is limited by the tyres only. Some traced corners are tighter than a car would take.
- Reliability, fuel, tyre wear and driver changes are not modelled.

## Origin and licence

`car.py` and `lap.py` are from [TUMFTM/laptime-simulation](https://github.com/TUMFTM/laptime-simulation)
(commit `afa0aa7`) by Alexander Heilmeier, Technical University of Munich, described in Heilmeier, Geisslinger
and Betz, *A Quasi-Steady-State Lap Time Simulation for Electrified Race Cars*, EVER 2019,
[doi:10.1109/ever.2019.8813646](https://doi.org/10.1109/ever.2019.8813646). They were modified in December 2026:
cornering speed and acceleration are solved in steps of 0.001 instead of 0.2 m/s and 0.25 m/s², and plotting was
removed. Everything in this folder is under the LGPL v3 ([LICENSE.txt](LICENSE.txt)), which adds permissions to
the GPL v3 ([text](../openlap/LICENSE.txt)), not under the MIT licence of the rest of the repository.
