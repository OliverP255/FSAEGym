# Endurance lap-time simulator with tyre loads and rear-wheel drive

Gives the simulated time for the 22 km Formula SAE endurance event. The load on
each tyre is calculated and only the driven wheels accelerate the car, so centre of gravity, wheelbase and track
width affect the time.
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
| `m` | mass with driver, kg |
| `mux`, `muy` | tyre friction coefficients at zero load, longitudinal and lateral |
| `dmux_dfz`, `dmuy_dfz` | change of `mux` and `muy` per newton of load on one tyre (negative) |
| `tyre_radius` | m |
| `gear_ratios` | overall ratios, engine speed / wheel speed, first gear first |
| `engine_torque`, `engine_rpm` | torque curve, Nm at each engine speed; the last speed is the rev limit |
| `topology` | driven wheels: `RWD`, `FWD` or `AWD` |
| `wheelbase` | m |
| `sf`, `sr` | front and rear track width, m |
| `rear_weight_share` | share of the weight on the rear axle, 0 to 1 |
| `h_cog` | height of the centre of gravity, m |

`m`, `mux`, `muy`, `dmux_dfz`, `dmuy_dfz`, `topology`, `sf`, `sr` and `h_cog` are TUM's names. TUM has no
parameter for the others; `endurance.py` converts them.

These values are fixed in `endurance.py` for every car, and a car file that sets one is refused:

| key | fixed at | meaning |
|---|---|---|
| `rho_air` | 1.2 kg/m³ | air density |
| `eta_g` | 0.9 | driveline efficiency |
| `f_roll` | 0.02 | rolling resistance coefficient |
| `vel_subtr_corner` | 0.5 m/s | how far the driver stays below the cornering limit |

`carName` is only a label and does not affect the result.

Wings are not allowed for now, so the aerodynamics are fixed in `endurance.py` and a car file that sets them
(`c_w_a`, `c_z_a_f`, `c_z_a_r`) is refused. Every car has no downforce, a drag coefficient of 0.83 and a
frontal area of 0.9 m²: the 2003 Monash car without wings, measured in a wind tunnel (Wordley and Saunders,
*Aerodynamics for Formula SAE: Initial design and performance prediction*, SAE 2006-01-0806).

In `example_car.json` the wheelbase, track widths, weight distribution and centre of gravity are from the reference car.
`mux`, `muy`, `dmux_dfz`, `dmuy_dfz` and `tyre_radius` are for its tyre, the Hoosier
18.0x6.0-10 R20, from the data in [`inputs/`](../inputs/README.md#tyre-grip-data). The rest, including mass, are illustrative.

To get the grip values from `inputs/wheels_tyres.csv` and `inputs/estimates_design.csv`:

- `muy = E-ROAD * (rig_mu_y - 0.667 * rig_mu_y_per_kn)` = 1.92
- `dmuy_dfz = E-ROAD * rig_mu_y_per_kn / 1000` = -0.000228
- `mux` = 1.63 and `dmux_dfz` = -0.000147, the same way from `rig_mu_x` and `rig_mu_x_per_kn`

## Limits of the model

- It has not been compared with a real car. The tests only compare it with hand calculations.
- Tyre grip was measured on a test machine. The step down to road grip (`E-ROAD`) is an estimate and has a large
  effect on the time.
- Handling stability is not modelled, so a shorter wheelbase can look faster than it would be.
- Braking is limited by the tyres only. Some traced corners are tighter than a car would take.
- Reliability, fuel, tyre wear and driver changes are not modelled.

## Origin and licence

`car.py` and `lap.py` are from [TUMFTM/laptime-simulation](https://github.com/TUMFTM/laptime-simulation)
(commit `afa0aa7`) by Alexander Heilmeier, Technical University of Munich, described in Heilmeier, Geisslinger
and Betz, *A Quasi-Steady-State Lap Time Simulation for Electrified Race Cars*, EVER 2019,
[doi:10.1109/ever.2019.8813646](https://doi.org/10.1109/ever.2019.8813646). They were modified in December 2026:
cornering speed and acceleration are solved in steps of 0.001 instead of 0.2 m/s and 0.25 m/s², and plotting was
removed.

`endurance_track_mis2024.txt` is from [OpenLapSim](https://github.com/dstrassera/OpenLapSim), traced from the 2024
Michigan endurance map, and is under the GPL v3 ([LICENSE-GPL.txt](LICENSE-GPL.txt)). Everything else in this folder
is under the LGPL v3 ([LICENSE.txt](LICENSE.txt)), which adds permissions to the GPL v3. Neither is under the MIT
licence of the rest of the repository.
