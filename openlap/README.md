# Endurance lap-time simulator

Gives one number for how fast a car is: its simulated time for the 22 km Formula SAE endurance event.
It stands alone for now and does not read the Lean checkers, Fusion models or the car's JSON files.

```bash
pip install -r requirements.txt
python endurance.py                    # the example car
python endurance.py my_car.json
python -m unittest test_endurance
```

| file | what |
|---|---|
| `endurance.py` | runs a flying lap and scales it to 22 km |
| `AccEnvCalc.py` | the car's acceleration, braking and cornering limits at each speed |
| `LapTimeSimCalc.py` | the speed along the track within those limits |
| `endurance_track_mis2024.txt` | distance [m] and curvature [1/m] of the centreline, traced from the 2024 Michigan endurance map |
| `example_car.json` | example 600 cc car; the values are illustrative, not the reference car's |

## Car parameters

| key | meaning |
|---|---|
| `mcar` | mass with driver, kg |
| `clt`, `cx`, `afrcar` | downforce coefficient, drag coefficient, frontal area in m² |
| `mbrk` | maximum braking torque, Nm |
| `gripx`, `gripy` | tyre friction coefficients, longitudinal and lateral |
| `loadEff` | fraction of grip lost per 10 kN of vertical load |
| `rtyre` | tyre radius, m |
| `rGearRat`, `reff` | overall gear ratios, driveline efficiency |
| `EngNm`, `EngRpm` | engine torque curve |
| `rho` | air density, kg/m³ |

## Limits of the model

The car is a point mass. Centre of gravity, wheelbase and track width have no effect, and all four tyres
are assumed to drive. Some traced corners are tighter than a car would take. Reliability, fuel, tyre wear
and driver changes are not modelled.

## Origin and licence

`AccEnvCalc.py` and `LapTimeSimCalc.py` are from
[OpenLapSim](https://github.com/dstrassera/OpenLapSim) by Davide Strassera, through the fork
[bohlinz/OpenLapSim](https://github.com/bohlinz/OpenLapSim) at commit `7d98f48`, which was modified in
December 2026 (exact cornering-speed solve, banked corners, standing starts). The rest was written or
adapted for FSAE-Gym in December 2026. Everything in this folder is under the GPL v3
([LICENSE.txt](LICENSE.txt)), not the MIT licence of the rest of the repository.
