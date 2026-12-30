# Engine systems

Intake, exhaust, fuel tank, filler neck, fuel pump canister and catch cans, designed as solids on the engine model.

```bash
python3 engine_systems.py             # volumes, lengths, restrictor
python3 engine_systems.py --export    # also writes the parts as STEP files
```

Needs `build123d`. mm; the car's axes. `../car-assembly/` puts the same solids in the whole car.

| part | what |
|---|---|
| restrictor | 6061, 20.0 mm throat (IC.2.4.3), 28 mm inlet, 13 degree cone to 42.8 mm; its flange is cut away beside the two middle runners |
| plenum | 120 x 2 mm aluminium tube with dished ends, 3.2 L, above the engine |
| runners | four 50 x 2 mm tubes on one flange plate, bell mouths inside the plenum, 177 mm long to the throttle bodies' mouths; strapped to two cam cover bolts (IC.2.2.1) |
| throttle body, filter | bought; they stand on the restrictor, tilted 20 degrees |
| exhaust | four 35 x 1.2 mm stainless primaries into one collector, a link pipe under the engine and up the right side, a packed silencer on two hangers |
| fuel tank | 7.8 L, 2 mm 5052 with two baffles, on two rubber-lined saddles from the Main Hoop's base tube |
| filler neck | 35 mm inside, clear sight tube 129 mm long (IC.5.4.3), cap at z 600 |
| fuel pump | Walbro GSS340 in-tank pump (39.5 x 127 mm, community CAD) in a 66 mm canister, joined to the tank by an O-ring spigot; the regulator is on its rear end, with both ports facing up |
| catch cans | coolant and engine oil, each on a bracket behind the Main Hoop |

## Not settled

- The primaries are 316 to 660 mm long: they follow the space, not a tuned length.
- Port, stud and cam cover bolt positions come from a community engine model. Measure the bought engine first.
- Wall thicknesses are ESTIMATE where no rule sets them. No flow, heat or strength was calculated.
