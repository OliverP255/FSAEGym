# Examples: the reference car

The reference car is a Formula SAE 2027 internal-combustion car for a USD 20,000 parts budget.
It was designed by an AI agent from the brief in [`inputs/`](../inputs/README.md), with the
checkers in the loop, and it passes every rule they decide (0 fails). The FSAE-Gym tasks are
built from it.

Coordinates throughout: mm; x forward, y left, z up; ground at z = 0; Main Hoop at x = 0.

The folders follow the order the car was designed in:

| step | folder | what | checked by |
|---|---|---|---|
| 1 | [`parts-selection/`](parts-selection/) | check every catalogue part against the rules about parts, then choose a tier per category to fit the budget (`usd-20000/parts_list.csv`, USD 19,975.45) | `check_parts.py` |
| 2 | [`car-layout/`](car-layout/) | place the wheels, driver template and every component as a tagged box or point, in Fusion (`layout.json`) | `layout-check` |
| 3 | [`car-frame/`](car-frame/) | the 4130 tube frame drawn around the layout (`design.json`), suspension, steering, brakes and mass | `fsae-check`, `layout-check --frame --suspension` |
| 4 | [`electrical/`](electrical/) | the low-voltage shutdown circuit as a netlist (`circuit.json`) | `layout-check --circuit` |
| 5 | [`car-systems/`](car-systems/) | lines, hoses and wiring, suspension links and their loads, critical fasteners, brackets, brakes, and the specification of every other part (`systems.json`) | `systems-check` |
| 6 | [`car-corners/`](car-corners/) | detailed design of the made parts at each wheel, as solids: hubs, uprights and rotors | clearance and stress scripts; the bolts and wheel data go through `systems-check` |
| 7 | [`car-drivetrain/`](car-drivetrain/) | engine and differential mounts, sprockets, chain guard, half shafts, as solids | strength and clearance in `drivetrain.py` |
| 8 | [`car-engine/`](car-engine/) | intake, restrictor, exhaust, fuel tank and filler, pump canister, catch cans, as solids | clash check in `car-assembly/` |
| 9 | [`car-suspension/`](car-suspension/) | wishbones, pushrods, rockers and their brackets, as solids | bending check in `suspension_parts.py` |
| 10 | [`car-controls/`](car-controls/) | steering column, rack beam, hand levers, switch panel and pedal box, as solids | strength and travel in `controls.py` |
| 11 | [`car-body/`](car-body/) | bodywork, nose, side pod, firewalls, floor, head restraint and small mounts, as solids | clash check in `car-assembly/`, `layout-check --parts` |
| 12 | [`car-assembly/`](car-assembly/) | the whole car as solids, with makers' and community part CAD where there is some (`parts.json`, `fit.md`) | clash check in `build.py`; `layout-check --parts` |

`sample-frame.json` is a separate, small 27-member frame used in the documentation and tests.

## Check the whole car

```bash
lake build
lake exe fsae-check reference_car/car-frame/design.json
lake exe layout-check reference_car/car-layout/layout.json \
  --frame reference_car/car-frame/design.json \
  --suspension reference_car/car-frame/suspension.json \
  --circuit reference_car/electrical/circuit.json
```

Add `--parts reference_car/car-assembly/parts.json` to decide the rules on the real parts' own shapes instead of their layout
boxes. The two cockpit templates (T.1.1, T.1.2) need it, because the body panels slope.

Add `--all` to list every rule entry, including those that need evidence, and `--json` for
the machine-readable report.

## Rebuild the outputs

These scripts reproduce the committed files exactly, from `inputs/` and the files before them:

```bash
python3 reference_car/parts-selection/check_parts.py                    # parts_rule_check.{csv,md}
python3 reference_car/parts-selection/select_parts.py --budget 20000    # usd-20000/
python3 reference_car/car-frame/suspension_json.py                      # car-frame/suspension.json
python3 reference_car/car-systems/systems.py                            # car-systems/systems.json
python3 reference_car/car-frame/mass.py                                 # prints mass, weight split, CG height
python3 reference_car/car-assembly/build.py                             # car-assembly/ parts.json, fit.md, pictures (needs the part CAD)
```

The layout and the frame are CAD models in Autodesk Fusion, exported to `layout.json` and
`design.json`:

- `car-layout/layout.py` draws the starting layout in Fusion (`layout.build()`). The car's
  layout was then edited in CAD and exported (`layout.export()`); see
  [docs/car-layout-cad.md](../docs/car-layout-cad.md). Run outside Fusion, `layout.py` writes
  only the starting layout, over `layout.json`.
- `car-frame/frame.py` draws the frame; see [car-frame/README.md](car-frame/README.md) and
  [docs/fusion-tagging.md](../docs/fusion-tagging.md).
