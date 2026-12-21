# Examples: the reference car

The reference car is a Formula SAE 2027 internal-combustion car for a USD 20,000 parts budget.
It was designed by an AI agent from the brief in [`inputs/`](../inputs/README.md), with the
checkers in the loop, and it passes every rule they decide (0 fails). The FSAE-Gym tasks are
built from it.

Coordinates throughout: mm; x forward, y left, z up; ground at z = 0; Main Hoop at x = 0.

The folders follow the order the car was designed in:

| step | folder | what | checked by |
|---|---|---|---|
| 1 | [`parts-selection/`](parts-selection/) | check every catalogue part against the rules about parts, then choose a tier per category to fit the budget (`usd-20000/parts_list.csv`, USD 19,984.52) | `check_parts.py` |
| 2 | [`car-layout/`](car-layout/) | place the wheels, driver template and every component as a tagged box or point (`layout.json`) | `layout-check` |
| 3 | [`car-frame/`](car-frame/) | the 4130 tube frame drawn around the layout (`design.json`), suspension, steering, brakes and mass | `fsae-check`, `layout-check --frame --suspension` |
| 4 | [`electrical/`](electrical/) | the low-voltage shutdown circuit as a netlist (`circuit.json`) | `layout-check --circuit` |

`sample-frame.json` is a separate, small 27-member frame used in the documentation and tests.

## Check the whole car

```bash
lake build
lake exe fsae-check examples/car-frame/design.json
lake exe layout-check examples/car-layout/layout.json \
  --frame examples/car-frame/design.json \
  --suspension examples/car-frame/suspension.json \
  --circuit examples/electrical/circuit.json
```

Add `--all` to list every rule entry, including those that need evidence, and `--json` for
the machine-readable report.

## Rebuild the outputs

These scripts read only `inputs/` and the files before them in the table:

```bash
python3 examples/parts-selection/check_parts.py                    # parts_rule_check.{csv,md}
python3 examples/parts-selection/select_parts.py --budget 20000    # usd-20000/
python3 examples/car-layout/layout.py                              # layout.json
python3 examples/car-frame/mass.py                                 # mass, weight split, CG height
python3 examples/car-frame/suspension_json.py                      # suspension.json
```

The frame itself is drawn in Autodesk Fusion by `car-frame/frame.py` and exported to
`design.json`; see [car-frame/README.md](car-frame/README.md) and
[docs/fusion-tagging.md](../docs/fusion-tagging.md).
