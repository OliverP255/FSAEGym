# FSAE-Gym: formally verified Formula SAE design rules

FSAE-Gym checks a Formula SAE car design against the Formula SAE Rules 2027 (v1.0), and
every check has a proof in Lean ([what is proved](#what-is-proved-tested-and-trusted)). It comes with a **reference car**, designed
by an AI agent against the same checks, that passes every rule the checkers decide. The
FSAE-Gym benchmark tasks (judge a rule, repair a faulty car, design part of a car) are built
from this checker and this car.

- **Live demo:** <https://oliverp255.github.io/FSAEGym-demo/>, a replay of Claude Code designing
  parts of the car with the checker in the loop.
- **Benchmark tasks, grader and demo source:** [FSAEGym-demo](https://github.com/OliverP255/FSAEGym-demo).

```
CAD model ──export──► design.json + layout.json ──fsae-check / layout-check (Lean)──► report
                                                         │
                                       every verdict backed by a proof in FsaeProofs/
```

## Scope

FSAE-Gym is narrowed to an **internal-combustion (IC) car with no wings** or other
Aerodynamic Devices. Rules that apply only to electric cars or only to Aerodynamic Devices
are out of scope. Some checks for Aerodynamic Devices are still in the checker and still run.
[docs/rules-not-formalised.md](docs/rules-not-formalised.md) lists the rules in scope that are
not fully formalised, and [docs/rule-status/](docs/rule-status/) goes through the car's
five sections (V, F, T, VE and IC) rule by rule.

## What a verdict means

Each rule is read as a precise statement about the design (a *reading*). For each reading
there is an executable **check**, computed with exact rational arithmetic, and a **statement**
over the real numbers. A Lean proof shows the check decides the statement:

- **pass** is a proof that the reading holds for the exact geometry in the file;
- **fail** is a proof that it does not;
- **undetermined** promises nothing and is never counted as a pass.

Rules the geometry cannot settle (welding, certificates, material tests) are reported as
**needs evidence**, each with the reason. [docs/formal-model.md](docs/formal-model.md) states
exactly what is proved, what is assumed and what is out of scope.

## Coverage

| | |
|---|---|
| rules of the car design sections (V, F, T, VE, IC) | **510**, all Full: every part about the design is decided by a check. 24 of them have no such part, so no check |
| checks | **849** (one rule can have several): frame 64, layout 154, systems 253, details 378 |
| `fsae-check`, the tube frame | 198 rule entries from F.3, F.5, F.6 and V.1 |
| `layout-check`, the whole car | 152 rule entries: layout, cockpit, floor, firewall, aero, bodywork, brakes, steering, fuel, cooling, exhaust, intake, shutdown circuit |
| `systems-check`, lines, fasteners and brackets; brakes; harness, steering, wheels; intake, fuel, exhaust, electrical; attenuator bond, identification, equipment; lines of sight; tilt test; contact with the track | 253 rule entries |
| `details-check`, what the other files do not hold: joints and plates, composites and monocoques, the attenuator and its tests, electronic throttle, pressurised systems, shields, the driver's fit, steering, harness, controls, equipment and markings | 378 rule entries |
| escape hatches | none: no `sorry`, no custom axioms, no `native_decide` (`tools/check_proofs.sh`) |

Every rule in scope appears in every report with a status, so nothing is silently skipped. [docs/rules-covered.md](docs/rules-covered.md) lists each covered rule with its reading.

## The reference car

An internal-combustion car for a USD 20,000 budget: a 61-tube steel frame, a layout of
85 components and 17 points, a low-voltage shutdown circuit, suspension, lines, wiring and fasteners, and a
48-line parts list totalling USD 19,975.45. Its results:

| checker | pass | fail | needs evidence |
|---|---|---|---|
| `fsae-check reference_car/car-frame/design.json` | 60 | 0 | 77 |
| `layout-check` with frame, suspension and circuit | 95 | 0 | 55 |
| `systems-check` with layout, frame and suspension | 117 | 0 | 134 |

Three more are undetermined: V.4.3.4 needs the tyre maker's permitted pressure range, and the simple layout shapes cannot decide
the cockpit openings (T.1.1, T.1.2). With the real parts' shapes (`--parts`) both openings pass and nothing fails. [reference_car/DESIGN.md](reference_car/DESIGN.md)
summarises the design and what is left to settle before building.

[reference_car/README.md](reference_car/README.md) walks through the car's files in the order they
were designed.

## Experimental lap-time simulation

The optional [racing package](racing/README.md) uses the reference car’s mass,
geometry, engine and brake estimates to run Fastest-lap or a Python quasi-steady
centerline solver. These are uncalibrated performance estimates, separate from
the formally verified rule verdicts.

## Quick start

Needs [elan](https://lean-lang.org/install/), which installs the Lean version pinned in `lean-toolchain`, and Python 3 with `pytest` and `jsonschema` for the tests.

```bash
lake build                                                   # checkers and #guard tests (no Mathlib)
lake exe fsae-check reference_car/car-frame/design.json      # the reference frame; --json, --all, --strict
lake exe layout-check reference_car/car-layout/layout.json \
  --frame reference_car/car-frame/design.json \
  --suspension reference_car/car-frame/suspension.json \
  --circuit reference_car/electrical/circuit.json            # the whole car
```

`systems-check` checks lines, wiring, fasteners, brackets, joints, brakes, harness, steering, wheels, powertrain, electrical system, identification and equipment from a `systems.json`: [docs/car-systems.md](docs/car-systems.md).

`details-check` checks how parts are joined, what was tested, the electronics and measured sizes from a details file: [docs/car-details.md](docs/car-details.md). Most of its rules take the file's values as true. The reference car has no details file yet, so these rules are not decided for it.

`layout-check` and `systems-check` take `--parts parts.json`, which describes the CAD of each part, so that the rules are decided on the parts themselves: [docs/real-parts.md](docs/real-parts.md).

## Repository layout

| path | what |
|---|---|
| `Fsae/` | the executable checker: data model, strict JSON reader, well-formedness gate, exact geometry over ℚ. No Mathlib. |
| `Fsae/Rules/` | one module per topic: frame structure, sizes, triangulation, cockpit templates, harness, brakes, steering, fuel, fluids, exhaust, intake, aero, bodywork, shutdown, ... |
| `Fsae/Catalogue.lean` | every rule entry in scope, with its status and the checks that decide it |
| `Fsae/RuleText.lean` | the rule text, generated from `rules/` |
| `FsaeProofs/` | the proofs (with Mathlib): the real-number model (`Real/`), interval bridges (`Bridge/`), each reading's statement and proof (`Rules/`), and `Verified.lean`, which ties the checks that run to the proved ones |
| `FsaeProofs/manifest.json` | generated: the statement, theorem, source location and axioms of every check. The rules of `details-check` are not listed one by one: `Cond.decides` proves all but two of them |
| `MainCheck.lean`, `MainLayout.lean`, `MainSystems.lean`, `MainDetails.lean`, `Main.lean` | the `fsae-check`, `layout-check`, `systems-check`, `details-check` and `fsae-parse` executables |
| `FsaeTest/` | `#guard` tests run by `lake build` |
| `fusion/` | Autodesk Fusion integration: the exporter (`FSAEExport/fsae_export`, Python, Fusion-free core), and scripts to check rules and self-test inside Fusion |
| `reference_car/` | the reference car, and a small sample frame |
| `cad-library/` | CAD parts a design may use, each with a licence that allows publishing it, and the check for that. The parts have their own licences, not this repository's: [CREDITS.md](cad-library/CREDITS.md) |
| `inputs/` | the design brief: supplier catalogue, design estimates and event data the reference car was designed from |
| `rules/` | the design rules extracted from the rulebook, verbatim with rule numbers: `fsae-2027-design-rules.md` (source for `Fsae/RuleText.lean`) and the same as a page |
| `tumlap/` | endurance lap-time simulator with tyre loads and driven wheels, based on TUM's laptime-simulation (LGPL v3); not yet connected to the checkers or the car's files |
| `schema/` | JSON Schema for `design.json` (the Lean parser is the authority) |
| `docs/` | the formal model, every rule covered (generated), the file formats, and building a car in Fusion |
| `tests/python/` | pytest suite, with a stand-in Fusion API (`fake_adsk`) |
| `tools/` | proof hygiene, and generators for the proof manifest, the rule text and the rule index |

## Build and test

```bash
lake build                            # checkers, parser, #guard tests
lake build FsaeProofs                 # every proof (downloads Mathlib; slow the first time)
bash tools/check_proofs.sh            # no sorry or custom axioms; manifest up to date
python3 tools/gen_proof_manifest.py   # regenerate the manifest after changing any Lean source
python3 tools/gen_rule_index.py       # regenerate docs/rules-covered.md and docs/car-details.md
python3 -m pytest                     # 1715 tests; needs pytest and jsonschema
```

## What is proved, tested and trusted

**Proved in Lean** (only the axioms `propext`, `Classical.choice`, `Quot.sound`):

- **Each check is correct.** Every check decides its reading's statement: over the real numbers, or for
  `details-check` over the exact values in the file.
- **Only proved checks run.** `all_checks_verified`, `layout_checks_verified` and
  `layout_frame_checks_verified` (each by `rfl`) show the checks the executables run are
  exactly the proved ones.
- **The gate is exact.** `diagnose_eq_nil_iff`: a design is accepted exactly when it is well-formed.
- **Input assumptions are bounded.** Each moves points by at most 10⁻⁹ mm (`idealise_close`).
  A result that depends on one is marked as such.

**Tested** (`python3 -m pytest`, 1715 tests):

- the numbers that `details-check` works out before it compares them: the way of the cockpit templates (T.1.1, T.1.2), ground clearance under load (V.1.4.1), the shape of the steering wheel's rim (V.3.3.4, IC.9.4.2), how near a brace is to the top of its hoop (F.5.9.4, F.6.3.4), and two totals (V.3.2.5, F.8.7.1). The proof covers the comparison, not the
  calculation. The template search agrees with a separate brute-force search on 180 random cockpits;
- rule checks: mutants of a reference frame, each breaking exactly the rules it names, and
  both sides of every limit;
- the exporter: round trips through the stand-in Fusion API, determinism, and a clear error
  for every tagging mistake;
- the Lean gate against its Python mirror, on hand-made and randomly corrupted designs.

**Trusted, not proved:**

- that each reading fairly states its rule (every report prints the reading in plain words);
- Lean's kernel, compiler and JSON parser, and Mathlib;
- Fusion's API (`fusion/FSAESelfTest` checks it in real Fusion);
- that the design file is the car. Most facts in a details file are measured or chosen by a person, and Lean cannot see
  whether they are true.

## Status

The checkers cover the rules a CAD model can settle across sections F, T, IC, V and VE.
Next: the rest of the 2027 rules in [scope](#scope), starting with the 12 frame entries not yet formalised
and the rules that read certificates.

## Licence

The code and documentation are released under the [MIT licence](LICENSE). The rule text quoted
from the Formula SAE Rules 2027 (in `rules/` and `Fsae/RuleText.lean`, and shorter quotations
elsewhere) is © 2026 SAE International and is not covered by the MIT licence.

`tumlap/` is based on [TUMFTM/laptime-simulation](https://github.com/TUMFTM/laptime-simulation)
and is under the [LGPL v3](tumlap/LICENSE.txt), not the MIT licence. Its track file is from
[OpenLapSim](https://github.com/dstrassera/OpenLapSim) and is under the [GPL v3](tumlap/LICENSE-GPL.txt).
