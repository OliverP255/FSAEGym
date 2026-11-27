# FSAE chassis checker

Goal: let an AI design a Formula SAE chassis in Fusion, and prove in Lean whether the design meets the rules.

This repository currently contains the first stage:

```
Fusion model ──FSAEExport──► design.json ──chassis-parse (Lean)──► ValidDesign
```

`chassis-rules.html` is the rulebook extract the later stages formalise.

## Layout

| path | what |
|---|---|
| `Chassis/Design.lean` | the `Design` data model (nodes, members as line/arc chains, wheels, steering wheel, certificates) |
| `Chassis/WellFormed.lean` | `Design.WellFormed`, `diagnose`, and the proof `diagnose_eq_nil_iff` |
| `Chassis/StrictJson.lean` | pre-scan: duplicate keys, escaped keys, oversized numbers, nesting depth, size |
| `Chassis/Parse.lean` | strict JSON → `Design` → `ValidDesign` |
| `Chassis/Canonical.lean` | prints a parsed design with exact fractions (for tests) |
| `Main.lean` | `chassis-parse` command |
| `ChassisTest/` | compile-time `#guard` tests |
| `fusion/FSAEExport/` | Fusion script plus the `fsae_export` Python package: `drawing` (draw tubes and circles from mm, any plane), `tagging`, `fusion_adapter` (export, dry run), `joints` (tube-end checks), `validate` (Python mirror of the Lean checker) |
| `fusion/FSAESelfTest/` | run once in real Fusion: checks the exporter, probes which placement methods work, and checks a tilted frame drawn with the helpers |
| `tests/python/` | pytest suite, including a stand-in `adsk` package |
| `docs/design-json.md` | the file format |
| `docs/fusion-tagging.md` | how to build and export a chassis in Fusion (for the AI agent) |
| `schema/design.schema.json` | JSON Schema for the shape (Lean is the authority) |
| `examples/sample-frame.json` | a 27-member sample frame |
| `examples/agent-frame/` | the AI agent's 30-member frame: `original/` as it first produced it, `chassis_spec.py` reworked on the drawing helpers |

## Build and test

```
lake build                     # library, chassis-parse, and the #guard tests
lake exe chassis-parse examples/sample-frame.json
lake exe chassis-check examples/frame-v2/design.json            # every rule; --json, --strict, --all
PYTHONPATH=fusion/FSAEExport python3 -m fsae_export.check examples/frame-v2/design.json   # plus the audit page
python3 tools/gen_proof_manifest.py   # after changing a proof: regenerate ChassisProofs/manifest.json
python3 -m pytest              # needs pytest and jsonschema; builds chassis-parse itself
```

## What is proved, tested, and trusted

**Proved in Lean** (no `sorry`; standard axioms only):

- `diagnose_eq_nil_iff`: the error list is empty exactly when `WellFormed` holds.
  - The only way to obtain a `ValidDesign` is through that list, so a reported error and the gate can never disagree.
- The fast separation test is equivalent to the definition (`separatedFast_iff`).
- Every enum's string form round-trips (`*.ofString?_toString`).
- Lemmas later rule proofs can use, such as segment node indices being in range.

**Tested** (`python3 -m pytest`, 632 tests):

- **Round trips**: 150 random frames plus the sample, exported through the stand-in Fusion API and parsed by Lean. Every number Lean reads equals the exporter's value exactly, compared as fractions.
- **Determinism**: shuffling entity order gives byte-identical output. Drawing every curve backwards gives the same nodes, members and segment order. Only arc `via` points move, by float noise under 10⁻⁹ mm.
- **Lean vs Python**: the Lean checker and its Python mirror give the same verdict on every design in `test_lean_checker.py`, about 680 hand-made and randomly corrupted. `tests/python/long_fuzz.py` runs 4,000 more and found no disagreement.
- **Boundaries**: tests pin every limit and tolerance on both sides.
- **Exporter errors**: 50 tests cover tagging mistakes.
- **Drawing helpers**: every placement path is exercised against the stand-in, under each behaviour real Fusion might show: off-plane sketch points kept, dropped or refused; construction planes misplaced; direct modelling allowed or not. Each test checks the tube lands exactly or nothing is left behind. The reworked agent frame builds clean in strict mode, and Lean accepts it.
- **Joint checks**: boundaries tested at 0.001 mm, 1 mm and the touching distance, for lines and arcs. A regression test confirms the agent's original frame gets exactly two warnings, for the side-impact diagonals 2.5 mm off the lower tubes.
- **Self-test**: the whole Fusion self-test runs against the stand-in, so a failure in real Fusion points at a real API difference.

**Trusted, not verified here:**

- The real Fusion API behaving as the stand-in does, especially sketches, fillets and construction planes. Run `fusion/FSAESelfTest` once in Fusion to check.
- Python's `repr(float)` being the shortest round-tripping decimal.
- Lean's `Json.parse`, its compiler and kernel.
