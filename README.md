# FSAE rules checker

A Formula SAE car, designed in Fusion (by a person or an AI agent), is checked against the rules. The checker covers the tube frame and the rest of the car in the design files: layout, aero, brakes, steering, fluids, and the shutdown circuit. Every verdict is proved correct in Lean.

```
Fusion model ──fsae_export──► design.json ──fsae-check (Lean)──► report ──► text, JSON, audit page
```

- **Rules covered**: the chassis rules of the Formula SAE Rules 2027 (v1.0): sections F.3, F.5, F.6 and V.1, 198 entries. 47 of them are checked from the geometry, through 51 formal readings.
- **Rules not covered**: the rest are listed in every report as "needs evidence" (welding, materials, analysis, parts not in the model) or "not yet formalised", each with the reason.
- **What a verdict means**: a `pass` is a proof that the rule's formal reading holds for the exact geometry in the file, and a `fail` is a proof that it does not. `undetermined` is never a pass.
- **Where to start**: [docs/formal-model.md](docs/formal-model.md) says precisely what is proved, what is assumed and what is out of scope.

## Quick start

```
lake build                                                        # checker, parser, proofs' runtime side
lake exe fsae-check examples/sample-frame.json                # text report; --json, --all, --strict
lake exe layout-check examples/car-layout/layout.json            # car layout rules before the frame exists
lake exe layout-check examples/car-layout/layout.json --frame design.json   # with the frame: bulkhead, helmet rules
PYTHONPATH=fusion/FSAEExport python3 -m fsae_export.check examples/sample-frame.json --audit audit.html
```

In Fusion, build the frame with `fsae_export.drawing` and check it with `fsae_export.check.check_rules(design)`. People can run `fusion/FSAECheck` instead. See [docs/fusion-tagging.md](docs/fusion-tagging.md).

## Layout

| path | what |
|---|---|
| `Fsae/` | the executable checker (the whole car, not only the frame), exact over ℚ, no Mathlib |
| `Fsae/Design.lean`, `Parse.lean`, `StrictJson.lean`, `WellFormed.lean` | data model, strict JSON reader, well-formedness gate |
| `Fsae/Exact/` | exact geometry and rational interval enclosures |
| `Fsae/Rules/` | one check per rule reading: frame, layout, aero, brakes, steering, fluids, shutdown |
| `Fsae/Catalogue.lean` | every rule entry in scope, with its status and the checks for it |
| `Fsae/Idealise.lean` | input assumptions A-FRONT-PLANE and A-LATERAL-PLANE |
| `Fsae/Report.lean`, `MainCheck.lean` | `fsae-check`: text and JSON (format 2) reports |
| `Fsae/Layout.lean`, `Fsae/Rules/Layout.lean`, `MainLayout.lean` | `layout-check`: the car layout (`examples/car-layout/`), its rules and A-PLATE-ON-BULKHEAD |
| `FsaeProofs/` | the proofs (Mathlib): the real-number model (`Real/`), interval bridges (`Bridge/`), each rule's `Spec` and proof (`Rules/`), `Verified.lean`, `Idealise.lean` |
| `FsaeProofs/manifest.json` | generated: every check's spec, theorem, location and axioms (cited by the audit page) |
| `fusion/FSAEExport/fsae_export/` | Python, Fusion-free core: `drawing`, `tagging`, the exporter, `validate` (mirror of the Lean gate), `check` (`check_rules`), `audit` (HTML page) |
| `fusion/FSAEExport/`, `FSAECheck/`, `FSAESelfTest/` | Fusion scripts: export, check the rules, self-test in real Fusion |
| `tools/` | proof hygiene (`check_proofs.sh`), manifest generator, rule text generator |
| `rules/chassis-requirements.md` | the rule text, verbatim with rule numbers (`chassis-rules.html` is the same as a page) |
| `docs/` | `formal-model.md` (what is proved), `design-json.md` (file format), `fusion-tagging.md` (building and checking in Fusion) |
| `schema/design.schema.json` | JSON Schema for design.json (Lean is the authority) |
| `examples/sample-frame.json` | a 27-member sample frame (the reference frame for the rule tests is built by `tests/python/refframe.py`) |
| `tests/python/` | pytest suite, with a stand-in Fusion API (`fake_adsk`) |

## Build and test

```
lake build                            # Fsae, fsae-parse, fsae-check, layout-check, #guard tests
lake build FsaeProofs              # every proof (needs Mathlib; slow the first time)
bash tools/check_proofs.sh            # no sorry/axioms; standard axioms only; manifest up to date
python3 tools/gen_proof_manifest.py   # after changing any Lean source
python3 -m pytest                     # 719 tests; needs pytest and jsonschema
```

## What is proved, tested and trusted

The details are in [docs/formal-model.md](docs/formal-model.md).

**Proved in Lean** (no `sorry`; only `propext`, `Classical.choice`, `Quot.sound`):

- **Each check is correct.** Every check decides its reading's statement over the real numbers: `yes` implies it, `no` refutes it.
- **Only proved checks run.** `all_checks_verified` (by `rfl`) shows the checks `fsae-check` runs are exactly the proved ones.
- **The gate is exact.** `diagnose_eq_nil_iff`: a design is accepted exactly when it is well-formed.
- **Input assumptions are bounded.** Each moves points by at most 10⁻⁹ mm and nothing else (`frontSnap_close`, `lateralSnap_close`, `idealise_close`). A result that depends on one is marked, with its as-exported status.

**Tested** (`python3 -m pytest`, 719 tests):

- **Rules**:
  - mutants of the reference frame, each changing exactly the rules it names;
  - both sides of each limit (0.01–0.02 mm either side for lengths, 1° for angles);
  - margins whose sign agrees with the verdict;
  - the agent's hand-computed margins, which agree with the checker to 10⁻⁶ mm.
- **Exporter**: round trips through the stand-in Fusion API, read exactly by Lean; determinism; every tagging mistake gives a clear error.
- **Lean gate vs Python mirror**: hand-made and randomly corrupted designs get the same verdict from both.
- **Drawing helpers**: every placement path, under each behaviour real Fusion might show.
- **check_rules and the audit page**: provenance and stale-checker warnings, and the page itself.

**Trusted, not proved:**

- Fusion's API, checked by `fusion/FSAESelfTest` in real Fusion;
- Lean's kernel, compiler and JSON parser, and Mathlib;
- that each formal reading fairly reads the rule text. Readings are stated in plain words in every report;
- that the design file is the car.

## Status

Done:

- the export pipeline;
- proofs for all 51 readings;
- the input assumptions;
- `check_rules`, the audit page and the proof manifest;
- the driver template rules (F.5.6.4.a–c, F.5.6.5).

Next:

- triangulation, so that F.5.2.3, F.5.6.2, F.5.6.3, F.6.2.3 and F.6.5.2 can be formalised;
- leaning hoops for F.5.6.4;
- rules that read certificates.
