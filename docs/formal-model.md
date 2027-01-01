# The formal model: what is proved, what is assumed, what is out of scope

This is for a reviewer who wants to know what a `pass` from `fsae-check` actually guarantees. It covers the chain from the CAD model to a verdict, the mathematics each rule is stated in, the input assumptions, and the rules this tool does not settle.

## 1. What a verdict means

Every formalised rule reading is a pair:

- a **check**, `decide : Design → Tri`, computed with exact rational arithmetic in `Fsae/` (no Mathlib, compiled into `fsae-check`);
- a **statement**, `Spec : Design → Prop`, written over the real numbers in `FsaeProofs/`.

Each pair comes with a proof of `Decides (decide d) (Spec d)` for every design `d` (`FsaeProofs/Decides.lean`):

```lean
structure Decides (t : Tri) (P : Prop) : Prop where
  yes : t = .yes → P
  no  : t = .no → ¬P
```

So:

- **pass** (`yes`) means the statement is true of the exact geometry in the file;
- **fail** (`no`) means it is false;
- **undetermined** (`unknown`) promises nothing. The checker returns it when an interval enclosure is too wide to decide, or when a rule is formalised only for a case the design is not in. It is never reported as a pass.

`FsaeProofs/Verified.lean` lists every check with its `Spec` and proof, as `VerifiedRule`s. The theorem `all_checks_verified : verified.map (·.entry) = allChecks` holds by `rfl`, so the list of checks that `fsae-check` runs is exactly the list of proved ones. No check can be added to the binary without a proof.

`VerifiedRule.sound` and `VerifiedRule.refute` state the two directions for any rule in that list.

## 2. The chain from CAD to verdict

```
Fusion model ──fsae_export──► design.json ──parser + gate──► Design ──checks──► report ──► text / audit page
   (trusted)      (tested)                    (proved)                (proved)          (presentation)
```

| step | status |
|---|---|
| Fusion's API reports the model faithfully | **trusted**. Run `fusion/FSAESelfTest` in real Fusion to check the stand-in matches. |
| The exporter turns tagged sketch curves into design.json | **tested** against a stand-in Fusion API (round trips, determinism, every tagging error). Not proved. |
| JSON is read exactly (decimals as fractions) | **trusted**: Lean's JSON parser, plus a strict pre-scan (`Fsae/StrictJson.lean`). |
| The well-formedness gate | **proved**: `diagnose_eq_nil_iff` says the error list is empty exactly when `Design.WellFormed` holds. Every check runs only on a design that passed the gate. |
| Each rule check | **proved**, as in section 1. |
| Margins, measured values, text, the audit page | **presentation**. Values are floating-point approximations for reading. The verdicts are exact. |

The design file is the trust boundary. Every proof is about the design exactly as written in the file, read as exact rationals. Whether that file is the car is outside the proofs.

## 3. The design

`Fsae/Design.lean`, documented for users in `docs/design-json.md`.

- **Units and axes**: millimetres. x forward, y left, z up, and the ground is z = 0.
- **Nodes**: points.
- **Members**: one continuous tube each, as a chain of segments. A segment is a straight `line a b` or a circular `arc a v b` (from `a` through via point `v` to `b`). A member has a role (`mainHoop`, `frontHoopBrace`, …), a material and a section (round or square; outside size and wall).
- **Optional data**: a steering wheel (its outer circle), four wheels, a driver template (section 7) and certificates. The parser accepts certificates, but no rule uses them yet.

**Well-formed** (`Fsae/WellFormed.lean`) means:

- references resolve, ids are unique and every coordinate is in range;
- every member is a smooth, open, non-self-visiting chain (joins turn by at most arcsin 0.001);
- arcs are non-degenerate, and sections and wheels are plausible.

The rules rely on these facts. For example, an arc always has a well-defined circle.

## 4. The geometry, over the reals

`FsaeProofs/Real/Geometry.lean` is the model a reviewer should read. Its docstring is the summary:

- **Line segment**: every point a + t(b − a), 0 ≤ t ≤ 1.
- **Arc**: every point on the circle through a, v, b on v's side of the chord ab, plus a and b.
- **On a tube**: a point lies on a tube if it is within `onTol` = 0.001 mm of a point of the tube's centreline. "An end of X is on Y" in a rule means this.
- **Tube surface**: the union of the cross-section circles of radius od/2, centred on the centreline and normal to its tangent. "Top-most surface", "lowest point" and "rear surface" are suprema or infima of one coordinate over this surface (`supOver`, `topR`, `bottomR`).
- **Side view**: the projection onto the x–z plane. A side-view angle is the angle of the projected tangent. It is exact for straight tubes and for bends in a plane containing y. Other bends give undetermined.

**How the checks stay exact.** Positions are rationals, so lengths, comparisons and dot products are computed exactly. Square roots (tube extremes, distances) are enclosed in rational intervals (`Fsae/Exact/Interval.lean`), and each enclosure is proved to contain the real value (`FsaeProofs/Bridge/`). A comparison is decided only if the interval lies wholly on one side; otherwise the result is undetermined.

**Example**: F.5.8.4, the Main Hoop's inside width at its base.

```lean
def F_5_8_4.Spec (d : Design) : Prop :=
  ∀ m ∈ d.withRole .mainHoop, PairP (m.ends d) (fun p q => 380 ≤ rabs (p.y - q.y) - m.profile.od) False
```

In words: for every Main Hoop member, the lateral distance between its two end nodes, minus one outside diameter, is at least 380 mm. The `False` means a member without two distinct ends fails.

## 5. Readings and statuses

A rule's text often allows more than one formal statement. Each one is a **reading**, named in the report (e.g. F.5.9.5 "3D" and "side view"; F.6.4.6.a "between the hoops" and "at or between the hoops"). A rule's status combines its readings:

| status | meaning |
|---|---|
| pass / fail | every reading agrees |
| depends on interpretation | some readings pass and some fail. Settle it with the officials; the tool does not pick one. |
| undetermined | at least one reading is undecided and none fails |
| warning | a "should" reading fails, where the "must" readings pass (V.1.4.2's 75 mm) |
| needs evidence | geometry cannot settle it: welding, materials, analysis, or things not in the model |
| not yet formalised | geometry could settle it, but no check exists yet |
| information / see sub-rules | definitions and headings |

`fsae-check` exits 0 if no rule fails, 1 if a "must" rule fails, 2 on a usage or file error, and 3 if the design is rejected as not well-formed.

## 6. Input assumptions

CAD exports carry rounding noise of about 10⁻¹³ mm. Some rules are formalised only for exact configurations, such as a hoop lying exactly in a front-view plane. Noise would make those rules undetermined, though the designer drew the exact configuration. The checker never loosens a rule's statement to absorb it. Instead it moves the design's points, by an amount it states and proves, and says so.

1. **Order of checking.** The checker first checks the design exactly as exported. It then checks `idealise d`. A rule's verdict is taken from `idealise d` only if the two differ. Such a rule is reported as `[under A-…; as exported: <status>]`, and every other result is for the exported design. `--strict` (or `check_rules(strict=True)`) turns this off.
2. **A-FRONT-PLANE** (`Fsae/Idealise.lean`, `frontSnap`). If all of a Main Hoop's or Front Hoop's centreline points (nodes and bend via points) lie within 10⁻⁹ mm of one plane x = x0, they are moved onto it, in x only. x0 is the x most of them already have. Nodes are shared, so a tube that ends at a moved node moves with it. `frontSnap_close` proves that only node and via x coordinates change, each by at most 10⁻⁹ mm, and nothing else.
3. **A-LATERAL-PLANE** (`lateralSnap`). This runs after A-FRONT-PLANE. A bend whose via point is within 10⁻⁹ mm of the plane through its ends that contains y has its via point moved onto that plane. Three theorems cover it:
   - `lateralSnap_close`: only via points move, each by at most 10⁻⁹ mm.
   - `idealiseSeg_lateral`: the moved bend lies exactly in that plane.
   - `bendMoves_moved2`: the reported distances are the real ones.
4. **What a result under an assumption means.** `idealise_close` composes the bounds. `VerifiedRule.sound_idealised` and `refute_idealised` state that such a result is a proved verdict about a design within those distances of the exported one.

**Why 10⁻⁹ mm**: it is nine orders of magnitude below any manufacturing tolerance, and four above the rounding observed in exports (about 10⁻¹³ mm). A real misalignment of a micron or more is never absorbed (tested at 1.1 × 10⁻⁹ and 10⁻⁶ mm).

## 7. The driver template

F.5.6.4 to F.5.6.6 refer to the 95th percentile male template. The design may include its three circle centres (`driverTemplate`: hip, shoulder, head). The rule fixes their sizes: 200, 200 and 300 mm.

- **F.5.6.5** checks the spacings: 490 and 280 mm to 0.001 mm, in one side-view plane.
- **F.5.6.4.a and b**: the helmet circle lies **entirely below** an infinite side-view line, every point at least 50 mm from it.
  - For a, the line runs through the **top outer surfaces** of the Main Hoop and the Front Hoop.
  - For b, it runs from the Main Hoop top to the far end of each rearward Main Hoop Brace.
  - Both are formalised only for hoops in front-view planes. A leaning hoop gives undetermined.
- **F.5.6.4.c**: if a Main Hoop Brace runs forward, no point of the helmet circle is behind the Main Hoop's rear surface.
- **Needs evidence**:
  - **F.5.6.6**, where the template sits. The seat, pedals and head restraint are not in the model, so its position is taken from the design.
  - **F.5.6.4**'s "all of the team's drivers". The template stands in for them.

## 8. What is proved, and with what

**Proof files:**

- `FsaeProofs/Rules/*.lean`: the specs and decision proofs for each formalised reading (51 at present).
- `FsaeProofs/Verified.lean`: ties them to the checker.
- `FsaeProofs/Idealise.lean`: the input assumptions.
- `FsaeProofs/Bridge/`: interval and surface enclosures.

**Hygiene.** `tools/check_proofs.sh` builds the proofs and fails on any `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `@[extern]` in the sources. It prints the axioms of the framework theorems and fails on anything beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). It also checks that `FsaeProofs/manifest.json` matches the sources.

**The manifest** is generated from the elaborated `Fsae.verified` term (`tools/gen_proof_manifest.py`). It records, for each check, its spec's name, file, line and source, its theorem, and that theorem's axioms. The audit page cites proofs from it. A source digest marks it stale when any Lean file changes.

## 9. Trusted, not proved

- Fusion's API and the exporter: section 2.
- Lean's kernel, compiler and JSON parser, and Mathlib.
- With `--parts`, the script that writes `parts.json`: each solid is inside its extent and cover, the filled boxes are inside it, the points are on it, and it is where it will be on the car ([real-parts.md](real-parts.md)).
- That each formal reading is a fair reading of the rulebook text. The readings are written in plain words in the report so a person can judge them, and each rule's text is shown beside them.
- That the driver template's placement and the team's drivers are as F.5.6.4 and F.5.6.6 require (needs evidence).
- That the design file is the car. Geometry checks say nothing about welds, material certificates or how the frame is built.

## 10. Out of scope (for now)

- **Not yet formalised in the frame report** (9 rule entries): F.5.2.4 (several tubes in place of a bend), F.5.10.1.c and F.5.10.2 (head restraint mounting, not in the design format), and the vehicle-level dimensions V.1.1.a–c and V.1.4. `layout-check` decides V.1.1.a–c, V.1.4.1 and V.1.4.2 from the whole car (section 11). The catalogue in `Fsae/Catalogue.lean` gives the reason for each.
- **Needs evidence** (77 frame entries): welding and joining, material properties and certificates, structural equivalency, inspection holes, and everything about components that are not frame tubes.
- **Known formalisation limits**, all reported as undetermined:
  - F.5.6.4.a–c with a leaning Main Hoop or Front Hoop;
  - side-view angles of bends not in a plane containing y.
- **Certificates** are parsed and validated, but no rule reads them yet.
- **Car layout**: section 11. It covers only the rules listed there.
- **Rule scope**: `fsae-check` covers F.3, F.5, F.6 and V.1 of the Formula SAE Rules 2027 (v1.0), 198 entries; `layout-check` covers 152 more entries across the car. `systems-check` covers lines, fasteners, brackets, joints, brakes, harness, steering, suspension travel, wheels, powertrain, electrical system, identification and equipment, lines of sight from the driver, the tilt test and contact with the track, 253 entries ([car-systems.md](car-systems.md)). `details-check` covers 199 more from a details file ([car-details.md](car-details.md), section 13). All take their rule text from `rules/fsae-2027-design-rules.md`. Every entry appears in every report, with a status.

## 11. The car layout, before the frame exists

This section describes the layout model and the first layout rules in detail. [rules-covered.md](rules-covered.md) lists every rule the checkers decide, with its reading, generated from the reports.

`layout-check` (`MainLayout.lean`, `Fsae/Layout.lean`) reads a car layout such as `reference_car/car-layout/layout.json`: wheels, the 95th percentile template's side-view centres, components as axis-aligned boxes, and points. It becomes a `Design` with no nodes or members. Only `layoutChecks` run, and each has a proof. `layout_checks_verified` (by `rfl`) ties them to `layoutVerified`, and V.1.2 and V.1.3.2 are the frame checker's own checks. Rules read a box or point only through its `role` and typed fields (`material`, `construction`, `kind`, `covers`), never its name. Rules that need the frame are listed as waiting for it, with what they need.

| rule | reading | statement over |
|---|---|---|
| V.1.2, V.1.3.2 | as for the frame | ℚ |
| V.1.1.c | no point of any box or point is strictly inside a tyre's zone: in side view from 75 mm ahead of to 75 mm behind the outer diameter, laterally between the wheel planes, at every height, wheels straight. Touching the boundary passes. Only drawn items are covered. | ℝ |
| F.8.2.1 | solid steel with thickness ≥ 1.5, solid aluminium ≥ 4.0, or composite (F.8.3, reported undetermined). Thickness is the box's smallest extent. | ℚ |
| F.8.5.7.a | the attenuator's mid-y equals the plate's mid-y, under A-PLATE-ON-BULKHEAD | ℚ |
| F.8.5.7.b | a Standard Honeycomb box is exactly 200 wide (y) and 100 high (z) | ℚ |
| F.8.6.3.a | every point of the pedal box, declared the envelope of full travel and every adjustment, is ≥ 25 mm from every point of the plate's rear (min-x) face | ℝ |
| T.3.4.2.c | highest wheel centre ≤ light z ≤ shoulder circle centre z, and y = 0. "Approximately on the centreline" has no tolerance, so an off-centre light is undetermined. | ℚ |
| T.9.3.1.a | switch y < 0 (driver's right) | ℚ |
| T.9.3.1.c | switch z within the shoulder circle's height, centre ± 100 mm | ℚ |

The shoulder readings were chosen with the team. The strict upper limit for the brake light is the circle centre. The circle's own height gives the master switch its tolerance, so no tolerance is invented.

**A-PLATE-ON-BULKHEAD.** A layout has no Front Bulkhead. F.8.5.7.a is checked against the Anti Intrusion Plate, which covers the bulkhead's outside profile symmetrically. The result is always marked as depending on this assumption, and `--strict` reports it undetermined. The assumption moves no geometry, so nothing is proved about it; it is a stated substitution. It goes away once the layout is checked together with the frame.

| F.8.6.3.c | every point of the pedal box is ≥ 25 mm from every point of every box tagged `nonCrushable` (master cylinders, reservoirs, batteries); undetermined while none is tagged | ℝ |

**With the frame (`layout-check LAYOUT --frame design.json`).** The frame's tubes, steering wheel and certificates join the layout's wheels, template, parts and points. `mergeFrame` uses the layout's wheels and template, and the frame's own are ignored. The frame's input assumptions (A-FRONT-PLANE, A-LATERAL-PLANE) apply as in `fsae-check`. `layoutFrameChecks` adds the following, each proved, tied by `rfl` in `layout_frame_checks_verified`:

| rule | reading | statement over |
|---|---|---|
| F.8.6.3.b | every point of the pedal box is ≥ 25 + od/2 from every point of the centreline of every straight round `frontBulkhead` or `frontBulkheadDiagonal` tube, i.e. ≥ 25 mm from its outside. Bent or square tubes are undetermined. A pass is proved from the gap to the centreline's bounding box; a fail from a verified witness pair. | ℝ |
| F.8.5.6.a | the attenuator box's lowest z ≤ the lowest point of the Lower Side Impact members' bottoms + 175 | ℝ (surface enclosure) |
| F.8.4.3 | with a Standard Honeycomb attenuator, or an outside profile over 400 × 350 (centreline extent + tube size), two opposite corners of the bulkhead (lowest/highest y and z among its nodes) are joined by one `frontBulkheadDiagonal` member, or by two meeting at a node. The diagonal's tube size and 30 kN attachments are not checked, and F.8.4.3.b testing could stand in, so a missing diagonal is undetermined, never a fail. | ℚ |
| F.8.5.7.a | as above, but against the Front Bulkhead's lateral centre (middle of its nodes' y extent), with no assumption | ℚ |
| F.5.6.4.a–c, F.5.6.5 | the frame checker's own checks and proofs, on the layout's template | ℝ |
| T.1.4.4 | the steering wheel's outer circle (every angular position) and every part or point tagged `control` are strictly below the top of the Front Hoop's surface | ℝ |
| T.9.2.1 | the top of every part tagged `lowVoltageBattery` is strictly below the lowest point of the shoulder harness bar's surface (taken as the Shoulder Belt Mount height, with the team). Mounting in the chassis is not checked. | ℝ |
| T.1.5.1 | (a): the seat's lowest point is no lower than (inclusive) the solid of the lowest structural tube under the seat in side view, wherever it lies over the seat's x range. A pass uses the tube's higher end + radius, which covers any straight tube; a fail needs a level tube. (b), a side impact size tube under the seat, is not formalised, so the rule is pass or undetermined, never fail. | ℝ |
| IC.1.2 | every part tagged `airIntake` or `fuelSystem` lies in the Tire Surface Envelope (F.1.14) in side view and in front view (reading chosen with the team): the convex hull of the Main Hoop's solid tube and the tyres (discs in side view, rectangles in front view). A pass is certified per corner by a triangle of points proved to be in the envelope (exact barycentric coordinates); a fail by a line separating the corner from every point of the envelope, bounding the hoop with its proved surface extremes. | ℝ |
| T.9.3.1.b | the distance from the master switch to the Main Hoop's surface is reported; "in proximity" has no number, so the status is needs evidence | – |

These are exact at their limits: T.1.5.1.a's "no lower than" is inclusive, so a seat exactly on a level tube's top passes. Export rounding (a tube 6e-14 mm off level) can leave a seat exactly at the limit undetermined, never passed or failed wrongly.

**Where layout.json comes from.** The Fusion model is the source. `layout.py build()` draws the layout as named bodies, tagged in attribute group `fsae` (`layout` = box, point, wheel or template, plus the typed fields). `layout.py export()` reads them back with `fsae_export.layout_export`, taking geometry from each body's bounding box, so a moved or resized body is what gets checked. It writes `"source": "fusion"`. Running `python3 layout.py` writes the script's own layout (`"source": "layout.py"`), as a seed before drawing, and refuses to overwrite a Fusion export without `--force`. Like the frame exporter, this export is trusted, not proved. Its only change is rounding to 1e-6 mm.

The layout's gate (min ≤ max, ±10 m bounds, at most one box or point per role, plus the frame gate for wheels and template) is not relied on by any proof. Every layout check is proved correct for every `Design`.

## 12. Adding a rule

1. Write the check, a `CheckEntry` with `decide`, `explain` and a plain-words `statement`, in `Fsae/Rules/`. Add it to `allChecks` in `Fsae/Catalogue.lean`, and remove the rule's catalogue row.
2. Write its `Spec` over the reals and prove `Decides`, in `FsaeProofs/Rules/`.
3. Append it to `verified` in `FsaeProofs/Verified.lean`. `all_checks_verified` fails to compile until the two lists match.
4. Add mutants and boundary tests in `tests/python/test_rules.py`. Each mutant names exactly the rules whose verdict must change.
5. Run `lake build FsaeProofs`, `python3 tools/gen_proof_manifest.py`, `bash tools/check_proofs.sh` and `python3 -m pytest`.

## 13. Car details

`details-check` (`MainDetails.lean`, `Fsae/Details.lean`, `Fsae/DetailChecks.lean`) reads a details file ([car-details.md](car-details.md)) with the layout and the frame. The file is a list of named sections, each a list of items with number, word and yes or no fields.

**One proof for 376 of the 378 entries.** Each rule is written as a formula (`Cond`): comparisons of fields, "every item of this section", "some item", and, or, not. `Cond.Holds` gives the formula its meaning, in exact rational numbers, and `Cond.eval` computes it. `Cond.decides` proves, by induction on the formula, that an answer of yes means the formula holds and an answer of no means it does not. A new rule needs no new proof. A missing section or field, or the word `other`, makes the parts that read it undetermined.

**Numbers worked out first.** Some conditions compare a number that code works out from the file and the drawing (`Expr.calc` and `Expr.car`, in `Fsae/Rules/Details/Measures.lean`): the way of the cockpit templates (T.1.1, T.1.2), ground clearance under load (V.1.4.1), the shape of the steering wheel's rim (V.3.3.4, IC.9.4.2), how near a brace is to the top of its hoop (F.5.9.4, F.6.3.4), and two totals (V.3.2.5, F.8.7.1). `Cond.decides` covers the comparison. What the number is, is that code's own definition, so these calculations are tested, not proved.

**The cockpit templates.** Each template moves in one direction (down for T.1.1, forward for T.1.2) and is free in one other. Between two neighbouring ends of obstacles nothing changes, so the search keeps, step by step, the intervals the template can be in, and follows them from step to step. It therefore finds a way if there is one. The obstacles are boxes from the details file, and walls taken from the frame keep the template from going round the car. `tests/python/test_details_geometry.py` compares it with a brute-force search on 180 random cockpits.

**Two rules on geometry.** V.2.1.2 (head and hands in a rollover) and T.1.3.1 (hips inside the Major Structure) ask whether a ball lies in the convex hull of the frame's tube ends. Yes is proved by points round the ball whose own hull contains it, each shown to be in a tetrahedron of tube ends by exact weights. No is proved by a direction in which the ball reaches past everything drawn. The search uses floating point; what it finds is checked in exact arithmetic, so a wrong guess can only give undetermined.

**The file's format comes from the rules.** `Cond.uses` collects every field the rules read. The reader accepts those and no others, so a misspelt field is refused and a field that no rule reads cannot exist.

**What a pass means.** The formula holds for the values in the file. Lean cannot see whether a value is true of the car. Where the rulebook gives no number or says "approximately", the reading names the number used, and the pages in [rule-status/](rule-status/) list them.

**Exempt parts.** `exempt` in a rule names the part that is not about the design, such as a document or an official's approval. `details-check --rules` prints it.
