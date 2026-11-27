# Building a chassis in Fusion for export

This guide is for the AI agent driving Fusion through MCP, and for people.

**Short version**: draw every tube with `drawing.draw_tube`, check the export with `check_design`, then check the rules with `check_rules` (section 7).

## Units

| where | unit |
|---|---|
| the `drawing` helpers (all arguments) | **millimetres** |
| `tagging` helpers (`od_mm`, `wall_mm`, `width_mm`) | millimetres |
| the Fusion API (`Point3D`, radii) | centimetres (Fusion's internal unit) |
| `design.json` | millimetres |

If you only use the `drawing` helpers you never touch centimetres. Axes are x forward, y left, z up.

## 1. Set up

```python
import sys; sys.path.insert(0, r"<repo>/fusion/FSAEExport")
from fsae_export import drawing
design = drawing.new_design()            # new parametric document, or use an existing Design
drawing.set_vehicle(design, "IC")        # or "EV"
```

## 2. Draw tubes

```python
drawing.draw_tube(design, "MH",
                  [(0, -250, 100), (0, -250, 1150), (0, 250, 1150), (0, 250, 100)],
                  fillets_mm=100, role="mainHoop")
drawing.draw_tube(design, "MHB_R", [(0, -250, 1030), (-650, -200, 260)], role="mainHoopBrace")
drawing.draw_tube(design, "SID_R", [(50, -247.5, 100), (950, -202.5, 390)], role="sideImpactDiagonal")
```

One call draws the centreline, fillets the bends, tags it, and returns the curves.

### Points and fillets

- **Points**: polyline vertices in mm.
- **`fillets_mm`**: one of
  - `None` (a straight tube; interior points must lie on the line);
  - one radius for every bend;
  - a list with one entry per interior point (a radius, or `None` where the tube passes straight through).
- **Sharp corners are errors.** One member is one piece of tubing. Give a fillet radius, or end the member and start another.
- **Bends must be in one plane.** A bent tube's points must be coplanar. Straight runs with collinear split points can go anywhere.

### Section

Use one of:
- **No size given**: the size rule F.3.2.1 requires for the role. A bent `sideImpactUpper` gets size D.
- **`size="A" | "B" | "C" | "D"`**: a preset tube.
- **`od_mm=..., wall_mm=...`**: explicit dimensions.

Presets and role sizes are for round steel tube only. They're chosen to meet the F.3.4.1 minimums:

| size | tube (mm) |
|---|---|
| A | 25.4 × 2.4 |
| B | 25.4 × 1.65 |
| C | 25.4 × 1.25 |
| D | 35 × 1.2 |

They deliberately don't copy the rulebook's "example sizes" column, because two of those fail its own table:
- Size B, 25.4 × 1.6 mm, has a moment of inertia of 8508.8 mm⁴, under the 8509 minimum.
- Size D, 1.375 in, is 34.925 mm, under the 35 mm minimum outside diameter.

Roles are listed in `docs/design-json.md`. `nonStructural` has no required size, so it needs explicit `od_mm`/`wall_mm`. Aluminium also needs explicit sizes, plus an SES equivalency calculation (F.3.5).

### Joints

Where tubes meet, put the ends exactly on the other tube's centreline. Either share an end point with that tube, or land on its straight or curved run (a T-junction). See section 5 for what the checks report otherwise.

### Before anything is drawn

Arguments are checked first. A bad member id, a role with no size, fillets that don't fit, a sharp corner or a non-planar bend raises `DrawError` (a `ValueError`) and draws nothing. Each member id may be used once per design.

## 3. Draw the steering wheel, wheels and driver template

```python
drawing.draw_steering_wheel(design, (800, 0, 540), normal=(-0.94, 0, 0.342), outer_radius_mm=135)
for pos, c in (("FL", (1330, 600, 228.6)), ("FR", (1330, -600, 228.6)),
               ("RL", (-300, 575, 228.6)), ("RR", (-300, -575, 228.6))):
    drawing.draw_wheel(design, pos, c, axis=(0, 1, 0), radius_mm=228.6, width_mm=177.8)
```

- **Steering wheel**: the circle traced by the outer edge of the rim, in the rim's plane.
- **Tyres**: the outer circle in the wheel's centre plane. `axis` is the axle direction.
- **Wheel count**: tag all four wheels or none.

```python
drawing.draw_driver_template(design, hip_xz=(487.5, 200), back_angle_deg=40, neck_angle_deg=15)
```

- **Driver template**: the F.5.6.5 template (95th percentile male), as three tagged circles in the side-view plane `y = y_mm` (default 0). `hip_xz` is the hip centre. The two angles are the back line (hip to shoulder) and the neck line (shoulder to head), measured from vertical, positive leaning rearward.
- **Where to put it** (F.5.6.6): seat in its rearmost position, hip on the seat bottom, shoulders against the seat back, head within 25 mm of the head restraint, pedals in their most forward position. The checker cannot see the seat or pedals, so F.5.6.6 is listed as needing evidence. So is F.5.6.4's "all of the team's drivers": the template stands in for them.
- **What it is checked against**:
  - F.5.6.4.a: the helmet circle is at least 50 mm below the line from the top of the Main Hoop to the top of the Front Hoop.
  - F.5.6.4.b: the same, for the line from the top of the Main Hoop to the far end of each rearward Main Hoop Brace.
  - F.5.6.4.c: if a Main Hoop Brace runs forward, no part of the helmet circle is behind the Main Hoop's rear surface.
  - F.5.6.5: the template's dimensions.

  Tops are the top outer surfaces. Each line is taken as infinite, and the whole circle must lie below it.
- **Limitation**: F.5.6.4 is formalised for hoops in front-view planes (vertical in side view). A leaning Main Hoop or Front Hoop gives "undetermined", never a false pass.

## 4. Tilted tubes: how placement works

Fusion sketches are planar. On the first agent run, both `Sketch.transform` and construction points made from coordinates failed in a parametric design. The helpers try three methods, in this order, and keep the first that works:

| method | how | design stays parametric |
|---|---|---|
| `sketch3d` | sketch on the XY plane, points given off the plane | yes |
| `planes` | offset planes from the origin planes → construction point where three planes meet → plane through three points → sketch | yes (adds hidden construction features) |
| `direct` | sketch moved with `Sketch.transform` | **no**: needs a direct-modelling design. Converting discards the timeline, so this is only used with `allow_direct=True` |

**Verification:** after drawing, every curve's end points and every fillet are read back from Fusion and compared with the plan to 1e-5 mm. A tube that landed anywhere else is deleted and the next method is tried. If none works, `DrawError` lists what each method reported, and the design is left as it was.

**Choosing a method:** force one with `placement="planes"`. The method that worked last is tried first for the next tube.

`fusion/FSAESelfTest` reports which methods your Fusion version supports.

## 5. Check without writing

```python
from fsae_export.fusion_adapter import check_design, export_design
report = check_design(design)           # every export check; nothing is written; never raises for design problems
print(report.text())                    # "OK: ..." / "FAIL: ...", then one line per error and warning
```

**Errors** (export refuses):
- the Lean well-formedness rules: smooth unbranched members, sizes and coordinates in range, unique ids, and so on;
- any problem with the tags;
- tube ends 0.001–0.5 mm from another tube end;
- a tube end 0.001–1 mm from another tube's centreline: a near miss, so put it on the centreline.

**Warnings** (export goes ahead):
- a tube end touching another tube but more than 1 mm off its centreline. The checker will not count them as joined, which matters later for triangulation and node rules.
- a free end, which touches no other tube.

Pass `strict=True` to `check_design` or `export_design` to treat warnings as errors. An AI loop should use strict mode.

## 6. Export

```python
warnings = export_design(design, r"<path>/design.json", strict=True)
```

- On any problem, `ExportError.problems` lists every issue and nothing is written.
- The exporter re-reads its own output and checks it again before returning.
- Then run `lake exe chassis-parse design.json` for Lean's verdict.
- `python -m fsae_export.validate design.json [--strict]` runs the Python mirror of Lean's checks plus the joint checks on any file.

## 7. Check the rules

```python
from fsae_export.check import check_rules
result = check_rules(design)        # exports, runs the Lean checker, writes the audit page
print(result.text())
```

`check_rules` exports the design the same way as section 6, runs `chassis-check` on that exact file, and returns a `CheckResult`. Every verdict comes from the Lean checker, and each one is proved correct against a formal reading of the rule.

**What `result.text()` gives you**, problems first:
- a summary line, e.g. `FSAE rule check: 1 rule(s) FAIL. Formalised rules: 1 FAIL, 1 warning (should), 45 pass`;
- every failing, undetermined or warning rule, with the rulebook text, each formal reading that does not pass, and each finding that does not pass. A measured finding shows its margin and limit, e.g. `[margin -0.02 mm, limit ≥ 380 mm]`;
- the tightest passes, the passing measurements closest to a limit, so you can see what a change might break;
- input assumptions used (see below), export warnings, and checker warnings.

**Reading the result:**

| field | meaning |
|---|---|
| `result.ok` | the export worked and no "must" rule fails |
| `result.failures()` | rules that fail (or fail under some readings) |
| `result.rule("F.5.8.4")` | one rule's full entry from the report |
| `result.tightest(5)` | the five passing measurements closest to their limits |
| `result.report` | the full JSON report (format 2) |
| `result.audit_path` | the HTML audit page for people |
| `result.exported`, `result.export_problems` | `False` and the reasons, if the exporter refused; nothing was checked |

**Margins**: positive means it passes by that much, negative that it fails by that much, in the measurement's unit (mm or degrees). A zone like F.6.4.4.b's 290–345 mm reports the distance to the nearer end. Margins are for reading. The verdicts are exact.

**Statuses**:
- `pass` and `fail` are proved.
- `undetermined` means the checker could not decide. It is never a pass, and the findings say why.
- `depends on interpretation` means the rule's readings disagree. Raise it with the team rather than picking one.
- `warning` means a "should" rule is not met.

**Input assumption A-FRONT-PLANE**: the F.5.6.4 helmet rules need each hoop in one front-view plane x = x0. CAD rounding can leave a hoop's points ~10⁻¹³ mm off it. If every centreline point of a hoop (its nodes and bend via points) is within 10⁻⁹ mm of one such plane, the checker moves those points onto it, in x only. It marks any rule whose result changes as `[under A-FRONT-PLANE; as exported: ...]`. Nodes are shared, so tubes that end at a moved node move with it. This runs before A-LATERAL-PLANE.

**Input assumption A-LATERAL-PLANE**: CAD rounding can leave a bend ~10⁻¹⁴ mm off a plane containing the lateral direction, for example on a leaning hoop. The checker then moves the bend's via point onto that plane, by at most 10⁻⁹ mm, and reports any rule whose result changes as `[under A-LATERAL-PLANE; as exported: ...]`. `check_rules(design, strict=True)` turns this off.

**Options**: `strict=True` (no input assumptions), `export_strict=True` (export warnings stop the check), `certificates=[...]` (as for export), `out_dir=...` (default `<temp>/fsae_check/<document>`), `audit=False`.

**Setup**: the checker must be built once with `lake build chassis-check` in the repository. If it is missing, `check_rules` raises `CheckerError` saying so. If the checker or the proof manifest is out of date with the sources, `result.warnings` says what to run.

**Without Fusion**, on any design.json:

```
python3 -m fsae_export.check design.json [--strict] [--audit audit.html] [--json]
```

**People in Fusion** can run `fusion/FSAECheck/FSAECheck.py`. It shows the summary and opens the audit page.

## Tagging by hand

If you draw curves yourself, tag them with `fsae_export.tagging`:

```python
tagging.tag_member([line1, arc1, line2], "MH", "mainHoop", size="A")     # or od_mm=..., wall_mm=...
tagging.tag_steering_wheel(circle)
tagging.tag_wheel(circle, "FL", 177.8)
tagging.tag_driver_template(circle, "hip")      # "shoulder", "head"; radii 100, 100, 150 mm, drawn with normal along y
```

The rules are the same as above: one smooth open chain per member id, in the root component, with consistent attributes on every curve. The attribute contract (group `fsae`) is in `fsae_export/contract.py`.

## First-time check in real Fusion

Run `fusion/FSAESelfTest/FSAESelfTest.py` once per Fusion version. It checks three things:
- the exporter against 18 known values;
- which placement methods work;
- a tilted frame drawn with the helpers in a parametric design, checked to 1e-6 mm.

The report goes to the system temp folder as `fsae_selftest_report.txt`.
