# Car layout in Fusion: edit, export, check

The car layout (wheels, driver template, components and a few points) lives in Fusion. The rule checker reads `reference_car/car-layout/layout.json`, which is exported from that Fusion model. This page covers drawing the layout, editing it, exporting it and checking it.

Units: mm. Axes: x forward, y left, z up, ground at z = 0, Main Hoop at x = 0.

A box is the space a part may take. To check the CAD of the parts themselves, see [real-parts.md](real-parts.md).

## 1. One-time setup: draw the tagged layout

The layout must be drawn by the script. Each body carries hidden tags (attribute group `fsae`) that the exporter reads. A layout drawn by hand, or drawn before November 2026, has no tags, and the export would be empty.

1. In Fusion, open **Utilities → Scripts and Add-Ins**.
2. Add a script that runs:
   ```python
   import sys; sys.path.insert(0, "<repo>/reference_car/car-layout")
   import layout; layout.build()
   ```
   Replace `<repo>` with the path to this repository.
3. This opens or reuses the document **car-layout 20k**. It contains four components: `components` (boxes), `points` (small spheres), `driver 95th` (template spheres) and `wheels` (tyre cylinders).

Running `build()` again redraws everything from the script and discards CAD edits. Run it only to start over.

## 2. Edit the layout

- **Move or resize any body** with Move or Press/Pull. The export takes each body's position and size from its bounding box. So:
  - **boxes:** the box is the part's envelope;
  - **points:** only the sphere's centre matters;
  - **tyres:** keep each one a cylinder with its axle along y; its radius and width come from its size;
  - **template spheres:** only the centre matters, and keep it at y = 0.
- **Keep bodies square to the axes.** A rotated body is exported as the box that encloses it, which makes it larger.
- **Don't rename** the plate, attenuator, pedal box, brake light or master switch casually: names appear in the report. Rules find these parts by their tag, not by name.
- **The pedal box** must enclose the pedals at full travel and every adjustment position (rule F.8.6.3).
- **Adding a new component.** Draw a box body, then tag it from the Text Commands window (**File → View → Show Text Commands**, Python mode):
  ```python
  import adsk.core, adsk.fusion, sys; sys.path.insert(0, "<repo>/fusion/FSAEExport")
  from fsae_export import layout_export as LE
  body = adsk.core.Application.get().activeProduct.rootComponent.allOccurrences.item(0).component.bRepBodies.itemByName("NEW BODY NAME")
  LE.tag_body(body, {"layout": "box", "role": "other", "note": "what it is"})
  ```
  An untagged body is ignored by the export. That is fine for construction geometry, but a real component must be tagged, or the tyre keep-out check (V.1.1.c) can't see it.

| tag `layout` | other tags |
|---|---|
| `box` | `role`: `antiIntrusionPlate`, `impactAttenuator`, `pedalBox`, `nonCrushable` (master cylinders, reservoirs, batteries near the pedals, for F.8.6.3.c), `seat` (T.1.5.1), `lowVoltageBattery` (T.9.2.1), `control` (a control's envelope over every operational position, T.1.4.4), `airIntake` or `fuelSystem` (IC.1.2), `floorCloseout` (T.1.7), or `other`. Optional: `material` (`steel`, `aluminum`, `composite`, `other`), `construction` (`solid`, `other`), `kind` (`standardHoneycomb`, `standardFoam`, `custom`), `covers` (`fullTravelAndAdjustment`, pedal box only), `note` |
| `point` | `role`: `brakeLight`, `primaryMasterSwitch`, `control` (e.g. the Cockpit Main Switch) or `other`. Optional: `note` |
| `wheel` | `wheel`: `FL`, `FR`, `RL` or `RR` |
| `template` | `part`: `hips`, `shoulder` or `head` |

## 3. Export

In a Fusion script or the Text Commands window:
```python
import sys; sys.path.insert(0, "<repo>/reference_car/car-layout")
import layout; layout.export()
```
This writes `reference_car/car-layout/layout.json` with `"source": "fusion"`. If it raises an error, the message names the body and the problem, for example a bad role or two `FL` wheels.

## 4. Check

In a terminal at the repository root:
```bash
lake exe layout-check reference_car/car-layout/layout.json
```
The first line gives the summary, for example `10 pass, 19 not yet formalised`. A `FAIL` line names the rule, the part and the limit, for example `brake light: z = 900.000: must be from 205.500 to 624.320`. Add `--all` to also see the rules that wait for the frame. Exit code 1 means a rule failed. Exit code 3 means the file was rejected, and the errors say why.

**With the frame.** Once the frame is exported (`design.json`, see `docs/fusion-tagging.md`), check both together:
```bash
lake exe layout-check reference_car/car-layout/layout.json --frame path/to/design.json
```
This adds controls below the Front Hoop (T.1.4.4), batteries below the shoulder harness bar (T.9.2.1), the seat on the lowest tube (T.1.5.1), the intake and fuel system in the tyre envelope (IC.1.2), the master switch's distance to the Main Hoop (T.9.3.1.b, reported), pedal clearance to the bulkhead tubes (F.8.6.3.b), the attenuator height (F.8.5.6.a), the bulkhead diagonal (F.8.4.3), the attenuator centred on the real bulkhead (F.8.5.7.a), and the helmet clearance to the hoop lines (F.5.6.4.a–c). The wheels and driver template come from the layout.

**Driven wheels.** `suspension.json` must have `"drive"`: `"RWD"`, `"FWD"` or `"AWD"`. Without it the file is rejected. No rule check uses it, and it is not compared with the chain.

**Drivetrain shield (T.5.2).** Pass `--suspension suspension.json` with a `chain`: `planeY`, `widthMm`, and `drive` and `driven`, each with a `center`, a `radius` and `teeth`. `teeth` is the sprocket's tooth count, a whole number. It sets the gear ratio; no rule check uses it, and it is not compared with the radius. The radius is to the outer edge of the chain on the sprocket, not the pitch radius: T.5.2.2.c is measured from the lowest point of the wheel. Tag the shield `chainGuard`, with `material` and `construction`. Each clause has its own entry. A box is the shield's envelope, so its own ends (T.5.2.2.c), thickness (T.5.2.7.a), gaps (T.5.2.5), fasteners (T.5.2.9) and finger guards (T.5.2.10) need evidence. T.5.2.2.d lists every drawn part under the guard that could be a fuel, brake, control, pressurized or electrical component; `other` and `engine` boxes count, because a box does not say what it carries.

**Floor Closeout (T.1.7) and firewall edges (T.1.8.6.a).** Tag every floor panel `floorCloseout`, with `material` and `construction`. The box's plan rectangle must be the panel's own outline in plan: the check trusts it. T.1.7.2 looks for a firewall behind the seat, at least as wide as the seat, whose bottom edge is on a floor box. The floor boxes together must cover, from that firewall's rear face to the Anti Intrusion Plate's rear face, the width of the chassis tubes at each x less 3 mm a side (so the floor may follow the frame's outline), except up to four `drainHole` points of at most 50 mm, and lie below the seat and the pedal box. A hole wider than 3 mm between the firewall and the front of the pedals, within the pedal box's width, fails; anything between the two readings is undetermined, a gap of 3 mm or less between panels included, so draw adjoining panels touching. T.1.7.4 measures the gap between the boxes; a sloped panel's real edge needs evidence. T.1.8.6.a lists every firewall box whose bottom edge is on neither a floor box nor another firewall. T.1.8 takes the driver compartment down to the floor's top; it follows fore-aft lines only; `systems-check` checks lines of sight in every direction ([car-systems.md](car-systems.md), T.1.8.2). The floor is also a place the driver could contact: T.1.6.3 asks for 25 mm of air from every heat source to every floor box.

**Retag the existing layout once** so these rules can see the parts (Text Commands, as in section 2):
```python
for name, attrs in {"seat Kirkey 16": {"role": "seat"}, "battery": {"role": "lowVoltageBattery"},
                    "intake and plenum, 20 mm restrictor": {"role": "airIntake"}, "fuel tank": {"role": "fuelSystem"},
                    "cockpit main switch": {"role": "control"}}.items():
    for occ in adsk.core.Application.get().activeProduct.rootComponent.allOccurrences:
        b = occ.component.bRepBodies.itemByName(name)
        if b:
            old = {a.name: a.value for a in b.attributes.itemsByGroup("fsae")}
            LE.tag_body(b, {**old, **attrs})
```
Then export again.

Draw master cylinders and reservoirs as their own boxes with role `nonCrushable`, separate from the pedal box envelope. Until one is tagged, F.8.6.3.c is undetermined.

The rules checked now: V.1.1.c, V.1.2, V.1.3.2, F.8.2.1, F.8.5.7.a–b, F.8.6.3.a, T.3.4.2.c, T.9.3.1.a and c. How each one is read is in `docs/formal-model.md`, section 11.

## 5. Commit

Commit `layout.json` after each export that you want to keep. Don't run `python3 reference_car/car-layout/layout.py` afterwards: it would replace the CAD layout with the script's, so it refuses unless you pass `--force`.
