"""Run this once in real Fusion to confirm the exporter and drawing helpers
work with the real API.

The tests run against a stand-in for Fusion's API. This script is the check
against the real thing. It has three parts, each in its own new document:

1. Exporter: sketches a small frame by hand (a fillet arc, a sketch on the XZ
   plane), tags it, exports it, and compares 18 known values.
2. Placement probe: draws one tilted, bent tube with each placement method
   ("sketch3d", "planes", "direct") and reports which ones Fusion supports.
   Informational: one working method is enough.
3. Tilted frame: draws tubes on arbitrary planes (a bent tube, a brace, a
   tilted steering wheel, a wheel) with the drawing helpers in a parametric
   design, exports, and checks every node and circle to 1e-6 mm.

The report (and the exported JSON) goes to the system temp folder.
Run from Utilities > Scripts and Add-Ins, or from an MCP agent by importing
this file and calling run(None).
"""

import json
import math
import os
import sys
import tempfile
import traceback
from decimal import Decimal

import adsk.core
import adsk.fusion

_HERE = os.path.dirname(os.path.abspath(__file__))
_EXPORTER = os.path.join(os.path.dirname(_HERE), "FSAEExport")
if _EXPORTER not in sys.path:
    sys.path.insert(0, _EXPORTER)
for _name in [m for m in sys.modules if m == "fsae_export" or m.startswith("fsae_export.")]:
    del sys.modules[_name]

from fsae_export import drawing, tagging  # noqa: E402
from fsae_export.core import ExportError  # noqa: E402
from fsae_export.fusion_adapter import check_design, export_design  # noqa: E402
from fsae_export.tubeplan import plan_tube  # noqa: E402

TOL = 1e-6  # mm; Fusion computes fillet tangent points in floating point


def build(app):
    doc = app.documents.add(adsk.core.DocumentTypes.FusionDesignDocumentType)
    design = adsk.fusion.Design.cast(app.activeProduct)
    root = design.rootComponent
    P = adsk.core.Point3D.create

    # Sketch 1 on XY: a tube bent 90 degrees with a 10 cm fillet, plus a straight tube.
    sk = root.sketches.add(root.xYConstructionPlane)
    sk.name = "Frame XY"
    lines = sk.sketchCurves.sketchLines
    l1 = lines.addByTwoPoints(P(0, 0, 0), P(50, 0, 0))
    l2 = lines.addByTwoPoints(l1.endSketchPoint, P(50, 40, 0))
    arc = sk.sketchCurves.sketchArcs.addFillet(l1, l1.endSketchPoint.geometry, l2,
                                              l2.startSketchPoint.geometry, 10)
    l3 = lines.addByTwoPoints(l1.startSketchPoint, P(-30, 0, 0))
    rim = sk.sketchCurves.sketchCircles.addByCenterRadius(P(20, 20, 0), 13.5)

    # Sketch 2 on XZ: placed via model coordinates, so this checks worldGeometry.
    sk2 = root.sketches.add(root.xZConstructionPlane)
    sk2.name = "Frame XZ"
    a = sk2.modelToSketchSpace(P(0, 0, 0))
    b = sk2.modelToSketchSpace(P(0, 0, 30))
    up = sk2.sketchCurves.sketchLines.addByTwoPoints(a, b)

    tagging.set_vehicle(design, "IC")
    tagging.tag_member([l1, arc, l2], "BENT", "mainHoop", "steel", "round", "25.4", "2.4")
    tagging.tag_member([l3], "BACK", "structural", "steel", "round", "25.4", "1.65")
    tagging.tag_member([up], "UP", "structural", "steel", "square", "25", "1.5")
    tagging.tag_steering_wheel(rim)
    return design


def checks(obj):
    """Yield (name, passed, detail)."""
    nodes = {n["id"]: (float(n["x"]), float(n["y"]), float(n["z"])) for n in obj["nodes"]}

    def near(p, q):
        return max(abs(a - b) for a, b in zip(p, q)) <= TOL

    def has_node(q):
        return any(near(p, q) for p in nodes.values())

    expected_nodes = [(0, 0, 0), (400, 0, 0), (500, 100, 0), (500, 400, 0), (-300, 0, 0), (0, 0, 300)]
    yield "node count", len(nodes) == len(expected_nodes), f"{len(nodes)} nodes: {sorted(nodes.values())}"
    for q in expected_nodes:
        yield f"node at {q} mm", has_node(q), ""

    members = {m["id"]: m for m in obj["members"]}
    yield "members", sorted(members) == ["BACK", "BENT", "UP"], str(sorted(members))
    bent = members.get("BENT", {"segments": []})
    yield "BENT is line, arc, line", [s["kind"] for s in bent["segments"]] == ["line", "arc", "line"], \
        str([s["kind"] for s in bent["segments"]])
    arcs = [s for s in bent["segments"] if s["kind"] == "arc"]
    if arcs:
        v = arcs[0]["via"]
        via = (float(v["x"]), float(v["y"]), float(v["z"]))
        r = math.dist(via, (400, 100, 0))
        yield "arc via is on the 100 mm fillet", abs(r - 100) <= TOL, f"via {via}, radius {r}"
        yield "arc via is inside the arc", via[0] > 400 and via[1] < 100, f"via {via}"
    yield "section exact", bent.get("section") == {"shape": "round", "od": Decimal("25.4"), "wall": Decimal("2.4")}, \
        str(bent.get("section"))
    yield "UP is square 25 x 1.5", members.get("UP", {}).get("section") == {
        "shape": "square", "od": Decimal("25"), "wall": Decimal("1.5")}, str(members.get("UP", {}).get("section"))
    sw = obj.get("steeringWheel")
    yield "steering wheel present", sw is not None, ""
    if sw:
        c = (float(sw["center"]["x"]), float(sw["center"]["y"]), float(sw["center"]["z"]))
        n = (float(sw["normal"]["x"]), float(sw["normal"]["y"]), float(sw["normal"]["z"]))
        yield "steering wheel centre (200, 200, 0) mm", near(c, (200, 200, 0)), str(c)
        yield "steering wheel radius 135 mm", abs(float(sw["outerRadius"]) - 135) <= TOL, str(sw["outerRadius"])
        yield "steering wheel normal along z", abs(abs(n[2]) - 1) <= 1e-9, str(n)
    yield "powertrain", obj["vehicle"] == {"powertrain": "IC", "construction": "tubeFrame"}, str(obj["vehicle"])


def _combo(a, b):
    """(100, 0, 0) + a*e1 + b*e2: points in a plane tilted to every axis (mm)."""
    e1, e2 = (300.0, 300.0, 200.0), (0.0, -100.0, 300.0)
    return tuple(c + a * x + b * y for c, x, y in zip((100.0, 0.0, 0.0), e1, e2))


TILTED_TUBE = [_combo(0, 0), _combo(1, 0), _combo(1, 1.5), _combo(2.2, 1.8)]
TILTED_FILLET = 60
BRACE = [_combo(1, 0.75), (-400.0, -150.0, 250.0)]   # starts on the straight middle part of TILT
STEER = ((800.0, 0.0, 540.0), (-0.94, 0.0, 0.342), 135.0)
WHEEL = ("FL", (1330.0, 600.0, 228.6), (0.05, 1.0, -0.02), 228.6, 177.8)


def placement_probe(app):
    """Yield (method, works, detail) for each placement method."""
    for method in drawing.STRATEGIES:
        try:
            design = drawing.new_design(app)
            drawing.draw_tube(design, "PROBE", TILTED_TUBE, TILTED_FILLET, role="structural", placement=method,
                              allow_direct=(method == "direct"))
            yield method, True, "tube landed within 1e-5 mm of the plan"
        except Exception as e:
            yield method, False, str(e).splitlines()[0][:300]


def build_tilted(app):
    design = drawing.new_design(app)
    drawing.set_vehicle(design, "IC")
    drawing.draw_tube(design, "TILT", TILTED_TUBE, TILTED_FILLET, role="structural")
    drawing.draw_tube(design, "BRACE", BRACE, role="mainHoopBrace")
    drawing.draw_steering_wheel(design, *STEER)
    pos, c, axis, r, w = WHEEL
    for p, cc in (("FL", c), ("FR", (c[0], -c[1], c[2])), ("RL", (-300.0, 575.0, r)), ("RR", (-300.0, -575.0, r))):
        drawing.draw_wheel(design, p, cc, axis if p == "FL" else (0, 1, 0), r, w)
    return design


def tilted_checks(obj, parametric=None):
    """Yield (name, passed, detail) for the tilted frame's export."""
    nodes = [(float(n["x"]), float(n["y"]), float(n["z"])) for n in obj["nodes"]]

    def has(q):
        return any(max(abs(a - b) for a, b in zip(p, q)) <= TOL for p in nodes)

    plan = plan_tube(TILTED_TUBE, TILTED_FILLET)
    for k, piece in enumerate(plan.pieces):
        yield f"TILT piece {k} start {tuple(round(x, 3) for x in piece.start)}", has(piece.start), ""
    yield "TILT last point", has(TILTED_TUBE[-1]), ""
    yield "BRACE far end", has(BRACE[1]), ""
    members = {m["id"]: m for m in obj["members"]}
    yield "TILT is line, arc, line, arc, line", [s["kind"] for s in members.get("TILT", {"segments": []})["segments"]] \
        == ["line", "arc", "line", "arc", "line"], ""
    for s in members.get("TILT", {"segments": []})["segments"]:
        if s["kind"] == "arc":
            v = tuple(float(s["via"][k]) for k in "xyz")
            r = min(math.dist(v, a.center) for a in plan.pieces if hasattr(a, "center"))
            yield f"arc via {tuple(round(x, 3) for x in v)} on a {TILTED_FILLET} mm fillet", abs(r - TILTED_FILLET) <= TOL, f"{r}"
    sw = obj.get("steeringWheel") or {}
    c = tuple(float(sw.get("center", {}).get(k, "nan")) for k in "xyz")
    yield "steering wheel centre", max(abs(a - b) for a, b in zip(c, STEER[0])) <= TOL, str(c)
    n = tuple(float(sw.get("normal", {}).get(k, "nan")) for k in "xyz")
    k = math.sqrt(sum(x * x for x in STEER[1]))
    cos = abs(sum(a * b for a, b in zip(n, STEER[1]))) / (k * math.sqrt(sum(x * x for x in n)))
    yield "steering wheel normal", abs(cos - 1) < 1e-9, str(n)
    fl = [w for w in obj.get("wheels", []) if w["position"] == "FL"]
    if fl:
        wc = tuple(float(fl[0]["center"][k]) for k in "xyz")
        yield "FL wheel centre", max(abs(a - b) for a, b in zip(wc, WHEEL[1])) <= TOL, str(wc)
        yield "FL wheel radius", abs(float(fl[0]["radius"]) - WHEEL[3]) <= TOL, str(fl[0]["radius"])
    yield "four wheels", [w["position"] for w in obj.get("wheels", [])] == ["FL", "FR", "RL", "RR"], ""
    if parametric is not None:
        yield "design is still parametric", parametric, ""


def run(context):
    app = adsk.core.Application.get()
    ui = app.userInterface
    out_dir = tempfile.gettempdir()
    json_path = os.path.join(out_dir, "fsae_selftest_design.json")
    tilted_path = os.path.join(out_dir, "fsae_selftest_tilted.json")
    report_path = os.path.join(out_dir, "fsae_selftest_report.txt")
    lines = [f"Python {sys.version}", f"Fusion {app.version}", "", "1. Exporter"]
    failed = 0
    total = 0

    def record(results):
        nonlocal failed, total
        for name, ok, detail in results:
            total += 1
            failed += not ok
            lines.append(f"{'PASS' if ok else 'FAIL'}  {name}  {detail}")

    try:
        design = build(app)
        warnings = export_design(design, json_path)
        lines.extend(f"note: {w}" for w in warnings)
        with open(json_path, encoding="utf-8") as f:
            record(checks(json.load(f, parse_float=Decimal, parse_int=Decimal)))
    except ExportError as e:
        failed += 1
        lines += ["FAIL  export raised ExportError:"] + e.problems
    except Exception:
        failed += 1
        lines += ["FAIL  unexpected error:", traceback.format_exc()]

    lines += ["", "2. Placement probe (informational; one working method is enough)"]
    working = []
    try:
        for method, works, detail in placement_probe(app):
            lines.append(f"{'WORKS' if works else 'NO   '}  {method}  {detail}")
            if works:
                working.append(method)
        if not working:
            failed += 1
            lines.append("FAIL  no placement method works")
    except Exception:
        failed += 1
        lines += ["FAIL  unexpected error:", traceback.format_exc()]

    lines += ["", "3. Tilted frame with the drawing helpers (parametric design)"]
    try:
        design = build_tilted(app)
        parametric = design.designType == adsk.fusion.DesignTypes.ParametricDesignType
        report = check_design(design)
        lines.append(report.summary)
        export_design(design, tilted_path)
        with open(tilted_path, encoding="utf-8") as f:
            record(tilted_checks(json.load(f, parse_float=Decimal, parse_int=Decimal), parametric))
    except Exception:
        failed += 1
        lines += ["FAIL  unexpected error:", traceback.format_exc()]

    lines += ["", f"{total - failed}/{total} checks passed" + ("" if failed == 0 else f"; {failed} failure(s)"),
              f"working placement methods: {', '.join(working) or 'none'}"]
    with open(report_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    if ui:
        ui.messageBox("\n".join(lines[-30:]) + f"\n\nReport: {report_path}")
