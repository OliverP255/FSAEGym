"""draw_tube / draw_steering_wheel / draw_wheel against the stand-in Fusion API,
under each placement behaviour real Fusion might show."""

import importlib.util
import json
import math
import os
from decimal import Decimal

import pytest

import adsk.core
import adsk.fusion
from fsae_export import drawing
from fsae_export.fusion_adapter import check_design, collect, export_design
from fsae_export.core import ExportError, export_text
from fsae_export.tubeplan import DrawError, plan_tube

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))


@pytest.fixture(autouse=True)
def fresh():
    adsk.core.reset_behaviour()
    drawing._chosen.clear()
    drawing._offset_planes.clear()
    yield
    adsk.core.reset_behaviour()


def new():
    d = drawing.new_design()
    drawing.set_vehicle(d, "IC")
    return d


def nothing_left(d):
    root = d.rootComponent
    return (root.sketches.count == 0 and root.constructionPlanes.count == 0 and root.constructionPoints.count == 0
            and d.findAttributes("fsae", "member") == [])


def exported(d):
    text, warnings = export_text(collect(d), exported_at="")
    return json.loads(text, parse_float=Decimal, parse_int=Decimal), warnings


def node_set(obj):
    return [tuple(float(n[k]) for k in "xyz") for n in obj["nodes"]]


def has(points, q, tol=1e-6):
    return any(max(abs(a - b) for a, b in zip(p, q)) <= tol for p in points)


def _combo(a, b):
    """Point (100, 0, 0) + a*e1 + b*e2 in a plane tilted to every axis."""
    e1, e2 = (300.0, 300.0, 200.0), (0.0, -100.0, 300.0)
    return tuple(c + a * x + b * y for c, x, y in zip((100.0, 0.0, 0.0), e1, e2))


TILTED = [_combo(0, 0), _combo(1, 0), _combo(1, 1.5), _combo(2.2, 1.8)]   # planar, bent twice


def test_default_parametric_uses_construction_planes_and_lands_exactly():
    d = new()
    curves = drawing.draw_tube(d, "T", TILTED, 60, role="structural")
    assert drawing._chosen[d.entityToken] == "planes"
    assert d.designType == adsk.fusion.DesignTypes.ParametricDesignType
    obj, _ = exported(d)
    plan = plan_tube(TILTED, 60)
    pts = node_set(obj)
    for piece in plan.pieces:
        assert has(pts, piece.start) and has(pts, piece.end)
    m = obj["members"][0]
    assert [s["kind"] for s in m["segments"]] == ["line", "arc", "line", "arc", "line"]
    assert m["section"] == {"shape": "round", "od": Decimal("25.4"), "wall": Decimal("1.25")}  # structural: C
    assert len(curves) == 5
    assert d.rootComponent.sketches.count == 1  # the failed sketch3d attempt left nothing


def test_true_3d_sketches_are_used_when_fusion_keeps_off_plane_points():
    adsk.core.BEHAVIOUR["sketch3d"] = "keep"
    d = new()
    drawing.draw_tube(d, "T", TILTED, 60, role="structural")
    assert drawing._chosen[d.entityToken] == "sketch3d"
    assert d.rootComponent.constructionPlanes.count == 0
    obj, _ = exported(d)
    assert has(node_set(obj), TILTED[-1])


def test_sketch3d_that_raises_falls_back():
    adsk.core.BEHAVIOUR["sketch3d"] = "raise"
    d = new()
    drawing.draw_tube(d, "T", TILTED, 60, role="structural")
    assert drawing._chosen[d.entityToken] == "planes"


def test_direct_needs_permission_and_nothing_is_left_on_failure():
    adsk.core.BEHAVIOUR["offset_sign"] = -1   # construction planes land on the wrong side
    d = new()
    with pytest.raises(DrawError) as e:
        drawing.draw_tube(d, "T", TILTED, 60, role="structural")
    msg = str(e.value)
    assert "sketch3d: curve 0 is at" in msg
    assert "planes: offset plane landed at" in msg
    assert "direct: needs a direct-modelling design" in msg
    assert nothing_left(d)
    assert d.designType == adsk.fusion.DesignTypes.ParametricDesignType


def test_direct_with_permission():
    adsk.core.BEHAVIOUR["offset_sign"] = -1
    d = new()
    drawing.draw_tube(d, "T", TILTED, 60, role="structural", allow_direct=True)
    assert drawing._chosen[d.entityToken] == "direct"
    assert d.designType == adsk.fusion.DesignTypes.DirectDesignType
    obj, _ = exported(d)
    assert has(node_set(obj), TILTED[-1])


def test_explicit_placement():
    adsk.core.BEHAVIOUR["sketch3d"] = "keep"
    d = new()
    drawing.draw_tube(d, "T", TILTED, 60, role="structural", placement="planes")
    assert drawing._chosen[d.entityToken] == "planes"
    with pytest.raises(DrawError):
        drawing.draw_tube(d, "U", TILTED, 60, role="structural", placement="nowhere")


@pytest.mark.parametrize("kw, msg", [
    (dict(points=[(0, 0, 0), (500, 0, 0), (500, 500, 0)], fillets=None), "with no fillet"),
    (dict(role="mainhoop"), "role must be one of"),
    (dict(role="nonStructural"), "has no required size"),
    (dict(member="bad id"), "member id must be"),
    (dict(size="Z"), "size must be one of"),
])
def test_bad_arguments_draw_nothing(kw, msg):
    d = new()
    args = dict(member="T", points=TILTED, fillets=60, role="structural", size=None)
    args.update(kw)
    with pytest.raises(ValueError) as e:
        drawing.draw_tube(d, args["member"], args["points"], args["fillets"], role=args["role"], size=args["size"])
    assert msg in str(e.value)
    assert nothing_left(d)


def test_member_ids_must_be_unique():
    d = new()
    drawing.draw_tube(d, "T", [(0, 0, 0), (100, 0, 0)], role="structural")
    with pytest.raises(DrawError) as e:
        drawing.draw_tube(d, "T", [(0, 0, 100), (100, 0, 100)], role="structural")
    assert "already used" in str(e.value)


def test_bent_upper_side_impact_gets_size_d():
    d = new()
    drawing.draw_tube(d, "SIU", [(0, -250, 350), (500, -270, 350), (1000, -200, 350)], 300, role="sideImpactUpper")
    obj, _ = exported(d)
    assert obj["members"][0]["section"] == {"shape": "round", "od": Decimal("35"), "wall": Decimal("1.2")}


def test_circles():
    d = new()
    drawing.draw_tube(d, "T", [(0, 0, 0), (100, 0, 0)], role="structural")
    n = (-0.94, 0, 0.342)
    drawing.draw_steering_wheel(d, (800, 0, 540), n, 135)
    for pos, c in (("FL", (1330, 600, 228.6)), ("FR", (1330, -600, 228.6)),
                   ("RL", (-300, 575, 228.6)), ("RR", (-300, -575, 228.6))):
        drawing.draw_wheel(d, pos, c, (0, 1, 0), 228.6, 177.8)
    obj, _ = exported(d)
    sw = obj["steeringWheel"]
    assert [float(sw["center"][k]) for k in "xyz"] == pytest.approx([800, 0, 540], abs=1e-6)
    nn = [float(sw["normal"][k]) for k in "xyz"]
    k = math.sqrt(sum(x * x for x in n))
    assert abs(abs(sum(a * b / k for a, b in zip(nn, n))) - 1) < 1e-12
    assert float(sw["outerRadius"]) == pytest.approx(135, abs=1e-6)
    assert [w["position"] for w in obj["wheels"]] == ["FL", "FR", "RL", "RR"]
    assert float(obj["wheels"][0]["radius"]) == pytest.approx(228.6, abs=1e-6)
    assert obj["wheels"][0]["width"] == Decimal("177.8")


def test_wheel_rejects_bad_position_before_drawing():
    d = new()
    with pytest.raises(DrawError):
        drawing.draw_wheel(d, "XX", (0, 0, 300), (0, 1, 0), 228.6, 177.8)
    assert d.rootComponent.sketches.count == 0


def test_dry_run_and_strict_export(tmp_path):
    d = new()
    drawing.draw_tube(d, "LOW", [(0, 0, 0), (1000, 0, 0)], role="structural")
    drawing.draw_tube(d, "UP", [(500, 2.5, 0), (500, 500, 0)], role="structural")   # 2.5 mm off LOW
    report = check_design(d)
    assert report.ok and any('touches "LOW" but is 2.5000 mm off' in w for w in report.warnings)
    assert report.text().startswith("OK: ")
    strict = check_design(d, strict=True)
    assert not strict.ok and strict.summary.startswith("FAIL (strict)")
    path = tmp_path / "x.json"
    with pytest.raises(ExportError):
        export_design(d, str(path), strict=True)
    assert not path.exists()
    assert export_design(d, str(path)) == report.warnings
    assert path.exists()


def test_dry_run_reports_problems_without_raising():
    d = new()
    drawing.draw_tube(d, "LOW", [(0, 0, 0), (1000, 0, 0)], role="structural")
    drawing.draw_tube(d, "UP", [(500, 0.3, 0), (500, 500, 0)], role="structural")   # 0.3 mm: near miss
    report = check_design(d)
    assert not report.ok and "0.3000 mm from the centreline" in report.problems[0]


def load_agent_spec():
    path = os.path.join(ROOT, "examples", "agent-frame", "chassis_spec.py")
    spec = importlib.util.spec_from_file_location("agent_chassis_spec", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_agent_frame_example_builds_clean(tmp_path, lean):
    """The reworked agent example: 30 tubes, wheels and steering wheel through the
    drawing helpers in a parametric design; strict dry run passes; Lean accepts."""
    mod = load_agent_spec()
    out = tmp_path / "design.json"
    report = mod.build(adsk.core.Application.get(), str(out))
    assert report.ok, report.text()
    assert report.warnings == []
    text = out.read_text()
    code, msg, err = lean(text)
    assert code == 0 and msg.startswith("OK: 32 nodes, 30 members"), (msg, err)
    obj = json.loads(text)
    by = {m["id"]: m for m in obj["members"]}
    assert by["MH"]["section"] == {"shape": "round", "od": 25.4, "wall": 2.4}
    assert by["FBS_D_R"]["section"]["wall"] == 1.25
    assert all(ok for _, ok, _ in mod.checks())


def test_driver_template():
    d = new()
    drawing.draw_tube(d, "T", [(0, 0, 0), (100, 0, 0)], role="structural")
    circles = drawing.draw_driver_template(d, (487.5, 200.0), 40.0, 15.0, y_mm=-3.0)
    assert sorted(circles) == ["head", "hip", "shoulder"]
    obj, _ = exported(d)
    t = {p: [float(obj["driverTemplate"][p][k]) for k in "xyz"] for p in ("hip", "shoulder", "head")}
    assert all(v[1] == pytest.approx(-3.0, abs=1e-9) for v in t.values())
    dist = lambda a, b: math.hypot(a[0] - b[0], a[2] - b[2])
    assert dist(t["hip"], t["shoulder"]) == pytest.approx(490, abs=1e-6)
    assert dist(t["shoulder"], t["head"]) == pytest.approx(280, abs=1e-6)
    # back 40 degrees and neck 15 degrees from vertical, both leaning rearward (-x)
    sx, sz = t["shoulder"][0] - t["hip"][0], t["shoulder"][2] - t["hip"][2]
    assert math.degrees(math.atan2(-sx, sz)) == pytest.approx(40, abs=1e-6)
    kx, kz = t["head"][0] - t["shoulder"][0], t["head"][2] - t["shoulder"][2]
    assert math.degrees(math.atan2(-kx, kz)) == pytest.approx(15, abs=1e-6)
