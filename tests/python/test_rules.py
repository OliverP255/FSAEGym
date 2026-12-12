"""chassis-check against the reference frame, deliberate mutants, rule
boundaries, and the AI agent's own hand-computed margins.

Each mutant changes one thing in the reference frame (refframe.py) and
names the rules that must change verdict; every other rule must keep the
reference frame's verdict.
"""

import importlib.util
import json
import math
import os
import subprocess
import tempfile

import pytest

import refframe

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CHECK = os.path.join(ROOT, ".lake", "build", "bin", "chassis-check")


@pytest.fixture(scope="session")
def checker():
    subprocess.run(["lake", "build", "chassis-check"], cwd=ROOT, check=True, capture_output=True)

    def run(text, *extra):
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            f.write(text)
            path = f.name
        try:
            p = subprocess.run([CHECK, path, "--json", *extra], capture_output=True, text=True, timeout=120)
            return p.returncode, (json.loads(p.stdout) if p.stdout.strip() else None), p.stderr
        finally:
            os.unlink(path)

    return run


def statuses(obj):
    return {r["id"]: r["status"] for r in obj["rules"]}


def rule(obj, rid):
    return next(r for r in obj["rules"] if r["id"] == rid)


def margin_disagreements(obj):
    """Findings whose margin sign contradicts their exact verdict (beyond float noise)."""
    bad = []
    for r in obj["rules"]:
        for rr in r["readings"]:
            for f in rr["findings"]:
                m = f.get("margin")
                if m is None:
                    continue
                assert "bound" in f and f.get("unit") in ("mm", "deg", ""), f
                if (f["verdict"] == "yes" and m < -1e-6) or (f["verdict"] == "no" and m > 1e-6):
                    bad.append((r["id"], rr["reading"], f["subject"], f["verdict"], m))
    return bad


@pytest.fixture(scope="session")
def base(checker):
    code, obj, err = checker(refframe.build())
    assert code == 0, err
    return obj


TEMPLATE_RULES = ("F.5.6.4.a", "F.5.6.4.b", "F.5.6.4.c", "F.5.6.5")


def test_reference_frame_passes(base):
    assert margin_disagreements(base) == []
    s = statuses(base)
    assert [k for k, v in s.items() if v == "fail"] == []
    # the side impact bay is two quadrilaterals and the Front Hoop bends are below its braces with no
    # node on them (test_triangulation.py closes both)
    assert sorted(k for k, v in s.items() if v in ("undetermined", "depends_on_interpretation")) == [
        "F.5.6.2", "F.5.6.3", "F.6.4.6.b"]
    assert s["V.1.4.2"] == "warning"           # 87.3 mm: within the 90 mm limit, above the advised 75 mm
    assert base["summary"]["pass"] == 56
    assert all(s[k] == "pass" for k in TEMPLATE_RULES)
    assert s["F.5.6.4"] == s["F.5.6.6"] == "needs_evidence"


def test_reference_frame_main_hoop_base_rounding(base):
    """The exporter writes the Main Hoop's two base nodes at x = -2.8e-13 mm
    (floating-point rounding, as real Fusion exports have). The helmet line
    rules need the hoop in one front-view plane, so they pass only under
    A-FRONT-PLANE, and say so."""
    (a, lv) = base["assumptions"]
    assert a["id"] == "A-FRONT-PLANE" and a["applied"] is True and a["rejected"] == []
    # the same two base nodes are also 6e-14 mm above z = 100, where the level side tubes start
    assert lv["id"] == "A-LEVEL-TUBE" and lv["applied"] is True
    assert [(t["z"], t["nodes"]) for t in lv["tubes"]] == [(100, 2)] and 0 < lv["tubes"][0]["maxMovedMm"] < 1e-12
    (h,) = a["hoops"]
    assert h["role"] == "mainHoop" and h["x"] == 0 and h["points"] == 2 and 0 < h["maxMovedMm"] < 1e-12
    tagged = {r["id"]: r["asExportedStatus"] for r in base["rules"] if r["assumptions"]}
    # read strictly, base nodes 2.8e-13 mm behind the top lean the hoop forward, against its rearward braces
    assert tagged == {"F.5.6.4.a": "undetermined", "F.5.6.4.b": "undetermined", "F.5.9.3": "fail"}
    assert all(r["assumptions"] in ([], ["A-FRONT-PLANE", "A-LEVEL-TUBE"]) for r in base["rules"])


def test_no_template_says_why(checker):
    _, obj, _ = checker(refframe.build(TEMPLATE=None))
    for k in TEMPLATE_RULES:
        assert rule(obj, k)["status"] == "undetermined"
        (d,) = {f["detail"] for rr in rule(obj, k)["readings"] for f in rr["findings"]}
        assert "no driver template" in d


def test_diagonals_off_the_lower_tubes_fail(checker):
    """An AI agent's first-frame mistake: the diagonals' lower ends 2.5 mm off the lower tubes."""
    code, obj, _ = checker(refframe.build(SID_LOW_OFFSET=2.5))
    assert code == 1
    s = statuses(obj)
    assert [k for k, v in s.items() if v == "fail"] == ["F.6.4.6.a"]
    bad = [f["subject"] for rr in rule(obj, "F.6.4.6.a")["readings"] for f in rr["findings"] if f["verdict"] == "no"]
    assert sorted(set(bad)) == ["SID_L", "SID_R"]


# ---------------------------------------------------------------- mutants

def tan(deg):
    return math.tan(math.radians(deg))


def rear_for_angle(deg):
    """Brace from (0, ±260, 1030) to (-300, ±210, z): z giving a 3D angle `deg` with the vertical hoop leg."""
    h = math.hypot(300, 50)
    return dict(X_REAR=-300.0, Z_REAR=1030.0 - h / tan(deg))


T0 = refframe.DEFAULTS["TEMPLATE"]


def template(**kw):
    """Override part of the reference driver template (hip (x, z), back and neck angles)."""
    t = dict(T0)
    t.update(kw)
    return dict(TEMPLATE=t)


MUTANTS = [
    # name, overrides, rules whose verdict must change, and to what
    ("thin Main Hoop wall 1.9 mm", dict(SECTION={"MH": ("25.4", "1.9")}), {"F.3.2.1": "fail", "F.5.8.1": "fail"}),
    ("aluminium Main Hoop", dict(MATERIAL={"MH": "aluminum"}), {"F.3.2.1": "fail", "F.5.8.1": "fail"}),
    ("uprights 379.98 mm apart", dict(MH_W=202.69), {"F.5.8.4": "fail"}),
    ("brace 160.01 mm below the top", dict(MHB_Z=1002.69), {"F.5.9.4": "fail"}),
    ("brace at 29 degrees", rear_for_angle(29), {"F.5.9.5": "fail"}),
    # A leaning Main Hoop is not in a front-view plane, where the helmet line
    # rules are formalised: they become undetermined (never a false verdict).
    ("Main Hoop leaning forward 11 degrees", dict(MH_LEAN_X=1050 * tan(11)),
     # its braces run rearward, against the lean
     {"F.5.8.3.a": "fail", "F.5.6.4.a": "undetermined", "F.5.6.4.b": "undetermined", "F.5.9.3": "fail"}),
    ("Main Hoop leaning rearward 11 degrees", dict(MH_LEAN_X=-1050 * tan(11)),
     {"F.5.8.3.a": "fail", "F.5.8.3.b": "fail", "F.5.6.4.a": "undetermined", "F.5.6.4.b": "undetermined"}),
    ("bend radius 2.9 x OD", dict(MH_FILLET=2.9 * 25.4), {"F.5.2.1": "fail"}),
    ("one Main Hoop Brace missing", dict(DROP=("MHB_L",)), {"F.5.9.2": "fail"}),
    ("diagonal 2.5 mm off the lower tube", dict(SID_LOW_OFFSET=2.5), {"F.6.4.6.a": "fail"}),
    ("upper side impact top 289.99 mm up", dict(Z_USIM=364.59), {"F.6.4.4.b": "fail"}),
    ("upper side impact top 345.01 mm up", dict(Z_USIM=419.61), {"F.6.4.4.b": "fail"}),
    ("steering wheel above the Front Hoop", dict(STEER_C=(800.0, 0.0, 610.0)), {"F.5.7.4": "fail"}),
    ("Front Hoop 251 mm ahead of the wheel", dict(STEER_C=(690.0, 0.0, 540.0)), {"F.5.7.5": "fail"}),
    # driver template (F.5.6.4, F.5.6.5)
    ("upright driver: helmet above the hoop-to-hoop line", template(back=10.0, neck=0.0), {"F.5.6.4.a": "fail"}),
    ("Main Hoop Braces run forward, helmet behind the hoop", dict(X_REAR=650.0), {"F.5.6.4.c": "fail"}),
    ("Main Hoop Braces run forward, helmet 40 mm further forward", dict(X_REAR=650.0, **template(hip=(527.5, 200.0))),
     {}),
    ("no driver template", dict(TEMPLATE=None), {k: "undetermined" for k in TEMPLATE_RULES}),
]


@pytest.mark.parametrize("name, overrides, changes", MUTANTS, ids=[m[0] for m in MUTANTS])
def test_mutant(checker, base, name, overrides, changes):
    code, obj, err = checker(refframe.build(**overrides))
    assert obj is not None, err
    got = statuses(obj)
    want = dict(statuses(base))
    want.update(changes)
    diff = {k: (got[k], want[k]) for k in want if got[k] != want[k]}
    assert diff == {}, diff
    assert code == (1 if "fail" in changes.values() else 0)
    assert margin_disagreements(obj) == []


# ---------------------------------------------------------------- boundaries

BOUNDARIES = [
    # rule, passing overrides, failing overrides
    ("F.5.8.4", dict(MH_W=202.7), dict(MH_W=202.69)),                  # inside width 380.0 vs 379.98
    ("F.5.9.4", dict(MHB_Z=1002.71), dict(MHB_Z=1002.69)),             # 159.99 vs 160.01 below the top
    ("F.5.9.5", rear_for_angle(31), rear_for_angle(29)),
    ("F.5.2.1", dict(MH_FILLET=76.21), dict(MH_FILLET=76.19)),         # 3 x 25.4 = 76.2
    ("F.6.4.4.b", dict(Z_USIM=364.61), dict(Z_USIM=364.59)),           # 290.01 vs 289.99
    ("F.5.7.5", dict(STEER_C=(692.0, 0.0, 540.0)), dict(STEER_C=(690.0, 0.0, 540.0))),
]


@pytest.mark.parametrize("rid, ok, bad", BOUNDARIES, ids=[b[0] for b in BOUNDARIES])
def test_boundary(checker, rid, ok, bad):
    _, o1, e1 = checker(refframe.build(**ok))
    _, o2, e2 = checker(refframe.build(**bad))
    assert rule(o1, rid)["status"] == "pass", (rid, rule(o1, rid))
    assert rule(o2, rid)["status"] == "fail", (rid, rule(o2, rid))
    assert margin_disagreements(o1) == [] and margin_disagreements(o2) == []
    margins = lambda o: [f["margin"] for rr in rule(o, rid)["readings"] for f in rr["findings"] if "margin" in f]
    assert min(margins(o1)) >= 0 > min(margins(o2)), (margins(o1), margins(o2))


def finding_values(obj, rid):
    return [f["value"] for rr in rule(obj, rid)["readings"] for f in rr["findings"] if "value" in f]


@pytest.mark.parametrize("rid, axis, limit, extra", [
    ("F.5.6.4.a", "z", 50.0, {}),                      # raise the driver toward the hoop-to-hoop line
    ("F.5.6.4.b", "x", 50.0, {}),                      # move the driver rearward, under the brace line
    ("F.5.6.4.c", "x", 0.0, dict(X_REAR=650.0)),       # forward braces: helmet back toward the hoop's rear face
], ids=["F.5.6.4.a", "F.5.6.4.b", "F.5.6.4.c"])
def test_template_boundary(checker, rid, axis, limit, extra):
    """Each helmet rule passes 0.01 mm inside its limit and fails 0.01 mm
    outside. The clearance is affine in the template's position (the lines are
    infinite), so two runs give the move that lands on the limit."""
    hx, hz = T0["hip"]

    def at(dist):
        hip = (hx + dist, hz) if axis == "x" else (hx, hz + dist)
        _, o, err = checker(refframe.build(**extra, **template(hip=hip)))
        assert o is not None, err
        return o

    v0, v10 = min(finding_values(at(0), rid)), min(finding_values(at(10), rid))
    slope = (v10 - v0) / 10
    ok, bad = at((limit + 0.01 - v0) / slope), at((limit - 0.01 - v0) / slope)
    assert rule(ok, rid)["status"] == "pass" and rule(bad, rid)["status"] == "fail"
    # values are reported to 1e-6 mm, from positions the exporter has rounded
    assert abs(min(finding_values(ok, rid)) - (limit + 0.01)) < 1e-5
    assert abs(min(finding_values(bad, rid)) - (limit - 0.01)) < 1e-5
    assert margin_disagreements(ok) == [] and margin_disagreements(bad) == []
    others = lambda o: {k: v for k, v in statuses(o).items() if k != rid}
    assert others(ok) == others(bad)


def reshape_template(text, part, dx=0.0, dy=0.0, dz=0.0):
    d = json.loads(text)
    p = d["driverTemplate"][part]
    p["x"], p["y"], p["z"] = p["x"] + dx, p["y"] + dy, p["z"] + dz
    return json.dumps(d)


def spread(text, part, dist):
    """Move the head or hip dist mm further from the shoulder, along its line."""
    t = json.loads(text)["driverTemplate"]
    ux, uz = t[part]["x"] - t["shoulder"]["x"], t[part]["z"] - t["shoulder"]["z"]
    k = dist / math.hypot(ux, uz)
    return reshape_template(text, part, dx=k * ux, dz=k * uz)


@pytest.mark.parametrize("change, ok", [
    (lambda t: spread(t, "head", 0.0009), True),               # within the 0.001 mm tolerance
    (lambda t: spread(t, "head", 0.0011), False),
    (lambda t: spread(t, "head", -0.0011), False),
    (lambda t: spread(t, "hip", 0.0011), False),                # hip to shoulder 490.0011
    (lambda t: reshape_template(t, "head", dy=1.0), False),     # head out of the template's plane
], ids=["head +0.0009", "head +0.0011", "head -0.0011", "hip -0.0011", "head off-plane"])
def test_template_dimensions(checker, change, ok):
    """F.5.6.5: the drawn template must have the rule's 490 mm and 280 mm
    spacings, in one side-view plane. A hand-edited design can break them
    (the exporter's drawing helper cannot)."""
    _, obj, err = checker(change(refframe.build()))
    assert obj is not None, err
    r = rule(obj, "F.5.6.5")
    assert r["status"] == ("pass" if ok else "fail"), r
    (d,) = [f["detail"] for rr in r["readings"] for f in rr["findings"]]
    assert "hip to shoulder" in d and "shoulder to head" in d


def test_exactly_at_an_inclusive_limit_passes(checker):
    """160.000 mm below the top surface: "160 mm or less" is inclusive, and the
    top of a horizontal tube is exact (no square root), so this is a proved pass."""
    _, obj, _ = checker(refframe.build(MHB_Z=1002.7))
    assert rule(obj, "F.5.9.4")["status"] == "pass"


# ---------------------------------------------------------------- input assumptions

LEAN_99 = dict(MH_LEAN_X=1050 * tan(9.9))


def assumption(obj, aid):
    a = [x for x in obj["assumptions"] if x["id"] == aid]
    return a[0] if a else None


def lateral(obj):
    return assumption(obj, "A-LATERAL-PLANE")


def front(obj):
    return assumption(obj, "A-FRONT-PLANE")


def exact_hoops(text):
    """The reference frame with the export rounding at the Main Hoop base
    (x = -2.8e-13 mm, z = 100 + 6e-14 mm) removed: then no input assumption moves anything."""
    d = json.loads(text)
    for n in d["nodes"]:
        if abs(n["x"]) < 1e-9:
            n["x"] = 0
        if abs(n["z"] - 100) < 1e-9:
            n["z"] = 100
    return json.dumps(d)


def test_leaning_hoop_strict_is_undetermined(checker):
    """--strict checks the design exactly as exported. A Main Hoop leaning 9.9
    degrees: the straight legs pass exactly, but the exported corner bends are
    ~1e-14 mm off a plane containing the lateral direction (rounded decimals),
    so their side-view tangents cannot be proved within 10 degrees:
    undetermined, never a false pass."""
    code, obj, _ = checker(refframe.build(**LEAN_99), "--strict")
    # exit 1: the hoop leans forward and its braces run rearward (F.5.9.3)
    assert code == 1 and obj["mode"] == "strict" and rule(obj, "F.5.9.3")["status"] == "fail"
    r = rule(obj, "F.5.8.3.a")
    assert r["status"] == "undetermined" and r["assumptions"] == []
    v = [f["verdict"] for rr in r["readings"] for f in rr["findings"]]
    assert "no" not in v and v.count("unknown") == 2
    a = lateral(obj)
    assert a["applied"] is False and [b["member"] for b in a["bends"]] == ["MH", "MH"]
    assert all(x["assumptions"] == [] for x in obj["rules"])


def test_leaning_hoop_passes_under_lateral_plane(checker):
    """Default mode: the two bends are moved onto their lateral planes (by
    under 1e-13 mm). F.5.8.3.a then passes, marked as depending on
    A-LATERAL-PLANE with its as-exported status; every other rule is reported
    exactly as in strict mode, untagged."""
    _, strict, _ = checker(refframe.build(**LEAN_99), "--strict")
    code, obj, _ = checker(refframe.build(**LEAN_99))
    assert code == 1 and obj["mode"] == "default" and rule(obj, "F.5.9.3")["status"] == "fail"
    r = rule(obj, "F.5.8.3.a")
    assert r["status"] == "pass"
    assert r["assumptions"] == ["A-LEVEL-TUBE", "A-LATERAL-PLANE"] and r["asExportedStatus"] == "undetermined"
    bends = [f["detail"] for rr in r["readings"] for f in rr["findings"] if "bend" in f["detail"]]
    assert len(bends) == 2
    assert all("plane containing the lateral direction" in d and "9.900000°" in d for d in bends)
    assert [x["id"] for x in obj["rules"] if x["assumptions"]] == ["F.5.8.3.a"]
    others = lambda o: {k: v for k, v in statuses(o).items() if k != "F.5.8.3.a"}
    assert others(obj) == others(strict)
    a = lateral(obj)
    assert a["applied"] is True and a["toleranceMm"] == 1e-9 and a["rejected"] == []
    assert [(b["member"], b["segment"]) for b in a["bends"]] == [("MH", 1), ("MH", 3)]
    assert all(0 < b["movedMm"] < 1e-13 for b in a["bends"])


def test_lateral_plane_never_rescues_a_real_lean(checker):
    """10.1 degrees: the straight legs fail exactly, so the rule fails as
    exported, and the idealised design fails too: no tag, exit code 1."""
    code, obj, _ = checker(refframe.build(MH_LEAN_X=1050 * tan(10.1)))
    r = rule(obj, "F.5.8.3.a")
    assert code == 1 and r["status"] == "fail" and r["assumptions"] == []
    assert lateral(obj)["applied"] is True


def via_offset(text, dx):
    """The reference frame with the first Main Hoop bend's via point moved dx
    mm forward, out of the hoop's x = 0 plane (then dx is exactly its distance
    from the plane through its ends that contains the lateral direction)."""
    d = json.loads(text)
    mh = next(m for m in d["members"] if m["id"] == "MH")
    arc = next(s for s in mh["segments"] if s["kind"] == "arc")
    a, b = (next(n for n in d["nodes"] if n["id"] == arc[k]) for k in ("from", "to"))
    assert a["x"] == b["x"] == arc["via"]["x"] == 0
    arc["via"]["x"] = dx
    return json.dumps(d)


@pytest.mark.parametrize("dx, moved", [(9e-10, True), (1e-9, True), (1.1e-9, False), (1e-6, False)])
def test_front_plane_tolerance(checker, base, dx, moved):
    """A Main Hoop bend via point dx mm out of the hoop's x = 0 plane. A-FRONT-PLANE
    (1e-9 mm, inclusive) moves it back, before A-LATERAL-PLANE is considered, so
    only A-FRONT-PLANE is credited. Further off, the hoop is not in a front-view
    plane: the side-view bend and helmet line rules stay undetermined, and the
    bend finding says how far off it is and what A-LATERAL-PLANE would remove."""
    code, obj, err = checker(via_offset(refframe.build(), dx))
    assert obj is not None, err
    r = rule(obj, "F.5.8.3.a")
    if moved:
        assert r["status"] == "pass" and r["assumptions"] == ["A-FRONT-PLANE", "A-LEVEL-TUBE"]
        assert r["asExportedStatus"] == "undetermined"
        assert statuses(obj) == statuses(base)
        assert lateral(obj) is None
        (h,) = front(obj)["hoops"]
        assert h["role"] == "mainHoop" and h["points"] == 3 and abs(h["maxMovedMm"] - dx) <= 1e-3 * dx
    else:
        assert r["status"] == "undetermined" and r["assumptions"] == []
        assert front(obj) is None and lateral(obj) is None
        assert [k for k in TEMPLATE_RULES if rule(obj, k)["status"] == "undetermined"] == ["F.5.6.4.a", "F.5.6.4.b"]
        (d,) = [f["detail"] for rr in r["readings"] for f in rr["findings"] if f["verdict"] == "unknown"]
        assert "removes up to 1e-9 mm" in d and ("1.1e-9 mm off" in d if dx == 1.1e-9 else "1.0e-6 mm off" in d)


def lateral_offset(text, dx):
    """The leaning (9.9 degree) frame with the first Main Hoop bend's via point
    put dx mm off the plane through its ends that contains the lateral
    direction (to float precision, ~1e-14 mm). The hoop is not in a front-view
    plane, so only A-LATERAL-PLANE can apply."""
    d = json.loads(text)
    mh = next(m for m in d["members"] if m["id"] == "MH")
    arc = next(s for s in mh["segments"] if s["kind"] == "arc")
    a, b = (next(n for n in d["nodes"] if n["id"] == arc[k]) for k in ("from", "to"))
    ex, ez = b["x"] - a["x"], b["z"] - a["z"]
    nx, nz = ez / math.hypot(ex, ez), -ex / math.hypot(ex, ez)   # (b - a) x y, normalised
    v = arc["via"]
    off = (v["x"] - a["x"]) * nx + (v["z"] - a["z"]) * nz
    v["x"] += (dx - off) * nx
    v["z"] += (dx - off) * nz
    return json.dumps(d)


@pytest.mark.parametrize("dx, moved", [(9e-10, True), (1.1e-9, False), (1e-6, False)])
def test_lateral_plane_tolerance(checker, dx, moved):
    """A-LATERAL-PLANE moves a bend at most 1e-9 mm off its lateral plane, and
    no further. (Inclusivity at exactly 1e-9 is tested through A-FRONT-PLANE,
    where the offset is an exact decimal; both compare with the same bound.)"""
    code, obj, err = checker(lateral_offset(refframe.build(**LEAN_99), dx))
    assert obj is not None, err
    r = rule(obj, "F.5.8.3.a")
    assert front(obj) is None
    if moved:
        assert r["status"] == "pass" and r["assumptions"] == ["A-LEVEL-TUBE", "A-LATERAL-PLANE"]
        assert r["asExportedStatus"] == "undetermined"
        b = lateral(obj)["bends"][0]
        assert (b["member"], b["segment"]) == ("MH", 1) and abs(b["movedMm"] - dx) <= 1e-3 * dx
    else:
        assert r["status"] == "undetermined" and r["assumptions"] == []
        assert [b["segment"] for b in lateral(obj)["bends"]] == [3]     # the other bend still moves
        d = [f["detail"] for rr in r["readings"] for f in rr["findings"] if f["verdict"] == "unknown"]
        assert any("removes up to 1e-9 mm" in x and ("1.1e-9 mm off" in x if dx == 1.1e-9 else "1.0e-6 mm off" in x)
                   for x in d), d


def test_lateral_plane_text_report(checker):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        f.write(refframe.build(**LEAN_99))
        path = f.name
    try:
        out = subprocess.run([CHECK, path], capture_output=True, text=True, timeout=120).stdout
        strict = subprocess.run([CHECK, path, "--strict"], capture_output=True, text=True, timeout=120).stdout
    finally:
        os.unlink(path)
    assert "Assumptions A-LEVEL-TUBE, A-LATERAL-PLANE applied: 1 rule(s) change verdict" in out
    assert "  A-LATERAL-PLANE: 2 bends are within 1e-9 mm" in out
    assert "PASS F.5.8.3.a [under A-LEVEL-TUBE, A-LATERAL-PLANE; as exported: undetermined]" in out
    assert "Strict mode: A-LEVEL-TUBE, A-LATERAL-PLANE not applied" in strict and "UNDETERMINED F.5.8.3.a\n" in strict


def test_front_plane_text_report(checker):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        f.write(refframe.build())
        path = f.name
    try:
        out = subprocess.run([CHECK, path], capture_output=True, text=True, timeout=120).stdout
    finally:
        os.unlink(path)
    assert "Assumptions A-FRONT-PLANE, A-LEVEL-TUBE applied: 3 rule(s) change verdict" in out
    assert "  A-FRONT-PLANE: mainHoop 2 point(s) moved onto x = 0.000 (at most 2.8e-13 mm)" in out
    assert "PASS F.5.6.4.a [under A-FRONT-PLANE, A-LEVEL-TUBE; as exported: undetermined]" in out


# ---------------------------------------------------------------- hand-computed margins


def values(obj, rid, reading=""):
    rr = next(x for x in rule(obj, rid)["readings"] if x["reading"] == reading)
    return [f["value"] for f in rr["findings"] if "value" in f]


def test_hand_margins_match(base):
    """Formulas worked by hand from the reference frame's parameters agree with
    the verified checker's measured values to 1e-6 mm (a check on the
    measurement reports, independent of the Lean code)."""
    a = refframe.DEFAULTS
    od = 25.4                                   # Size A, the hoops
    r = od / 2
    by = {m["id"]: m for m in refframe.members(dict(a))}
    tol = 1e-6
    # F.5.8.4 inside width
    assert all(abs(v - (2 * a["MH_W"] - od)) < tol for v in values(base, "F.5.8.4"))
    # F.5.9.4 brace attachment below the Main Hoop top surface
    mhb = by["MHB_R"]["pts"]
    assert all(abs(v - (a["Z_MH_TOP"] + r - mhb[0][2])) < tol for v in values(base, "F.5.9.4"))
    # F.6.3.4 Front Hoop brace below the Front Hoop top surface
    fhb = by["FHB_R"]["pts"]
    assert all(abs(v - (a["Z_FH_TOP"] + r - fhb[0][2])) < tol for v in values(base, "F.6.3.4"))
    # F.6.4.4.b upper member top above the lower member bottom (both Size B, 25.4 OD)
    assert all(abs(v - ((a["Z_USIM"] + r) - (a["Z_BASE"] - r))) < tol for v in values(base, "F.6.4.4.b"))
    # F.5.7.4 Front Hoop top minus steering wheel top
    n = a["STEER_N"]
    nz = n[2] / math.sqrt(sum(c * c for c in n))
    sw_top = a["STEER_C"][2] + a["STEER_R"] * math.sqrt(1 - nz ** 2)
    assert abs(values(base, "F.5.7.4")[0] - ((a["Z_FH_TOP"] + r) - sw_top)) < tol
    # F.5.9.5 brace angle to the vertical hoop leg (3D)
    v = [q - p for p, q in zip(mhb[0], mhb[1])]
    ang = math.degrees(math.acos(-v[2] / math.sqrt(sum(c * c for c in v))))
    assert all(abs(x - ang) < 1e-6 for x in values(base, "F.5.9.5", "3D"))
    # F.5.2.1 smallest bend radius
    assert abs(min(values(base, "F.5.2.1")) - min(m["fillets"] for m in by.values() if m["fillets"])) < tol


def test_json_and_exit_codes(checker, base):
    assert base["format"] == "fsae-chassis-check" and base["formatVersion"] == 2
    assert base["mode"] == "default" and [a["id"] for a in base["assumptions"]] == ["A-FRONT-PLANE", "A-LEVEL-TUBE"]
    assert all(("asExportedStatus" in r) == bool(r["assumptions"]) for r in base["rules"])
    assert set(base["summary"]) >= {"pass", "fail", "undetermined", "needs_evidence"}
    code, obj, err = checker('{"format": "nope"}')
    assert code == 3 and obj is None and "design rejected" in err


def test_strict_equals_default_when_nothing_moves(checker, base):
    text = exact_hoops(refframe.build())
    _, default, _ = checker(text)
    _, obj, _ = checker(text, "--strict")
    assert default["assumptions"] == [] and all(r["assumptions"] == [] for r in default["rules"])
    assert statuses(default) == statuses(base)
    assert obj["mode"] == "strict"
    obj["mode"] = "default"
    assert obj == default


def test_unknown_option_is_a_usage_error(checker):
    p = subprocess.run([CHECK, os.path.join(ROOT, "examples", "sample-frame.json"), "--stricter"],
                       capture_output=True, text=True, timeout=120)
    assert p.returncode == 2 and "unknown option --stricter" in p.stderr


def test_report_covers_every_rule_in_scope(base):
    from_text = []
    with open(os.path.join(ROOT, "rules", "chassis-requirements.md"), encoding="utf-8") as f:
        import re
        for line in f:
            m = re.match(r"^(?:#{1,3}\s+)?\*\*((?:F\.[356]|V\.1)\.[\w.]+)", line.strip())
            if m:
                from_text.append(m.group(1))
    reported = {r["id"] for r in base["rules"]}
    assert set(from_text) <= reported
