"""chassis-check against the reference frame, deliberate mutants, rule
boundaries, and the AI agent's own hand-computed margins.

Each mutant changes one thing in the reference frame (examples/frame-v2) and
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


def test_reference_frame_passes(base):
    assert margin_disagreements(base) == []
    s = statuses(base)
    assert [k for k, v in s.items() if v == "fail"] == []
    assert [k for k, v in s.items() if v in ("undetermined", "depends_on_interpretation")] == []
    assert s["V.1.4.2"] == "warning"           # 87.3 mm: within the 90 mm limit, above the advised 75 mm
    assert base["summary"]["pass"] == 42


def test_reference_matches_frame_v2(checker, base):
    with open(os.path.join(ROOT, "examples", "frame-v2", "design.json")) as f:
        code, obj, _ = checker(f.read())
    assert statuses(obj) == statuses(base)


def test_agent_original_frame_fails_on_the_diagonals(checker):
    with open(os.path.join(ROOT, "examples", "agent-frame", "original", "design.json")) as f:
        code, obj, _ = checker(f.read())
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


MUTANTS = [
    # name, overrides, rules whose verdict must change, and to what
    ("thin Main Hoop wall 1.9 mm", dict(SECTION={"MH": ("25.4", "1.9")}), {"F.3.2.1": "fail", "F.5.8.1": "fail"}),
    ("aluminium Main Hoop", dict(MATERIAL={"MH": "aluminum"}), {"F.3.2.1": "fail", "F.5.8.1": "fail"}),
    ("uprights 379.98 mm apart", dict(MH_W=202.69), {"F.5.8.4": "fail"}),
    ("brace 160.01 mm below the top", dict(MHB_Z=1002.69), {"F.5.9.4": "fail"}),
    ("brace at 29 degrees", rear_for_angle(29), {"F.5.9.5": "fail"}),
    ("Main Hoop leaning forward 11 degrees", dict(MH_LEAN_X=1050 * tan(11)), {"F.5.8.3.a": "fail"}),
    ("Main Hoop leaning rearward 11 degrees", dict(MH_LEAN_X=-1050 * tan(11)),
     {"F.5.8.3.a": "fail", "F.5.8.3.b": "fail"}),
    ("bend radius 2.9 x OD", dict(MH_FILLET=2.9 * 25.4), {"F.5.2.1": "fail"}),
    ("one Main Hoop Brace missing", dict(DROP=("MHB_L",)), {"F.5.9.2": "fail"}),
    ("diagonal 2.5 mm off the lower tube", dict(SID_LOW_OFFSET=2.5), {"F.6.4.6.a": "fail"}),
    ("upper side impact top 289.99 mm up", dict(Z_USIM=364.59), {"F.6.4.4.b": "fail"}),
    ("upper side impact top 345.01 mm up", dict(Z_USIM=419.61), {"F.6.4.4.b": "fail"}),
    ("steering wheel above the Front Hoop", dict(STEER_C=(800.0, 0.0, 610.0)), {"F.5.7.4": "fail"}),
    ("Front Hoop 251 mm ahead of the wheel", dict(STEER_C=(690.0, 0.0, 540.0)), {"F.5.7.5": "fail"}),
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


def test_exactly_at_an_inclusive_limit_passes(checker):
    """160.000 mm below the top surface: "160 mm or less" is inclusive, and the
    top of a horizontal tube is exact (no square root), so this is a proved pass."""
    _, obj, _ = checker(refframe.build(MHB_Z=1002.7))
    assert rule(obj, "F.5.9.4")["status"] == "pass"


# ---------------------------------------------------------------- input assumption A-LATERAL-PLANE

LEAN_99 = dict(MH_LEAN_X=1050 * tan(9.9))


def lateral(obj):
    a = [x for x in obj["assumptions"] if x["id"] == "A-LATERAL-PLANE"]
    return a[0] if a else None


def test_leaning_hoop_strict_is_undetermined(checker):
    """--strict checks the design exactly as exported. A Main Hoop leaning 9.9
    degrees: the straight legs pass exactly, but the exported corner bends are
    ~1e-14 mm off a plane containing the lateral direction (rounded decimals),
    so their side-view tangents cannot be proved within 10 degrees:
    undetermined, never a false pass."""
    code, obj, _ = checker(refframe.build(**LEAN_99), "--strict")
    assert code == 0 and obj["mode"] == "strict"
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
    assert code == 0 and obj["mode"] == "default"
    r = rule(obj, "F.5.8.3.a")
    assert r["status"] == "pass"
    assert r["assumptions"] == ["A-LATERAL-PLANE"] and r["asExportedStatus"] == "undetermined"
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
def test_lateral_plane_tolerance(checker, base, dx, moved):
    """1e-9 mm is inclusive. A bend further off stays undetermined, and the
    finding says how far off it is and what the assumption would remove."""
    code, obj, err = checker(via_offset(refframe.build(), dx))
    assert obj is not None, err
    r = rule(obj, "F.5.8.3.a")
    if moved:
        assert r["status"] == "pass" and r["assumptions"] == ["A-LATERAL-PLANE"]
        assert r["asExportedStatus"] == "undetermined"
        assert statuses(obj) == statuses(base)
        (b,) = lateral(obj)["bends"]
        assert b["member"] == "MH" and abs(b["movedMm"] - dx) <= 1e-3 * dx
    else:
        assert r["status"] == "undetermined" and r["assumptions"] == []
        assert lateral(obj) is None
        (d,) = [f["detail"] for rr in r["readings"] for f in rr["findings"] if f["verdict"] == "unknown"]
        assert "removes up to 1e-9 mm" in d and ("1.1e-9 mm off" in d if dx == 1.1e-9 else "1.0e-6 mm off" in d)


def test_lateral_plane_text_report(checker):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        f.write(refframe.build(**LEAN_99))
        path = f.name
    try:
        out = subprocess.run([CHECK, path], capture_output=True, text=True, timeout=120).stdout
        strict = subprocess.run([CHECK, path, "--strict"], capture_output=True, text=True, timeout=120).stdout
    finally:
        os.unlink(path)
    assert "Assumption A-LATERAL-PLANE applied: 2 bends" in out
    assert "PASS F.5.8.3.a [under A-LATERAL-PLANE; as exported: undetermined]" in out
    assert "Strict mode: A-LATERAL-PLANE not applied" in strict and "UNDETERMINED F.5.8.3.a\n" in strict


# ---------------------------------------------------------------- the agent's own margins

def load_agent_spec():
    path = os.path.join(ROOT, "examples", "frame-v2", "chassis_spec.py")
    spec = importlib.util.spec_from_file_location("frame_v2_spec", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def values(obj, rid, reading=""):
    rr = next(x for x in rule(obj, rid)["readings"] if x["reading"] == reading)
    return [f["value"] for f in rr["findings"] if "value" in f]


def test_agent_margins_match(base):
    """The agent's hand formulas (examples/frame-v2/chassis_spec.py checks())
    agree with the verified checker's measured values to 1e-6 mm."""
    a = load_agent_spec()
    r = a.OD / 2
    by = {m["id"]: m for m in a.MEMBERS}
    tol = 1e-6
    # F.5.8.4 inside width
    assert all(abs(v - (2 * a.MH_W - a.OD)) < tol for v in values(base, "F.5.8.4"))
    # F.5.9.4 brace attachment below the Main Hoop top surface
    mhb = by["MHB_R"]["pts"]
    assert all(abs(v - (a.Z_MH_TOP + r - mhb[0][2])) < tol for v in values(base, "F.5.9.4"))
    # F.6.3.4 Front Hoop brace below the Front Hoop top surface
    fhb = by["FHB_R"]["pts"]
    assert all(abs(v - (a.Z_FH_TOP + r - fhb[0][2])) < tol for v in values(base, "F.6.3.4"))
    # F.6.4.4.b upper member top above the lower member bottom
    assert all(abs(v - ((a.Z_USIM + r) - (a.Z_BASE - r))) < tol for v in values(base, "F.6.4.4.b"))
    # F.5.7.4 Front Hoop top minus steering wheel top
    sc, sn, sr = a.STEERING["center"], a.STEERING["normal"], a.STEERING["radius"]
    sw_top = sc[2] + sr * math.sqrt(1 - sn[2] ** 2)
    assert abs(values(base, "F.5.7.4")[0] - ((a.Z_FH_TOP + r) - sw_top)) < tol
    # F.5.9.5 brace angle to the vertical hoop leg (3D)
    ang = a._ang((0, 0, -1), a._sub(mhb[1], mhb[0]))
    assert all(abs(v - ang) < 1e-6 for v in values(base, "F.5.9.5", "3D"))
    # F.5.2.1 smallest bend radius
    assert abs(min(values(base, "F.5.2.1")) - min(f for m in a.MEMBERS for f in m["fillets"])) < tol


def test_json_and_exit_codes(checker, base):
    assert base["format"] == "fsae-chassis-check" and base["formatVersion"] == 2
    assert base["mode"] == "default" and base["assumptions"] == []
    assert all(r["assumptions"] == [] and "asExportedStatus" not in r for r in base["rules"])
    assert set(base["summary"]) >= {"pass", "fail", "undetermined", "needs_evidence"}
    code, obj, err = checker('{"format": "nope"}')
    assert code == 3 and obj is None and "design rejected" in err


def test_strict_equals_default_when_no_bend_moves(checker, base):
    _, obj, _ = checker(refframe.build(), "--strict")
    assert obj["mode"] == "strict"
    obj["mode"] = "default"
    assert obj == base


def test_unknown_option_is_a_usage_error(checker):
    p = subprocess.run([CHECK, os.path.join(ROOT, "examples", "frame-v2", "design.json"), "--stricter"],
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
