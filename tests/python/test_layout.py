"""layout-check on the car layout (examples/car-layout/layout.json): the
current layout, one-change mutants, rule boundaries and parser rejections.

Each mutant changes one thing and names the rules whose status must change;
every other rule must keep the current layout's status.
"""

import copy
import json
import os
import re
import subprocess
import tempfile

import pytest

from fsae_export import contract as C
from test_rules import margin_disagreements

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CHECK = os.path.join(ROOT, ".lake", "build", "bin", "layout-check")
LAYOUT = os.path.join(ROOT, "examples", "car-layout", "layout.json")

PLATE = "anti-intrusion plate 1.5 mm steel"
ATT = "standard impact attenuator"
PEDALS = "pedal box"
LIGHT = "brake light"
SWITCH = "primary master switch"

CHECKED = ["V.1.2", "V.1.3.2", "V.1.1.c", "F.8.2.1", "F.8.5.7.a", "F.8.5.7.b", "F.8.6.3.a",
           "T.3.4.2.c", "T.9.3.1.a", "T.9.3.1.c"]


@pytest.fixture(scope="session")
def run():
    subprocess.run(["lake", "build", "layout-check"], cwd=ROOT, check=True, capture_output=True)

    def go(layout, *extra):
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
            f.write(layout if isinstance(layout, str) else json.dumps(layout))
            path = f.name
        try:
            p = subprocess.run([CHECK, path, "--json", *extra], capture_output=True, text=True, timeout=120)
            return p.returncode, (json.loads(p.stdout) if p.stdout.strip() else None), p.stderr
        finally:
            os.unlink(path)

    return go


def load_reference_layout():
    """The fixed reference: layout.py's own layout (the seed build() draws). The committed
    layout.json is the team's live Fusion export and changes as the car does."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("car_layout", os.path.join(ROOT, "examples", "car-layout", "layout.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return json.loads(json.dumps(mod.to_json()))


@pytest.fixture(scope="session")
def layout():
    return load_reference_layout()


@pytest.fixture(scope="session")
def ref_path(layout, tmp_path_factory):
    p = tmp_path_factory.mktemp("layout") / "layout.json"
    p.write_text(json.dumps(layout))
    return str(p)


def statuses(obj):
    return {r["id"]: r["status"] for r in obj["rules"]}


def rule(obj, rid):
    return next(r for r in obj["rules"] if r["id"] == rid)


@pytest.fixture(scope="session")
def base(run, layout):
    code, obj, err = run(layout)
    assert obj is not None, err
    return code, obj


def test_current_layout(base):
    """Every listed rule passes. The brake light, moved from 900 to 500 mm, is 124.32 mm below the shoulder
    circle centre."""
    code, obj = base
    assert code == 0 and obj["scope"] == "the car layout"
    s = statuses(obj)
    assert {k: s[k] for k in CHECKED} == {k: "pass" for k in CHECKED}
    assert s["F.8.6.3.c"] == "pass"              # the battery counts as non-crushable (F.8.6.3.c names batteries)
    assert all(v == "not_yet_formalised" for k, v in s.items() if k not in CHECKED + ["F.8.6.3.c"])
    (f, lat) = rule(obj, "T.3.4.2.c")["readings"][0]["findings"]
    assert f["verdict"] == "yes" and f["value"] == 500 and abs(f["margin"] - (624.3200887377259 - 500)) < 1e-5   # margins are written to 6 decimals
    assert lat["verdict"] == "yes"
    (clear,) = rule(obj, "F.8.6.3.a")["readings"][0]["findings"]
    assert abs(clear["value"] - 50) < 1e-9
    assert margin_disagreements(obj) == []


def test_plate_on_bulkhead_assumption(run, layout, base):
    _, obj = base
    r = rule(obj, "F.8.5.7.a")
    assert r["status"] == "pass" and r["assumptions"] == ["A-PLATE-ON-BULKHEAD"]
    assert r["asExportedStatus"] == "undetermined"
    assert [r["id"] for r in obj["rules"] if r["assumptions"]] == ["F.8.5.7.a"]
    (a,) = obj["assumptions"]
    assert a["id"] == "A-PLATE-ON-BULKHEAD" and a["applied"] is True
    _, strict, _ = run(layout, "--strict")
    assert strict["mode"] == "strict" and strict["assumptions"][0]["applied"] is False
    assert rule(strict, "F.8.5.7.a")["status"] == "undetermined"
    others = lambda o: {k: v for k, v in statuses(o).items() if k != "F.8.5.7.a"}
    assert others(strict) == others(obj)


def box(d, name):
    return d["boxes"][name]


def shift(d, name, axis, dz):
    for k in ("min", "max"):
        box(d, name)[k][axis] += dz


def setp(d, name, axis, v):
    d["points"][name]["at"][axis] = v


def mutate(layout, f):
    d = copy.deepcopy(layout)
    f(d)
    return d


SHOULDER_Z = 624.3200887377259
MUTANTS = [
    # name, change, rules whose status changes, and to what
    ("brake light at 900 mm (the first layout)", lambda d: setp(d, LIGHT, 2, 900), {"T.3.4.2.c": "fail"}),
    ("brake light 1 mm left of centre", lambda d: setp(d, LIGHT, 1, 1), {"T.3.4.2.c": "undetermined"}),
    ("brake light below the wheel centres", lambda d: setp(d, LIGHT, 2, 200), {"T.3.4.2.c": "fail"}),
    ("switch on the left", lambda d: setp(d, SWITCH, 1, 270), {"T.9.3.1.a": "fail"}),
    ("switch on the centreline", lambda d: setp(d, SWITCH, 1, 0), {"T.9.3.1.a": "fail"}),
    ("switch above the shoulder circle", lambda d: setp(d, SWITCH, 2, 730), {"T.9.3.1.c": "fail"}),
    ("attenuator 5 mm to the left", lambda d: shift(d, ATT, 1, 5), {"F.8.5.7.a": "fail"}),
    ("attenuator 210 wide", lambda d: box(d, ATT)["max"].__setitem__(1, 110), {"F.8.5.7.a": "fail",
                                                                                 "F.8.5.7.b": "fail"}),
    ("attenuator custom 210 wide", lambda d: (box(d, ATT).__setitem__("kind", "custom"),
                                              box(d, ATT)["min"].__setitem__(1, -105),
                                              box(d, ATT)["max"].__setitem__(1, 105)), {}),
    ("plate 1.4 mm", lambda d: box(d, PLATE)["max"].__setitem__(0, 1451.4), {"F.8.2.1": "fail"}),
    ("plate aluminium 1.5 mm", lambda d: box(d, PLATE).__setitem__("material", "aluminum"), {"F.8.2.1": "fail"}),
    ("plate composite", lambda d: box(d, PLATE).__setitem__("material", "composite"), {"F.8.2.1": "undetermined"}),
    ("plate not solid", lambda d: box(d, PLATE).__setitem__("construction", "other"), {"F.8.2.1": "fail"}),
    ("pedal box not declared full travel", lambda d: box(d, PEDALS).pop("covers"),
     {"F.8.6.3.a": "undetermined", "F.8.6.3.c": "undetermined"}),
    ("wheelbase 1524.99", lambda d: [d["wheels"][w]["center"].__setitem__(0, -544.99) for w in ("RL", "RR")],
     {"V.1.2": "fail"}),
    ("front track 1500", lambda d: [d["wheels"][w]["center"].__setitem__(1, s * 750) for w, s in (("FL", 1), ("FR", -1))],
     {"V.1.3.2": "fail"}),                                                     # 1120 / 1500 = 0.747
    ("no driver template", lambda d: d.pop("driver95"), {"T.3.4.2.c": "undetermined", "T.9.3.1.c": "undetermined"}),
]


@pytest.mark.parametrize("name, change, changes", MUTANTS, ids=[m[0] for m in MUTANTS])
def test_mutant(run, layout, base, name, change, changes):
    code, obj, err = run(mutate(layout, change))
    assert obj is not None, err
    want = dict(statuses(base[1]))
    want.update(changes)
    got = statuses(obj)
    assert {k: (got[k], want[k]) for k in want if got[k] != want[k]} == {}
    assert code == (1 if "fail" in want.values() else 0)
    assert margin_disagreements(obj) == []


def behind_and_above(d, zmin):
    """The pedal box with its front at x = 1435 (15 mm behind the plate) and its bottom at zmin."""
    box(d, PEDALS).update({"min": [1185, -150, zmin], "max": [1435, 150, zmin + 250]})


def zone_box(d, name, x0, x1, y0, y1):
    d["boxes"][name] = {"min": [x0, y0, 300], "max": [x1, y1, 320], "role": "other"}


# Front left tyre: centre (980, 580), radius 205.5, width 213: zone x 699.5..1260.5, y 473.5..686.5.
BOUNDARIES = [
    # rule, passing change, failing change
    ("V.1.1.c", lambda d: zone_box(d, "probe", 600, 699.5, 500, 520),     # touches the zone's rear line
     lambda d: zone_box(d, "probe", 600, 700.5, 500, 520)),               # 1 mm inside it
    ("V.1.1.c", lambda d: zone_box(d, "probe", 800, 900, 400, 473.5),     # touches the inboard wheel plane
     lambda d: zone_box(d, "probe", 800, 900, 400, 473.51)),
    ("F.8.6.3.a", lambda d: box(d, PEDALS)["max"].__setitem__(0, 1425),    # exactly 25 mm (inclusive)
     lambda d: box(d, PEDALS)["max"].__setitem__(0, 1425.01)),
    ("F.8.6.3.a", lambda d: behind_and_above(d, 462.7),      # 15 mm behind and 20 mm above the face's top edge: 25
     lambda d: behind_and_above(d, 462.69)),
    ("T.3.4.2.c", lambda d: setp(d, LIGHT, 2, SHOULDER_Z), lambda d: setp(d, LIGHT, 2, SHOULDER_Z + 0.001)),
    ("T.3.4.2.c", lambda d: setp(d, LIGHT, 2, 205.5), lambda d: setp(d, LIGHT, 2, 205.499)),
    ("T.9.3.1.c", lambda d: setp(d, SWITCH, 2, SHOULDER_Z + 100), lambda d: setp(d, SWITCH, 2, SHOULDER_Z + 100.001)),
    ("T.9.3.1.c", lambda d: setp(d, SWITCH, 2, SHOULDER_Z - 100), lambda d: setp(d, SWITCH, 2, SHOULDER_Z - 100.001)),
    ("F.8.2.1", lambda d: None, lambda d: box(d, PLATE)["max"].__setitem__(0, 1451.499)),
]


@pytest.mark.parametrize("rid, ok, bad", BOUNDARIES, ids=[f"{b[0]}-{i}" for i, b in enumerate(BOUNDARIES)])
def test_boundary(run, layout, rid, ok, bad):
    _, o1, e1 = run(mutate(layout, ok))
    _, o2, e2 = run(mutate(layout, bad))
    assert rule(o1, rid)["status"] == "pass", (rule(o1, rid), e1)
    assert rule(o2, rid)["status"] == "fail", (rule(o2, rid), e2)
    assert margin_disagreements(o1) == [] and margin_disagreements(o2) == []


def test_pedal_clearance_is_euclidean(run, layout):
    """15 mm behind and 20 mm above the plate's top edge is 25 mm away, not 15 or 20."""
    _, obj, _ = run(mutate(layout, lambda d: behind_and_above(d, 462.7)))
    (f,) = rule(obj, "F.8.6.3.a")["readings"][0]["findings"]
    assert abs(f["value"] - 25) < 1e-9 and f["verdict"] == "yes"


@pytest.mark.parametrize("change, message", [
    (lambda d: d.__setitem__("format", "fsae-chassis-design"), 'expected "fsae-car-layout"'),
    (lambda d: box(d, PLATE).__setitem__("material", "titanium"), 'unknown material "titanium"'),
    (lambda d: box(d, PLATE).pop("role"), 'missing key "role"'),
    (lambda d: box(d, PEDALS).__setitem__("covers", "rest"), 'unknown value "rest"'),
    (lambda d: box(d, ATT).__setitem__("role", "antiIntrusionPlate"), "2 boxes have role antiIntrusionPlate"),
    (lambda d: d["points"][LIGHT].__setitem__("colour", "red"), 'unknown key "colour"'),
    (lambda d: box(d, PEDALS)["min"].__setitem__(0, 1500), "min must be ≤ max"),
    (lambda d: d["wheels"].pop("RR"), "exactly one each of FL, FR, RL, RR"),
    (lambda d: d["wheels"]["FL"].__setitem__("radius", 2.055), "radius"),
])
def test_rejected(run, layout, change, message):
    code, obj, err = run(mutate(layout, change))
    assert code == 3 and obj is None and message in err, err


def test_text_report(ref_path):
    out = subprocess.run([CHECK, ref_path], capture_output=True, text=True, timeout=120).stdout
    assert out.startswith("22 rules in the car layout: 11 pass, 11 not yet formalised")
    assert "PASS T.3.4.2.c" in out and "PASS F.8.5.7.a [under A-PLATE-ON-BULKHEAD" in out
    full = subprocess.run([CHECK, ref_path, "--all"], capture_output=True, text=True, timeout=120).stdout
    assert "NOT YET FORMALISED F.8.6.3.b (pedal clearance to the bulkhead structure" in full


def test_committed_layout_is_accepted(run):
    """The committed layout.json (a Fusion export, or layout.py's seed) parses and checks.
    Its verdicts are the design's, not the tests': only acceptance and margin signs are pinned."""
    with open(LAYOUT, encoding="utf-8") as f:
        live = json.load(f)
    assert live.get("source") in ("fusion", "layout.py")
    code, obj, err = run(live)
    assert code in (0, 1) and obj is not None, err
    assert margin_disagreements(obj) == []


def test_shoulder_radius_matches_contract():
    src = open(os.path.join(ROOT, "Chassis", "Rules", "Layout.lean"), encoding="utf-8").read()
    assert int(re.search(r"def shoulderRadius : Rat := (\d+)", src).group(1)) == C.TEMPLATE_RADII["shoulder"]
