"""layout-check --frame: the reference frame (tests/python/refframe.py) with a
layout placed around its Front Bulkhead (x = 1500, y ±150, z 100..450, 25.4 mm
round tubes), checking the rules that need both.

The plate is welded to the bulkhead tubes' front (x = 1512.7), so their rear
face is at x = 1487.3: a pedal box ending at x = 1462.3 is exactly 25 mm away.
"""

import copy
import json
import os
import subprocess
import tempfile

import pytest

import refframe
from test_layout import load_reference_layout
from test_rules import margin_disagreements

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CHECK = os.path.join(ROOT, ".lake", "build", "bin", "layout-check")

PLATE = "anti-intrusion plate 1.5 mm steel"
ATT = "standard impact attenuator"
PEDALS = "pedal box"
FRAME_RULES = ["F.8.6.3.b", "F.8.5.6.a", "F.8.4.3", "F.5.6.5", "F.5.6.4.a", "F.5.6.4.b", "F.5.6.4.c",
               "T.1.4.4", "T.9.2.1", "T.1.5.1", "IC.1.2"]
SEAT = "seat Kirkey 16"
INTAKE = "intake and plenum, 20 mm restrictor"


@pytest.fixture(scope="session")
def frame():
    return json.loads(refframe.build())


@pytest.fixture(scope="session")
def layout(frame):
    lay = load_reference_layout()
    lay["wheels"] = {w["position"]: {"center": [w["center"][k] for k in "xyz"], "radius": w["radius"],
                                     "width": w["width"]} for w in frame["wheels"]}
    t = frame["driverTemplate"]
    lay["driver95"] = {p: [t[q]["x"], t[q]["z"]] for p, q in (("hips", "hip"), ("shoulder", "shoulder"), ("head", "head"))}
    B = lay["boxes"]
    B[PLATE].update(min=[1512.7, -162.7, 87.3], max=[1514.2, 162.7, 462.7])
    B[ATT].update(min=[1514.2, -100, 110], max=[1714.2, 100, 210])
    B[PEDALS].update(min=[1200, -150, 100], max=[1450, 150, 350])
    B["steering rack"].update(min=[1300, -250, 210], max=[1340, 250, 250])
    B["master cylinder"] = {"min": [1300, -100, 380], "max": [1400, 100, 420], "role": "nonCrushable"}
    B[SEAT].update(role="seat", min=[230, -200, 113], max=[700, 200, 700])   # side tubes' top is 112.7(+6e-14)
    B["battery"]["role"] = "lowVoltageBattery"                                # top 200; harness bar bottom 727.3
    B[INTAKE].update(role="airIntake", min=[-100, -100, 700], max=[-20, 100, 800])
    B["fuel tank"]["role"] = "fuelSystem"
    lay["points"]["cockpit main switch"]["role"] = "control"                  # z 560; Front Hoop top 732.7
    return lay


@pytest.fixture(scope="session")
def run():
    subprocess.run(["lake", "build", "layout-check"], cwd=ROOT, check=True, capture_output=True)

    def go(layout, frame, *extra):
        paths = []
        try:
            for obj in (layout, frame):
                with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
                    json.dump(obj, f)
                    paths.append(f.name)
            p = subprocess.run([CHECK, paths[0], "--frame", paths[1], "--json", *extra],
                               capture_output=True, text=True, timeout=120)
            return p.returncode, (json.loads(p.stdout) if p.stdout.strip() else None), p.stderr
        finally:
            for q in paths:
                os.unlink(q)

    return go


def statuses(obj):
    return {r["id"]: r["status"] for r in obj["rules"]}


def rule(obj, rid):
    return next(r for r in obj["rules"] if r["id"] == rid)


def with_diagonal(frame, pairs=(("N29", "N32"),)):
    f = copy.deepcopy(frame)
    for k, (a, b) in enumerate(pairs):
        f["members"].append({"id": f"FBD{k}", "role": "frontBulkheadDiagonal", "material": "steel",
                             "section": {"shape": "round", "od": 25.4, "wall": 1.25},
                             "segments": [{"kind": "line", "from": a, "to": b}]})
    return f


@pytest.fixture(scope="session")
def base(run, layout, frame):
    code, obj, err = run(layout, with_diagonal(frame))
    assert obj is not None, err
    return code, obj


def test_layout_and_frame_pass(base):
    code, obj = base
    s = statuses(obj)
    assert obj["scope"] == "the car layout and frame" and code == 1    # T.5.5.4, below
    assert {k: s[k] for k in FRAME_RULES} == {k: "pass" for k in FRAME_RULES}
    # the reference layout has no floor, head restraint, chain or wheel-travel data: those wait for it
    no_data = {"T.1.7.2", "T.1.7.3", "T.2.8", "V.3.1.1",
               "T.5.2.2.a", "T.5.2.2.b", "T.5.2.7.b", "T.5.2.7.c",
               "T.2.5.4.a", "T.2.5.5", "T.2.6.2", "T.2.6.3.a", "T.2.7.2.a", "T.2.4.1",   # no harness anchors
               "T.3.1.3", "T.3.1.4", "T.2.6.1",
               "F.9.1.1.a", "F.9.1.1.b", "IC.5.4.1", "IC.5.4.2.a", "IC.5.4.2.b", "IC.5.4.3",   # no fuel components
               "VE.2.1.2.d", "VE.2.1.2.e", "VE.2.1.2.f", "VE.2.1.2.g", "VE.2.1.2.h", "VE.2.1.2.i",
               "IC.7.2.2.a", "IC.7.2.2.b",   # no jacking point or exhaust outlet
               "T.2.5.4.b",                                                      # no brake parts
               "T.1.1",                        # the reference frame's side tubes are narrower than the template
               "V.3.2.4.a",                    # no steering axis data
               "IC.2.4.2", "IC.2.4.3", "IC.3.1.1",   # no declared intake components
               "V.1.4.1",                      # no wheel travel
               "IC.9.1.1", "IC.9.2.1", "IC.9.2.2.a", "IC.9.2.2.b", "IC.9.3.2.a", "IC.9.3.2.b",   # no circuit
               "IC.9.4.1.a", "IC.9.4.1.b", "T.3.3.2.a", "T.3.3.2.b", "T.3.3.3", "T.3.3.4", "T.3.3.5",
               "T.9.4.1", "T.9.4.3.b", "T.9.4.3.c",
               "IC.7.2.3"}                                                        # no exhaust
    # the reference layout has no drain holes, and its fuel tank reaches the seat: T.5.5.4 fails
    assert s["T.5.5.4"] == "fail"
    assert [k for k, v in s.items() if v in ("fail", "undetermined", "depends_on_interpretation")
            and k not in no_data and k != "T.5.5.4"] == []
    assert all(s[k] in ("undetermined", "pass") for k in no_data)
    assert "F.5.6.4" not in s and "F.8.6.3.b" in s       # the waiting row is replaced by the checks
    assert margin_disagreements(obj) == []


def test_attenuator_centred_on_the_real_bulkhead(base, run, layout, frame):
    """With a bulkhead in the design, F.8.5.7.a needs no assumption."""
    _, obj = base
    r = rule(obj, "F.8.5.7.a")
    assert r["status"] == "pass" and r["assumptions"] == []
    assert all(a["id"] != "A-PLATE-ON-BULKHEAD" for a in obj["assumptions"])
    lay = copy.deepcopy(layout)
    for k in ("min", "max"):
        lay["boxes"][ATT][k][1] += 1
    _, o, _ = run(lay, with_diagonal(frame))
    assert rule(o, "F.8.5.7.a")["status"] == "fail"


def test_template_rules_use_the_frame_assumptions(base, run, layout, frame):
    _, obj = base
    for rid in ("F.5.6.4.a", "F.5.6.4.b"):
        assert rule(obj, rid)["assumptions"] == ["A-FRONT-PLANE", "A-LEVEL-TUBE"]
    _, strict, _ = run(layout, with_diagonal(frame), "--strict")
    assert rule(strict, "F.5.6.4.a")["status"] == "undetermined"


def pedal_front(x):
    def f(lay):
        lay["boxes"][PEDALS]["max"][0] = x
    return f


def att_bottom(z):
    def f(lay):
        lay["boxes"][ATT].update(min=[1514.2, -100, z], max=[1714.2, 100, z + 100])
    return f


def mutated(layout, f):
    lay = copy.deepcopy(layout)
    f(lay)
    return lay


@pytest.mark.parametrize("rid, ok, bad", [
    ("F.8.6.3.b", pedal_front(1462.3), pedal_front(1462.31)),      # exactly 25 mm to the tube outside passes
    ("F.8.5.6.a", att_bottom(262.29), att_bottom(262.31)),          # SIL bottom 87.3 + 175
    ("F.8.6.3.c", lambda l: l["boxes"]["master cylinder"]["min"].__setitem__(2, 375),   # 25 above the pedal box
     lambda l: l["boxes"]["master cylinder"]["min"].__setitem__(2, 374.99)),
])
def test_boundary(run, layout, frame, rid, ok, bad):
    _, o1, e1 = run(mutated(layout, ok), with_diagonal(frame))
    _, o2, e2 = run(mutated(layout, bad), with_diagonal(frame))
    assert rule(o1, rid)["status"] == "pass", (rule(o1, rid), e1)
    assert rule(o2, rid)["status"] == "fail", (rule(o2, rid), e2)
    assert margin_disagreements(o1) == [] and margin_disagreements(o2) == []


def test_pedals_too_close_to_the_bulkhead_like_the_car(run, layout, frame):
    """30 mm to the plate's rear face passes F.8.6.3.a; the tubes behind the plate are 4.6 mm away."""
    lay = mutated(layout, pedal_front(1482.7))
    _, obj, _ = run(lay, with_diagonal(frame))
    assert rule(obj, "F.8.6.3.a")["status"] == "pass"
    r = rule(obj, "F.8.6.3.b")
    assert r["status"] == "fail"
    near = min(f["value"] for rr in r["readings"] for f in rr["findings"])
    assert abs(near - 4.6) < 1e-3


@pytest.mark.parametrize("pairs, status", [
    ((), "undetermined"),                              # no diagonal: needs one, or F.8.4.3.b test evidence
    ((("N29", "N32"),), "pass"),                       # corner to opposite corner
    ((("N31", "N30"),), "pass"),                       # the other diagonal
    ((("N29", "N30"),), "undetermined"),               # along an edge (same y): not a diagonal
])
def test_bulkhead_diagonal(run, layout, frame, pairs, status):
    _, obj, _ = run(layout, with_diagonal(frame, pairs))
    assert rule(obj, "F.8.4.3")["status"] == status


def test_x_brace_through_a_centre_node(run, layout, frame):
    f = copy.deepcopy(frame)
    f["nodes"].append({"id": "NC", "x": 1500, "y": 0, "z": 275})
    f = with_diagonal(f, (("N29", "NC"), ("NC", "N32"), ("N31", "NC"), ("NC", "N30")))
    _, obj, err = run(layout, f)
    assert obj is not None, err
    assert rule(obj, "F.8.4.3")["status"] == "pass"


def test_no_frame_rules_without_frame(layout):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump(layout, fh)
        path = fh.name
    try:
        obj = json.loads(subprocess.run([CHECK, path, "--json"], capture_output=True, text=True).stdout)
    finally:
        os.unlink(path)
    s = statuses(obj)
    assert s["F.8.6.3.b"] == "not_yet_formalised" and "F.5.6.4.a" not in s
    assert rule(obj, "F.8.5.7.a")["assumptions"] == ["A-PLATE-ON-BULKHEAD"]


def test_master_switch_proximity_is_reported_not_decided(base):
    _, obj = base
    r = rule(obj, "T.9.3.1.b")
    assert r["status"] == "needs_evidence"
    (f,) = [f for rr in r["readings"] for f in rr["findings"]]
    assert f["unit"] == "mm" and f["value"] > 0 and "no limit in the rule" in f["detail"]


def point_z(name, z):
    def f(lay):
        lay["points"][name]["at"][2] = z
    return f


def battery_top(z):
    def f(lay):
        lay["boxes"]["battery"]["max"][2] = z
    return f


@pytest.mark.parametrize("rid, ok, bad", [
    # the Front Hoop's top (732.7) is on a bend, enclosed to well under 0.01 mm
    ("T.1.4.4", point_z("cockpit main switch", 732.69), point_z("cockpit main switch", 732.71)),
    ("T.9.2.1", battery_top(727.29), battery_top(727.3)),                                         # strictly below
])
def test_strict_heights(run, layout, frame, rid, ok, bad):
    _, o1, _ = run(mutated(layout, ok), with_diagonal(frame))
    _, o2, _ = run(mutated(layout, bad), with_diagonal(frame))
    assert rule(o1, rid)["status"] == "pass" and rule(o2, rid)["status"] == "fail"
    assert margin_disagreements(o1) == [] and margin_disagreements(o2) == []


def level_side_tubes(frame):
    """The reference frame with its 6e-14 mm export rounding at z = 100 removed."""
    f = copy.deepcopy(frame)
    for n in f["nodes"]:
        if abs(n["z"] - 100) < 1e-9:
            n["z"] = 100
    return f


def seat_bottom(z):
    def f(lay):
        lay["boxes"][SEAT]["min"][2] = z
    return f


def test_seat_exactly_at_the_tube_top_passes(run, layout, frame):
    """T.1.5.1.a is inclusive: a seat exactly on the level side tubes' top (112.7) passes. 0.01 mm lower
    is never a pass (it is undetermined: (b) is not formalised, and sloped tubes from the same corner
    nodes tie for lowest)."""
    f = with_diagonal(level_side_tubes(frame))
    _, at, _ = run(mutated(layout, seat_bottom(112.7)), f)
    _, below, _ = run(mutated(layout, seat_bottom(112.69)), f)
    assert rule(at, "T.1.5.1")["status"] == "pass"
    r = rule(below, "T.1.5.1")
    assert r["status"] == "undetermined"
    assert any("z = 112.700" in x["detail"] for rr in r["readings"] for x in rr["findings"])


def test_seat_at_the_limit_with_export_rounding_passes_under_level_tube(run, layout, frame):
    """The side tubes are 6e-14 mm off level as exported, so 112.7 cannot be proved either way
    (--strict). A-LEVEL-TUBE levels them, and the seat exactly on their top passes, marked."""
    lay, f = mutated(layout, seat_bottom(112.7)), with_diagonal(frame)
    _, obj, _ = run(lay, f)
    r = rule(obj, "T.1.5.1")
    assert r["status"] == "pass" and "A-LEVEL-TUBE" in r["assumptions"]
    assert r["asExportedStatus"] == "undetermined"
    (lv,) = [a for a in obj["assumptions"] if a["id"] == "A-LEVEL-TUBE"]
    assert lv["applied"] and all(0 < t["maxMovedMm"] < 1e-12 for t in lv["tubes"])
    _, strict, _ = run(lay, f, "--strict")
    assert rule(strict, "T.1.5.1")["status"] == "undetermined"


def test_level_tube_never_rescues_a_real_slope(run, layout, frame):
    """Side tubes 0.01 mm off level are far outside 1e-9 mm: nothing moves, the seat stays undetermined."""
    f = with_diagonal(level_side_tubes(frame))
    for n in f["nodes"]:
        if n["z"] == 100 and n["x"] > 100:
            n["z"] = 100.01
    _, obj, _ = run(mutated(layout, seat_bottom(112.7)), f)
    r = rule(obj, "T.1.5.1")
    assert r["status"] == "undetermined" and "A-LEVEL-TUBE" not in r["assumptions"]


def test_intake_outside_the_envelope_fails(run, layout, frame):
    """The intake's top above the Main Hoop's top (1162.7) is outside in side and front view: a proved fail."""
    lay = mutated(layout, lambda l: l["boxes"][INTAKE].update(min=[-100, -100, 1100], max=[-20, 100, 1200]))
    _, obj, _ = run(lay, with_diagonal(frame))
    r = rule(obj, "IC.1.2")
    assert r["status"] == "fail"
    (bad,) = [f for rr in r["readings"] for f in rr["findings"] if f["verdict"] == "no"]
    assert "1200.000) outside" in bad["detail"]


def test_intake_behind_the_rear_axle_fails_in_side_view(run, layout, frame):
    lay = mutated(layout, lambda l: l["boxes"][INTAKE].update(min=[-430, -150, 660], max=[-80, 150, 900]))
    _, obj, _ = run(lay, with_diagonal(frame))
    (bad,) = [f for rr in rule(obj, "IC.1.2")["readings"] for f in rr["findings"] if f["verdict"] == "no"]
    assert "side view" in bad["detail"] and "front view inside" in bad["detail"]


def test_usage_and_rejection(layout, frame):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump(layout, fh)
        path = fh.name
    try:
        p = subprocess.run([CHECK, path, "--frame"], capture_output=True, text=True)
        assert p.returncode == 2 and "usage" in p.stderr
        p = subprocess.run([CHECK, path, "--frame", path], capture_output=True, text=True)
        assert p.returncode == 3 and "frame rejected" in p.stderr
    finally:
        os.unlink(path)


def steering_suspension(left=25, right=25):
    corner = {"wheelZStatic": 228.6, "wheelZFullBump": 253.6, "wheelZFullDroop": 203.6,
              "maxSteerLeftDeg": left, "maxSteerRightDeg": right}
    fl = dict(corner, kingpinLower=[1330, 560, 110], kingpinUpper=[1322, 545, 330])
    fr = dict(corner, kingpinLower=[1330, -560, 110], kingpinUpper=[1322, -545, 330],
              maxSteerLeftDeg=right, maxSteerRightDeg=left)
    return {"format": "fsae-suspension", "formatVersion": 1, "drive": "RWD", "corners": {"FL": fl, "FR": fr}}


def run_with_suspension(run, layout, frame, susp):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(susp, f)
    try:
        return run(layout, with_diagonal(frame), "--suspension", f.name)
    finally:
        os.unlink(f.name)


# A box 50 mm inboard of the FL tyre's inner face, near its front: the tyre reaches it only when
# turned right by more than about 15 degrees.
PROBE = {"min": [1480, 440, 200], "max": [1500, 460, 260], "role": "other"}


def test_steered_tyre_clear(run, layout, frame):
    code, obj, err = run_with_suspension(run, layout, frame, steering_suspension())
    assert obj is not None, err
    r = rule(obj, "V.3.2.4.a")
    assert r["status"] == "pass", r


def test_steered_tyre_meets_a_part_only_when_turned(run, layout, frame):
    lay = copy.deepcopy(layout)
    lay["boxes"]["probe"] = PROBE
    code, obj, err = run_with_suspension(run, lay, frame, steering_suspension())
    assert obj is not None, err
    r = rule(obj, "V.3.2.4.a")
    assert r["status"] == "undetermined"
    assert "probe" in json.dumps(r)
    code, obj, err = run_with_suspension(run, lay, frame, steering_suspension(left=5, right=5))
    assert rule(obj, "V.3.2.4.a")["status"] == "pass"


def test_steering_needs_the_axis(run, layout, frame):
    susp = steering_suspension()
    del susp["corners"]["FL"]["kingpinUpper"]
    code, obj, err = run_with_suspension(run, layout, frame, susp)
    assert rule(obj, "V.3.2.4.a")["status"] == "undetermined"


def with_intake(layout, restrictor=None, throttle_order=0, extra=None):
    lay = copy.deepcopy(layout)
    B = lay["boxes"]
    B[INTAKE].update(intakeComponent="plenum", flowOrder=2)
    B["throttle body"] = {"min": [-60, -30, 720], "max": [-20, 30, 780], "role": "airIntake",
                          "intakeComponent": "throttleBody", "flowOrder": throttle_order}
    B["restrictor"] = dict({"min": [-100, -20, 720], "max": [-60, 20, 780], "role": "airIntake",
                            "intakeComponent": "restrictor", "flowOrder": 1, "innerDiameterMm": 20,
                            "fuel": "gasoline"}, **(restrictor or {}))
    B.update(extra or {})
    return lay


def test_intake_declared_naturally_aspirated(run, layout, frame):
    code, obj, err = run(with_intake(layout), with_diagonal(frame))
    assert obj is not None, err
    s = statuses(obj)
    assert [s[k] for k in ("IC.2.4.2", "IC.2.4.3", "IC.3.1.1")] == ["pass"] * 3
    assert s["IC.2.4.1"] == "needs_evidence"


@pytest.mark.parametrize("lay_args,rid,status", [
    ({"throttle_order": 1.5}, "IC.2.4.2", "fail"),                          # throttle after the restrictor
    ({"restrictor": {"innerDiameterMm": 20.01}}, "IC.2.4.3", "fail"),
    ({"restrictor": {"innerDiameterMm": 19.5, "fuel": "e85"}}, "IC.2.4.3", "fail"),
    ({"restrictor": {"innerDiameterMm": 19.5, "fuel": None}}, "IC.2.4.3", "undetermined"),
    ({"restrictor": {"innerDiameterMm": 19, "fuel": None}}, "IC.2.4.3", "pass"),
    ({"extra": {"second restrictor": {"min": [-140, -20, 720], "max": [-100, 20, 780], "role": "airIntake",
                                      "intakeComponent": "restrictor", "flowOrder": 1.2}}}, "IC.2.4.1", "fail"),
    ({"extra": {"turbo": {"min": [-140, -20, 720], "max": [-100, 20, 780], "role": "airIntake",
                          "intakeComponent": "compressor", "flowOrder": 1.5}}}, "IC.2.4.2", "fail"),
])
def test_intake_declarations(run, layout, frame, lay_args, rid, status):
    lay = with_intake(layout, **lay_args)
    for b in lay["boxes"].values():
        if b.get("fuel", "") is None:
            del b["fuel"]
    code, obj, err = run(lay, with_diagonal(frame))
    assert obj is not None, err
    assert statuses(obj)[rid] == status, rule(obj, rid)


@pytest.mark.parametrize("drive, message", [
    ("RWD", None), ("FWD", None), ("AWD", None),
    (None, "drive: missing"), ("rwd", "drive: unknown value"), ("", "drive: unknown value"), (4, "drive: expected a string"),
])
def test_drive_must_be_declared(run, layout, frame, drive, message):
    susp = travel_suspension()
    del susp["drive"]
    if drive is not None:
        susp["drive"] = drive
    code, obj, err = run_with_suspension(run, layout, frame, susp)
    if message is None:
        assert obj is not None, err
    else:
        assert code == 3 and message in err


@pytest.mark.parametrize("sprocket", ["drive", "driven"])
@pytest.mark.parametrize("teeth, accepted", [
    (14, True), (None, False), (0, False), (-14, False), (14.5, False), ("14", False),
])
def test_sprocket_teeth_must_be_declared(run, layout, frame, sprocket, teeth, accepted):
    chain = copy.deepcopy(CHAIN)
    del chain[sprocket]["teeth"]
    if teeth is not None:
        chain[sprocket]["teeth"] = teeth
    code, obj, err = run_with_suspension(run, layout, frame, dict(travel_suspension(), chain=chain))
    if accepted:
        assert obj is not None, err
    else:
        assert code == 3 and f"chain.{sprocket}" in err and "teeth" in err


def travel_suspension(bump=25, droop=25):
    corners = {k: {"wheelZStatic": 228.6, "wheelZFullBump": 228.6 + bump, "wheelZFullDroop": 228.6 - droop}
               for k in ("FL", "FR", "RL", "RR")}
    return {"format": "fsae-suspension", "formatVersion": 1, "drive": "RWD", "corners": corners}


def test_ground_clearance_over_the_travel(run, layout, frame):
    code, obj, err = run_with_suspension(run, layout, frame, travel_suspension())
    assert obj is not None, err
    r = rule(obj, "V.1.4.1")
    assert r["status"] == "pass", r
    assert rule(obj, "V.1.4.2.a")["status"] == "needs_evidence"


def test_ground_clearance_with_too_much_bump(run, layout, frame):
    code, obj, err = run_with_suspension(run, layout, frame, travel_suspension(bump=200))
    assert rule(obj, "V.1.4.1")["status"] == "undetermined"


def test_ground_clearance_counts_pitch(run, layout, frame):
    # 7 mm up at the front overhang: clear of 5 mm heave, but pitching front bump 5 + rear droop 5 drops it
    # 7.4 mm there (5 + 10 * 390 / 1630); with no droop the drop is 6.2 mm
    lay = copy.deepcopy(layout)
    lay["boxes"]["splitter"] = {"min": [1700, -100, 7], "max": [1720, 100, 12], "role": "other"}
    code, obj, err = run_with_suspension(run, lay, frame, travel_suspension(bump=5, droop=5))
    assert rule(obj, "V.1.4.1")["status"] == "undetermined"
    code, obj, err = run_with_suspension(run, lay, frame, travel_suspension(bump=5, droop=0))
    assert rule(obj, "V.1.4.1")["status"] == "pass"


# ---------------------------------------------------------------- T.7 bodywork and aerodynamic devices
# Reference wheels: front axle x 1330, rear -300; tyre radius 228.6, width 177.8, centres |y| 600 (front),
# 575 (rear): front outer faces |y| 688.9, inner 511.1; rear outer 663.9, inner 486.1. Ground z 0.
# The head restraint padding's rear face (the Head Restraint Plane) is at x -50.

NOSE = {"min": [1520, -130, 95], "max": [1700, 130, 245], "role": "bodywork", "forwardEdgeRadiusMm": 40}
HEAD = {"min": [-50, -100, 900], "max": [0, 100, 1100], "role": "headRestraint"}


def with_body(layout, **boxes):
    lay = copy.deepcopy(layout)
    lay["boxes"]["head restraint"] = HEAD
    lay["boxes"]["nose"] = dict(NOSE)
    for k, v in boxes.items():
        if v is None:
            lay["boxes"].pop(k, None)
        else:
            lay["boxes"][k] = v
    return lay


def t7(run, layout, frame, **boxes):
    code, obj, err = run_with_suspension(run, with_body(layout, **boxes), frame, travel_suspension())
    assert obj is not None, err
    return statuses(obj), obj


def test_bodywork_nose(run, layout, frame):
    s, _ = t7(run, layout, frame)
    assert {k: s[k] for k in ("T.7.4", "T.7.7.2", "T.7.5", "T.7.6", "T.7.7.1", "T.7.1.4", "T.7.1.5")} == {
        k: "pass" for k in ("T.7.4", "T.7.7.2", "T.7.5", "T.7.6", "T.7.7.1", "T.7.1.4", "T.7.1.5")}
    assert all(s[k] == "needs_evidence" for k in ("T.7.2.4", "T.7.2.3", "T.7.1.2", "T.7.1.3"))


@pytest.mark.parametrize("radius, status", [(37.9, "fail"), (None, "needs_evidence"), (38, "needs_evidence")])
def test_nose_edge_radius(run, layout, frame, radius, status):
    nose = dict(NOSE)
    if radius is None:
        nose.pop("forwardEdgeRadiusMm")
    else:
        nose["forwardEdgeRadiusMm"] = radius
    s, _ = t7(run, layout, frame, nose=nose)
    assert s["T.7.2.4"] == status


def test_panel_behind_the_nose_is_shielded(run, layout, frame):
    """A panel wholly behind the nose and inside its front-view rectangle needs no declared radius."""
    s, obj = t7(run, layout, frame, panel={"min": [1400, -100, 120], "max": [1500, 100, 200], "role": "bodywork"})
    assert s["T.7.2.4"] == "needs_evidence"
    found = {f["subject"]: f["verdict"] for rr in rule(obj, "T.7.2.4")["readings"] for f in rr["findings"]}
    assert found["panel"] == "yes"


@pytest.mark.parametrize("top, status", [(500, "pass"), (520, "fail")])
def test_side_pod_outside_the_400_mm_planes(run, layout, frame, top, status):
    """Between the axles but reaching |y| 450 and ahead of the Head Restraint Plane: outside the Rear
    Aerodynamic Zone, so at most 500 mm (T.7.7.2 read with T.7.7.1)."""
    s, _ = t7(run, layout, frame, pod={"min": [-200, 320, 140], "max": [0, 450, top], "role": "bodywork"})
    assert s["T.7.7.2"] == status


def test_tall_bodywork_inside_the_zone(run, layout, frame):
    s, _ = t7(run, layout, frame, cover={"min": [0, -300, 400], "max": [900, 300, 900], "role": "bodywork"})
    assert s["T.7.7.2"] == "pass"


def test_bodywork_over_a_tyre(run, layout, frame):
    s, _ = t7(run, layout, frame, fender={"min": [1300, 550, 300], "max": [1360, 650, 320], "role": "bodywork"})
    assert s["T.7.4"] == "fail"


@pytest.mark.parametrize("box, rid, status", [
    ({"min": [1600, -400, 30], "max": [2258, 400, 80]}, "T.7.5", "pass"),     # 700.0 mm ahead of 1558.6
    ({"min": [1600, -400, 30], "max": [2259, 400, 80]}, "T.7.5", "fail"),
    ({"min": [1600, -700, 30], "max": [1800, 400, 80]}, "T.7.6", "fail"),     # past the FR outer face
    ({"min": [1600, -500, 30], "max": [1800, 500, 260]}, "T.7.7.1", "pass"),  # ahead but inboard of 511.1: 500 applies
    ({"min": [1600, -600, 30], "max": [1800, 600, 260]}, "T.7.7.1", "fail"),  # outboard of the inner faces, 260 > 250
    ({"min": [1600, -600, 30], "max": [1800, 600, 250]}, "T.7.7.1", "pass"),
    ({"min": [-700, -400, 900], "max": [-550, 400, 1200]}, "T.7.7.1", "pass"),  # rear wing in the zone
    ({"min": [-700, -400, 900], "max": [-550, 400, 1201]}, "T.7.7.1", "fail"),
    ({"min": [-700, -500, 900], "max": [-550, 400, 1100]}, "T.7.6", "fail"),    # outboard of the RR inner face
])
def test_aero_device(run, layout, frame, box, rid, status):
    s, _ = t7(run, layout, frame, wing=dict(box, role="aeroDevice"))
    assert s[rid] == status
    assert s["T.7.1.4"] == s["T.7.1.5"] == "undetermined"


# ---------------------------------------------------------------- Shutdown Circuit (IC.9, T.3.3, T.9.4)

def circuit():
    sw = lambda i, k, a, b, **kw: dict(id=i, kind=k, actuation="direct", normally="closed", contacts=[[a, b]], **kw)
    return {
        "format": "fsae-lv-circuit", "formatVersion": 1,
        "sources": [{"id": "BAT", "kind": "battery", "positive": "BAT+"},
                    {"id": "ALT", "kind": "alternator", "positive": "ALT+"}],
        "switches": [
            dict(id="PMS", kind="primaryMasterSwitch", actuation="direct", normally="closed",
                 contacts=[["BAT+", "MAIN"], ["ALT+", "MAIN"]]),
            sw("CMS", "cockpitMainSwitch", "SD0", "SD1", type="pushPull", diameterMm=40),
            sw("BOTS", "brakeOverTravelSwitch", "SD1", "SD2", type="pushPull", latching=True, driverResettable=False),
            sw("INERTIA", "inertiaSwitch", "SD2", "SD3", latching=True),
            dict(id="START", kind="pushButton", actuation="direct", normally="open", contacts=[["MAINF", "SOL"]])],
        "fuses": [{"id": "F1", "ratingA": 5, "from": "MAIN", "to": "SD0"},
                  {"id": "F2", "ratingA": 30, "from": "MAIN", "to": "MAINF"},
                  {"id": "F3", "ratingA": 20, "from": "RUN", "to": "RUNF"}],
        "relays": [{"id": "K_RUN", "kind": "relay", "coil": "SD3", "contacts": [["MAINF", "RUN"]]},
                   {"id": "K_FP", "kind": "relay", "coil": "FPT", "contacts": [["RUNF", "FP+"]]},
                   {"id": "K_ST", "kind": "solenoid", "coil": "SOL", "contacts": [["MAIN", "ST+"]]}],
        "controllers": [{"id": "ECU", "kind": "engineControlUnit", "supply": "RUNF", "outputs": ["FPT", "IGN", "INJ"]}],
        "loads": [{"id": "FUEL_PUMP", "kind": "fuelPump", "supply": "FP+"},
                  {"id": "COILS", "kind": "ignition", "supply": "RUNF", "switchedBy": "IGN"},
                  {"id": "INJ", "kind": "injectors", "supply": "RUNF", "switchedBy": "INJ"},
                  {"id": "STARTER", "kind": "starter", "supply": "ST+"},
                  {"id": "DASH", "kind": "other", "supply": "MAINF"}]}


CIRCUIT_RULES = ("IC.9.1.1", "IC.9.2.1", "IC.9.2.2.a", "IC.9.2.2.b", "IC.9.3.2.a", "IC.9.3.2.b", "IC.9.4.1.a",
                 "IC.9.4.1.b", "T.3.3.2.a", "T.3.3.2.b", "T.3.3.3", "T.3.3.4", "T.3.3.5", "T.9.4.1", "T.9.4.3.b",
                 "T.9.4.3.c")


def run_circuit(run, layout, frame, circ):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(circ, f)
    try:
        return run(layout, frame, "--circuit", f.name)
    finally:
        os.unlink(f.name)


def circ_status(run, layout, frame, circ):
    code, obj, err = run_circuit(run, layout, frame, circ)
    assert obj is not None, err
    return statuses(obj)


def test_circuit_passes(run, layout, frame):
    s = circ_status(run, layout, frame, circuit())
    assert {k: s[k] for k in CIRCUIT_RULES} == {k: "pass" for k in CIRCUIT_RULES}
    assert all(s[k] == "needs_evidence" for k in ("IC.9.1.2", "IC.9.1.3", "T.9.4.2", "T.9.4.3.a"))


def mutate(f):
    c = circuit()
    f(c)
    return c


def sw(c, i):
    return next(x for x in c["switches"] if x["id"] == i)


def load(c, i):
    return next(x for x in c["loads"] if x["id"] == i)


@pytest.mark.parametrize("change, expect", [
    # the fuel pump fed from the always-live bus: no shutdown component cuts it
    (lambda c: load(c, "FUEL_PUMP").update(supply="MAINF"),
     {"IC.9.2.1": "fail", "IC.9.2.2.a": "fail", "IC.9.2.2.b": "fail", "T.3.3.3": "fail", "T.3.3.5": "fail",
      "T.9.4.3.b": "fail"}),
    # a load straight on the battery: not all battery current passes the PMS
    (lambda c: c["loads"].append({"id": "HORN", "kind": "other", "supply": "BAT+"}), {"IC.9.3.2.a": "fail"}),
    # a fuse from the battery around the PMS: fuses conduct both ways, so it also feeds the run relay's coil
    (lambda c: c["fuses"].append({"id": "F9", "ratingA": 5, "from": "BAT+", "to": "MAINF"}),
     {"IC.9.3.2.a": "fail", "IC.9.2.1": "fail", "IC.9.2.2.a": "fail", "IC.9.2.2.b": "fail"}),
    (lambda c: sw(c, "PMS").update(actuation="relay"), {"IC.9.3.2.b": "fail"}),
    # the PMS behind a relay: its battery side is reached only through the relay
    (lambda c: (sw(c, "PMS").update(contacts=[["BATR", "MAIN"], ["ALT+", "MAIN"]]),
                c["relays"].append({"id": "K_M", "kind": "relay", "coil": "BAT+", "contacts": [["BAT+", "BATR"]]})),
     {"IC.9.3.2.a": "fail", "IC.9.3.2.b": "fail"}),
    (lambda c: sw(c, "CMS").update(diameterMm=23.9), {"IC.9.4.1.b": "fail"}),
    (lambda c: sw(c, "CMS").update(type="flip"), {"IC.9.4.1.a": "fail"}),
    (lambda c: sw(c, "BOTS").update(latching=False), {"T.3.3.2.b": "fail"}),
    (lambda c: sw(c, "BOTS").update(driverResettable=True), {"T.3.3.4": "fail"}),
    # a second, unfed BOTS pole: not single pole, and not fed without a controller
    (lambda c: sw(c, "BOTS").update(contacts=[["SD1", "SD2"], ["X1", "X2"]]), {"T.3.3.2.a": "fail", "T.3.3.5": "fail"}),
    # the BOTS fed from an ECU output: it is no longer fed without a controller
    (lambda c: (sw(c, "BOTS").update(contacts=[["ECU_OUT", "SD2"]]), sw(c, "CMS").update(contacts=[["SD0", "SD1"]]),
                c["controllers"].append({"id": "BCU", "kind": "engineControlUnit", "supply": "SD1",
                                         "outputs": ["ECU_OUT"]})),
     {"T.3.3.5": "fail"}),
    (lambda c: sw(c, "INERTIA").update(latching=False), {"T.9.4.3.c": "fail"}),
    (lambda c: c["switches"].remove(sw(c, "INERTIA")) or c["relays"][0].update(coil="SD2"), {"T.9.4.1": "warning"}),
    # a second CMS in parallel: it bridges the first, and neither is "the" CMS for its declared properties
    (lambda c: c["switches"].append(dict(sw(c, "CMS"), id="CMS2")),
     {"IC.9.1.1": "fail", "IC.9.2.1": "fail", "IC.9.2.2.a": "fail", "IC.9.2.2.b": "fail",
      "IC.9.4.1.a": "undetermined", "IC.9.4.1.b": "undetermined"}),
    (lambda c: c["loads"].remove(load(c, "COILS")),
     {"IC.9.2.1": "undetermined", "IC.9.2.2.a": "undetermined", "IC.9.2.2.b": "undetermined",
      "T.3.3.3": "undetermined", "T.9.4.3.b": "undetermined", "T.3.3.5": "undetermined"}),
])
def test_circuit_mutants(run, layout, frame, change, expect):
    s = circ_status(run, layout, frame, mutate(change))
    want = {k: "pass" for k in CIRCUIT_RULES}
    want.update(expect)
    assert {k: s[k] for k in CIRCUIT_RULES} == want


def test_circuit_rejected(run, layout, frame):
    c = circuit()
    c["switches"].append(dict(sw(c, "CMS")))    # a repeated id
    code, obj, err = run_circuit(run, layout, frame, c)
    assert code == 3 and "used more than once" in err


# ---------------------------------------------------------------- drain holes (T.5.5.4) and catch cans (T.5.6)
# Reference frame: lowest tube surface z 87.3 (z 100 nodes, 25.4 mm tubes), nodes x -650..1500, |y| <= 260.
# Reference layout: seat min.x 230, template shoulder z 575.4. The tank is shortened to x 40..150 here.

def hole(x, y, z=87.3, d=25):
    return {"at": [x, y, z], "role": "drainHole", "diameterMm": d}


def can(system, lo, hi, cap, fluid, **kw):
    return dict(min=lo, max=hi, role="catchCan", system=system, capacityL=cap, systemFluidL=fluid, **kw)


def cans():
    return {"coolant can": can("coolant", [-150, 225, 280], [-70, 285, 500], 0.95, 2.0,
                               ventHoseInnerDiameterMm=6, ventHoseOutletZ=55),
            "oil can": can("engineOil", [-150, -285, 280], [-70, -225, 500], 0.95, 3.4),
            "diff can": can("differential", [-535, 160, 100], [-475, 220, 260], 0.51, 0.25)}


def with_fluids(layout, holes=None, boxes=None, tank=([40, -170, 280], [150, 170, 520])):
    lay = copy.deepcopy(layout)
    B = lay["boxes"]
    if tank is None:
        B.pop("fuel tank")
    else:
        B["fuel tank"].update(min=list(tank[0]), max=list(tank[1]))
    B["firewall"] = {"min": [-21, -290, 75], "max": [-20, 290, 850], "role": "firewall"}
    B["engine"] = {"min": [-470, -215, 90], "max": [-180, 215, 270], "role": "engine"}
    B["radiator"] = {"min": [-370, 300, 150], "max": [-200, 340, 270], "role": "coolant"}
    B.update(cans())
    for k, v in (boxes or {}).items():
        if v is None:
            B.pop(k, None)
        else:
            B[k] = v
    holes = {"drain L": hole(190, 100), "drain R": hole(190, -100)} if holes is None else holes
    lay["points"].update(holes)
    return lay


def fl(run, layout, frame, **kw):
    code, obj, err = run(with_fluids(layout, **kw), frame)
    assert obj is not None, err
    return statuses(obj)


FLUID_RULES = ("T.5.5.4", "T.5.6.1", "T.5.6.2.b", "T.5.6.3", "T.5.6.4", "T.5.6.5")


def test_fluids_pass(run, layout, frame):
    s = fl(run, layout, frame)
    assert {k: s[k] for k in FLUID_RULES} == {"T.5.5.4": "pass", "T.5.6.1": "needs_evidence", "T.5.6.2.b": "pass",
                                              "T.5.6.3": "pass", "T.5.6.4": "pass", "T.5.6.5": "pass"}


@pytest.mark.parametrize("holes, status", [
    ({"a": hole(190, 100, z=88.4), "b": hole(190, -100, z=88.4)}, "fail"),        # (b) only
    ({"a": hole(190, 100, d=24.9), "b": hole(190, -100)}, "fail"),
    ({"a": hole(190, 10), "b": hole(190, -10)}, "fail"),                          # circles overlap
    ({"a": hole(600, 100), "b": hole(600, -100)}, "fail"),                        # (a) only: under the seat
    ({"a": hole(600, 100), "b": hole(600, -100),                                  # (a) and (b) by two sets
      "c": hole(190, 100, z=300), "d": hole(190, -100, z=300)}, "pass"),
    ({"a": hole(162.5, 100), "b": hole(162.5, -100)}, "pass"),                    # touching the tank's front
    ({"a": hole(162.4, 100), "b": hole(162.4, -100)}, "fail"),
    ({"a": hole(217.5, 100), "b": hole(217.5, -100)}, "pass"),                    # touching the seat's rear
    ({"a": hole(217.6, 100), "b": hole(217.6, -100)}, "fail"),
    ({"a": hole(190, 300), "b": hole(190, -100)}, "fail"),                        # outside the frame's plan
    ({"a": hole(190, 100)}, "fail"),                                              # one hole is not a set
])
def test_drain_holes(run, layout, frame, holes, status):
    assert fl(run, layout, frame, holes=holes)["T.5.5.4"] == status


def test_drain_holes_need_a_liquid_source_behind_the_driver(run, layout, frame):
    s = fl(run, layout, frame, tank=None,
           boxes={"engine": None, "radiator": None, "coolant can": None, "oil can": None, "diff can": None})
    assert s["T.5.5.4"] == "undetermined"


def edit(name, **kw):
    c = cans()[name]
    c.update(kw)
    return {name: c}


@pytest.mark.parametrize("boxes, expect", [
    (edit("coolant can", capacityL=0.85), {"T.5.6.3": "fail"}),
    (edit("oil can", systemFluidL=10), {"T.5.6.3": "fail"}),                      # needs 1.0
    (edit("oil can", systemFluidL=9.5), {}),                                      # needs 0.95
    (edit("diff can", capacityL=0.45), {"T.5.6.4": "fail"}),
    (edit("diff can", capacityL=0.6), {"T.5.6.4": "fail"}),                       # more than its 0.576 L box
    (edit("coolant can", max=[-70, 285, 575.4]), {"T.5.6.2.b": "fail"}),          # top above the shoulder
    (edit("coolant can", max=[-70, 285, 575.3]), {}),
    (edit("oil can", max=[-19, -225, 500]), {"T.5.6.2.b": "fail"}),               # ahead of the firewall's rear face
    (edit("oil can", max=[-21, -225, 500]), {}),
    (edit("coolant can", ventHoseInnerDiameterMm=2.9), {"T.5.6.5": "fail"}),
    (edit("coolant can", ventHoseOutletZ=100.1), {"T.5.6.5": "fail"}),            # above the lowest node
    (edit("coolant can", ventHoseOutletZ=100), {}),
    ({"coolant can": None}, {"T.5.6.1": "fail", "T.5.6.5": "pass"}),
    (edit("diff can", min=[-140, 230, 290], max=[-80, 280, 470]), {"T.5.6.1": "fail"}),   # overlaps the coolant can
    (edit("coolant can", systemFluidL=None), {"T.5.6.3": "undetermined"}),
])
def test_catch_cans(run, layout, frame, boxes, expect):
    for v in boxes.values():
        if v is not None:
            for k in [k for k, x in v.items() if x is None]:
                v.pop(k)
    s = fl(run, layout, frame, boxes=boxes)
    want = {"T.5.5.4": "pass", "T.5.6.1": "needs_evidence", "T.5.6.2.b": "pass", "T.5.6.3": "pass",
            "T.5.6.4": "pass", "T.5.6.5": "pass"}
    want.update(expect)
    assert {k: s[k] for k in FLUID_RULES} == want


# ---------------------------------------------------------------- exhaust (IC.7) and thermal protection (T.1.6)
# On the fluids layout: firewall x -21..-20, engine x -470..-180, radiator x -370..-200 (y 300..340),
# oil catch can x -150..-70, y -285..-225, z 280..500; Main Hoop nodes at x 0.

def exhaust(lo, hi, component):
    return {"min": lo, "max": hi, "role": "exhaust", "component": component}


def exhausts():
    return {"headers": exhaust([-150, -150, 150], [-46, 150, 520], "header"),
            "collector": exhaust([-430, -310, 150], [-150, -215, 200], "collector"),
            "silencer": exhaust([-750, -410, 300], [-410, -310, 420], "silencer")}


EXHAUST_RULES = ("IC.7.1.1", "T.1.6.3", "IC.7.2.3")


def ex(run, layout, frame, extra=None, drop=()):
    boxes = exhausts()
    boxes.update(extra or {})
    for k in drop:
        boxes[k] = None
    code, obj, err = run(with_fluids(layout, boxes=boxes), frame)
    assert obj is not None, err
    s = statuses(obj)
    return {k: s[k] for k in EXHAUST_RULES}


OK = {"IC.7.1.1": "needs_evidence", "T.1.6.3": "needs_evidence", "IC.7.2.3": "pass"}


def test_exhaust_passes(run, layout, frame):
    assert ex(run, layout, frame) == OK


def pod(material=None):
    b = {"min": [-760, -450, 300], "max": [-700, -415, 420], "role": "bodywork"}       # 5 mm from the silencer
    if material:
        b["material"] = material
    return b


@pytest.mark.parametrize("extra, expect", [
    ({"headers": exhaust([-150, -150, 150], [-45, 150, 520], "header")}, {"T.1.6.3": "fail"}),   # 24 mm to the firewall
    ({"headers": exhaust([-150, -150, 150], [10, 150, 520], "header")},                         # ahead of the hoop
     {"T.1.6.3": "fail", "IC.7.2.3": "undetermined"}),
    ({"radiator": {"min": [-370, 280, 150], "max": [-45, 340, 270], "role": "coolant"}}, {"T.1.6.3": "fail"}),
    ({"battery 2": {"min": [-400, -400, 300], "max": [-380, -330, 400], "role": "lowVoltageBattery"}},
     {"IC.7.1.1": "fail"}),                                                                      # 10 mm
    ({"pump": {"min": [-300, -330, 200], "max": [-250, -312, 250], "role": "fuelSystem"}},       # 2 mm
     {"IC.7.1.1": "fail"}),
    ({"collector": exhaust([-430, -310, 255], [-150, -215, 310], "collector")},                  # meets the oil can
     {"IC.7.1.1": "fail"}),
    ({"collector": exhaust([-430, -310, 255], [-175.1, -215, 310], "collector")}, {}),           # 25.1 mm in x
    ({"pod": pod()}, {"IC.7.1.1": "needs_evidence"}),     # undetermined: maybe composite (finding below)
    ({"pod": pod("aluminum")}, {}),
    ({"pod": pod("composite")}, {"IC.7.1.1": "fail"}),
    # a coolant can is neither flammable nor thermally sensitive
    ({"coolant can": can("coolant", [-440, -300, 230], [-420, -240, 440], 0.95, 2.0,
                         ventHoseInnerDiameterMm=6, ventHoseOutletZ=55)}, {}),
])
def test_exhaust_variants(run, layout, frame, extra, expect):
    want = dict(OK)
    want.update(expect)
    assert ex(run, layout, frame, extra) == want


def test_no_exhaust(run, layout, frame):
    got = ex(run, layout, frame, drop=("headers", "collector", "silencer"))
    assert got == {"IC.7.1.1": "needs_evidence", "T.1.6.3": "needs_evidence", "IC.7.2.3": "undetermined"}


def test_exhaust_near_undeclared_bodywork_is_not_shown(run, layout, frame):
    boxes = exhausts()
    boxes["pod"] = pod()
    code, obj, err = run(with_fluids(layout, boxes=boxes), frame)
    found = {f["subject"]: f["verdict"] for rr in rule(obj, "IC.7.1.1")["readings"] for f in rr["findings"]}
    assert found["silencer to pod"] == "unknown"


def test_exhaust_near_a_part_tagged_other_is_not_shown(run, layout, frame):
    boxes = exhausts()
    boxes["ecu"] = {"min": [-700, -300, 300], "max": [-600, -250, 400], "role": "other"}      # 10 mm from the silencer
    code, obj, err = run(with_fluids(layout, boxes=boxes), frame)
    found = {f["subject"]: f["verdict"] for rr in rule(obj, "IC.7.1.1")["readings"] for f in rr["findings"]}
    assert found["silencer to ecu"] == "unknown" and rule(obj, "IC.7.1.1")["status"] == "needs_evidence"


# ---------------------------------------------------------------- drivetrain shield (T.5.2)
# Chain: drive sprocket (-400, z 250) radius 40, driven (-650, z 210) radius 100, so x -750..-360, z 110..310;
# plane y 900, clear of the reference layout's boxes; width 17 (three widths 51).

CHAIN = {"planeY": 900, "widthMm": 17, "drive": {"center": [-400, 900, 250], "radius": 40, "teeth": 14},
         "driven": {"center": [-650, 900, 210], "radius": 100, "teeth": 40}}
SHIELD = ("T.5.2.2.a", "T.5.2.2.b", "T.5.2.2.c", "T.5.2.2.d", "T.5.2.7.a", "T.5.2.7.b", "T.5.2.7.c")
SHIELD_OK = {"T.5.2.2.a": "pass", "T.5.2.2.b": "pass", "T.5.2.2.c": "needs_evidence", "T.5.2.2.d": "needs_evidence",
             "T.5.2.7.a": "needs_evidence", "T.5.2.7.b": "pass", "T.5.2.7.c": "pass"}


def guard(lo=(-760, 870, 100), hi=(-350, 930, 320), **kw):
    b = {"min": list(lo), "max": list(hi), "role": "chainGuard", "material": "steel", "construction": "solid"}
    b.update(kw)
    return {k: v for k, v in b.items() if v is not None}


def shield(run, layout, frame, boxes, points=None):
    lay = copy.deepcopy(layout)
    lay["boxes"].update(boxes)
    lay["points"].update(points or {})
    susp = travel_suspension()
    susp["chain"] = CHAIN
    code, obj, err = run_with_suspension(run, lay, frame, susp)
    assert obj is not None, err
    return obj


@pytest.mark.parametrize("boxes, expect", [
    ({"g": guard()}, {}),
    ({"g": guard(construction="other")}, {"T.5.2.2.a": "fail"}),
    ({"g": guard(construction=None)}, {"T.5.2.2.a": "undetermined"}),
    ({"g": guard(lo=(-749, 870, 100))}, {"T.5.2.2.b": "fail", "T.5.2.2.c": "fail"}),     # 1 mm short at the rear
    ({"g": guard(hi=(-361, 930, 320))}, {"T.5.2.2.b": "fail", "T.5.2.2.c": "fail"}),     # 1 mm short at the front
    ({"g": guard(hi=(-350, 930, 309))}, {"T.5.2.2.b": "fail"}),                          # 1 mm under the chain's top
    ({"g": guard(lo=(-750, 870, 110), hi=(-360, 930, 310))}, {}),                        # exactly the chain
    ({"g": guard(lo=(-760, 870, 111))}, {"T.5.2.2.c": "fail"}),
    ({"g": guard(material="aluminum")}, {"T.5.2.7.a": "fail"}),
    ({"g": guard(material=None)}, {}),
    ({"g": guard(lo=(-760, 874.6, 100), hi=(-350, 925.4, 320))}, {"T.5.2.7.b": "fail"}),   # 50.8 wide
    ({"g": guard(lo=(-760, 874.5, 100), hi=(-350, 925.5, 320))}, {}),                      # 51 wide
    ({"g": guard(lo=(-760, 868, 100))}, {"T.5.2.7.c": "fail"}),                            # 1 mm off the plane
    # two pieces that meet cover the chain together: not a failure, not shown
    ({"rear": guard(hi=(-500, 930, 320)), "front": guard(lo=(-500, 870, 100))}, {"T.5.2.2.b": "undetermined"}),
    ({}, {k: "undetermined" for k in SHIELD if SHIELD_OK[k] == "pass"}),                   # no guard
])
def test_shield(run, layout, frame, boxes, expect):
    s = statuses(shield(run, layout, frame, boxes))
    want = dict(SHIELD_OK)
    want.update(expect)
    assert {k: s[k] for k in SHIELD} == want
    assert "T.5.2" not in s
    assert all(s[k] == "needs_evidence" for k in ("T.5.2.1", "T.5.2.5", "T.5.2.7.d", "T.5.2.9", "T.5.2.10.a",
                                                  "T.5.2.10.b", "T.5.2.10.c", "T.3.1.8"))


def box(role, lo=(-600, 890, 60), hi=(-500, 910, 90)):
    return {"min": list(lo), "max": list(hi), "role": role}


@pytest.mark.parametrize("boxes, points, listed", [
    ({}, {}, []),
    ({"pump": box("fuelSystem")}, {}, ["pump"]),
    ({"unit": box("other")}, {}, ["unit"]),                                                # may be electrical
    ({"motor": box("engine")}, {}, ["motor"]),
    ({"silencer": box("exhaust")}, {}, []),
    ({"pump": box("fuelSystem", lo=(-600, 931, 60), hi=(-500, 950, 90))}, {}, []),         # beside it
    ({"pump": box("fuelSystem", lo=(-600, 930, 60), hi=(-500, 950, 90))}, {}, ["pump"]),   # touching in plan
    ({"pump": box("fuelSystem", lo=(-600, 890, 320), hi=(-500, 910, 400))}, {}, []),       # above the guard
    ({"pump": box("fuelSystem", lo=(-600, 890, 319), hi=(-500, 910, 400))}, {}, ["pump"]),
    ({}, {"crash": {"at": [-500, 900, 80], "role": "inertiaSwitch"}}, ["crash"]),
    ({}, {"mark": {"at": [-500, 900, 80], "role": "other"}}, []),
])
def test_components_below_the_chain(run, layout, frame, boxes, points, listed):
    obj = shield(run, layout, frame, {"g": guard(), **boxes}, points)
    r = rule(obj, "T.5.2.2.d")
    found = [f["subject"] for rr in r["readings"] for f in rr["findings"] if f["verdict"] == "unknown"]
    assert r["status"] == "needs_evidence" and found == [f"{n} below g" for n in listed]
    assert r["readings"][0]["verdict"] == ("unknown" if listed else "yes")


# ---------------------------------------------------------------- floor closeout (T.1.7) and firewall sealing (T.1.8)
# Reference frame: side edges y -272.7..272.7; plate rear face x 1512.7; pedal box x 1200..1450, |y| <= 150, z from
# 100; seat x 230..700, |y| <= 200, z from 113. The fluids layout's firewall is x -21..-20, |y| <= 290, z from 75.

FLOOR = ("T.1.7.2", "T.1.7.3", "T.1.7.4", "T.1.8", "T.1.8.6.a", "T.1.6.3")
FLOOR_OK = {"T.1.7.2": "pass", "T.1.7.3": "pass", "T.1.7.4": "needs_evidence", "T.1.8": "needs_evidence",
            "T.1.8.6.a": "needs_evidence", "T.1.6.3": "needs_evidence"}


def panel(lo=(-21, -272.7, 73.8), hi=(1512.7, 272.7, 75), **kw):
    b = {"min": list(lo), "max": list(hi), "role": "floorCloseout", "material": "aluminum", "construction": "solid"}
    b.update(kw)
    return {k: v for k, v in b.items() if v is not None}


def rear(x, **kw):
    return panel(hi=(x, 272.7, 75), **kw)


def front(x, **kw):
    return panel(lo=(x, -272.7, 73.8), **kw)


def floor(run, layout, frame, boxes):
    code, obj, err = run(with_fluids(layout, boxes=boxes), frame)
    assert obj is not None, err
    return obj


def verdicts(obj, rid):
    return {f["subject"]: f["verdict"] for rr in rule(obj, rid)["readings"] for f in rr["findings"]}


SHORT_WALL = {"min": [-21, -290, 100], "max": [-20, 290, 850], "role": "firewall"}


@pytest.mark.parametrize("boxes, expect", [
    ({"f": panel()}, {}),
    ({"r": rear(800), "f": front(800)}, {}),                                       # shared edge
    ({"r": rear(800), "f": front(803)}, {"T.1.7.2": "undetermined"}),              # 3 mm gap, allowed by T.1.7.4
    ({"r": rear(800), "f": front(803.1)}, {"T.1.7.2": "fail", "T.1.7.4": "fail"}),
    ({"f": panel(hi=(1512.6, 272.7, 75))}, {"T.1.7.2": "undetermined"}),           # ahead of the pedals
    ({"f": panel(hi=(1440, 272.7, 75))}, {"T.1.7.2": "fail"}),                     # a hole under the pedals
    ({"f": panel(lo=(-20.9, -272.7, 73.8))}, {"T.1.7.2": "undetermined"}),         # 0.1 mm short of the rear face
    ({"f": panel(lo=(0, -272.7, 73.8))}, {"T.1.7.2": "undetermined"}),             # meets no firewall
    ({"f": panel(hi=(1512.7, 269.7, 75))}, {}),                                    # 3 mm short of the tubes' side
    ({"f": panel(hi=(1512.7, 269.6, 75))}, {"T.1.7.2": "undetermined"}),           # 3.1 mm short
    ({"l": panel(lo=(-21, 10, 73.8)), "r": panel(hi=(1512.7, -10, 75))},           # a 20 mm slot along the car
     {"T.1.7.2": "fail", "T.1.7.4": "fail"}),
    ({"f": panel(hi=(1512.7, 272.7, 100.1))}, {"T.1.7.2": "undetermined"}),        # reaches above the pedals' underside
    ({"f": panel(construction="other")}, {"T.1.7.3": "fail"}),
    ({"f": panel(construction=None)}, {"T.1.7.3": "undetermined"}),
    ({"f": panel(material="steel")}, {}),
    ({"f": panel(material="composite")}, {"T.1.7.3": "undetermined"}),
    ({"f": panel(material=None)}, {"T.1.7.3": "undetermined"}),
    ({"f": panel(), "firewall": SHORT_WALL}, {"T.1.7.2": "undetermined"}),         # a 25 mm slot under the firewall
    # headers over a floor that runs behind the firewall: 24 and 25 mm above it
    ({"f": panel(lo=(-100, -272.7, 73.8)), "h": exhaust([-90, -50, 99], [-50, 50, 300], "header")}, {"T.1.6.3": "fail"}),
    ({"f": panel(lo=(-100, -272.7, 73.8)), "h": exhaust([-90, -50, 100], [-50, 50, 300], "header")}, {}),
    ({}, {"T.1.7.2": "undetermined", "T.1.7.3": "undetermined"}),
])
def test_floor(run, layout, frame, boxes, expect):
    s = statuses(floor(run, layout, frame, boxes))
    want = dict(FLOOR_OK)
    want.update(expect)
    assert {k: s[k] for k in FLOOR} == want
    assert all(s[k] == "needs_evidence" for k in ("T.1.7.1", "T.1.8.1", "T.1.8.3.a", "T.1.8.3.b", "T.1.8.4.a",
                                                  "T.1.8.4.b", "T.1.8.6.b", "T.1.8.6.c", "T.1.8.6.d", "T.1.8.6.e"))


def test_slot_under_the_firewall_is_listed(run, layout, frame):
    obj = floor(run, layout, frame, {"f": panel()})
    assert verdicts(obj, "T.1.8.6.a") == {"firewall": "yes"}
    obj = floor(run, layout, frame, {"f": panel(), "firewall": SHORT_WALL})
    assert verdicts(obj, "T.1.8.6.a") == {"firewall": "unknown"}
    detail = rule(obj, "T.1.8.6.a")["readings"][0]["findings"][0]["detail"]
    assert "open slot of 25.000 mm" in detail


def test_the_driver_compartment_reaches_the_floor(run, layout, frame):
    """The engine starts at z 90: with a floor at z 75 the firewall must come down to the engine's underside."""
    wall = dict(SHORT_WALL, min=[-21, -290, 91])
    assert verdicts(floor(run, layout, frame, {"firewall": wall}), "T.1.8")["engine"] == "yes"
    assert verdicts(floor(run, layout, frame, {"firewall": wall, "f": panel()}), "T.1.8")["engine"] == "unknown"


def test_a_part_beside_the_driver_is_not_reported_blocked(run, layout, frame):
    obj = floor(run, layout, frame, {"f": panel()})
    d = {f["subject"]: f["detail"] for rr in rule(obj, "T.1.8")["readings"] for f in rr["findings"]}
    assert "no fore-aft line" in d["radiator"] and "blocks" in d["engine"]
