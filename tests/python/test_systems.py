"""systems-check, lines: on a small frame-and-layout car whose numbers are easy to work out by hand.

The reference frame (refframe.py) has its lowest tube surface at z 87.3 and lowest nodes at z 100. The fluids layout of
test_layout_frame.py puts the firewall at x -21..-20, |y| <= 290; a floor panel is added under it.
"""

import json
import os
import subprocess
import tempfile

import pytest

from test_layout_frame import frame, layout, panel, exhaust, with_fluids, statuses, rule, verdicts, guard, steering_suspension   # noqa: F401

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CHECK = os.path.join(ROOT, ".lake", "build", "bin", "systems-check")


@pytest.fixture(scope="session")
def check():
    subprocess.run(["lake", "build", "systems-check"], cwd=ROOT, check=True, capture_output=True)

    def go(lines, layout, frame, extra=None, suspension=None):
        systems = {"format": "fsae-car-systems", "formatVersion": 1, "lines": lines, **(extra or {})}
        paths = []
        try:
            for obj in (systems, layout, frame, *([suspension] if suspension else [])):
                with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
                    json.dump(obj, f)
                    paths.append(f.name)
            p = subprocess.run([CHECK, paths[0], "--layout", paths[1], "--frame", paths[2], "--json",
                                *(["--suspension", paths[3]] if suspension else [])],
                               capture_output=True, text=True, timeout=120)
            return p.returncode, (json.loads(p.stdout) if p.stdout.strip() else None), p.stderr
        finally:
            for q in paths:
                os.unlink(q)

    return go


def line(system, path, od=10, construction="metalBraidedHose", fittings="threaded", **kw):
    b = {"id": kw.pop("id", system), "system": system, "odMm": od, "idMm": kw.pop("idMm", od / 2),
         "construction": construction, "fittings": fittings, "path": [list(p) for p in path], **kw}
    return {k: v for k, v in b.items() if v is not None}


def car(layout, **boxes):
    boxes = {"floor": panel(), "silencer": exhaust([-700, -410, 300], [-500, -310, 420], "silencer"), **boxes}
    return with_fluids(layout, boxes=boxes)


def one(check, layout, frame, rid, *lines, **boxes):
    code, obj, err = check(list(lines), car(layout, **boxes), frame)
    assert obj is not None, err
    return rule(obj, rid)["status"], obj


# 25 mm (or 50) to the silencer's front face x -500, for a hose of outer diameter 10
@pytest.mark.parametrize("rid, system, x, status", [
    ("IC.7.1.1", "brakeRear", -470, "needs_evidence"),       # exactly 25
    ("IC.7.1.1", "brakeRear", -470.1, "fail"),
    ("IC.7.1.1", "fuelSupply", -470.1, "fail"),
    ("IC.7.1.1", "oilVent", -470.1, "fail"),
    ("IC.7.1.1", "coolant", -470.1, "needs_evidence"),       # no fuel, oil or brake line: undetermined
    ("IC.3.3.1.c", "throttleCable", -445, "needs_evidence"),
    ("IC.3.3.1.c", "throttleCable", -445.1, "fail"),
])
def test_distance_to_the_exhaust(check, layout, frame, rid, system, x, status):
    got, _ = one(check, layout, frame, rid, line(system, [(x, -400, 350), (x, -320, 350)]))
    assert got == status


def test_a_diagonal_line_is_decided(check, layout, frame):
    """Its bounding box meets the silencer, the line itself passes it at a distance."""
    ln = line("brakeRear", [(-700, -250, 200), (-440, -420, 400)])
    _, obj = one(check, layout, frame, "IC.7.1.1", ln)
    assert set(verdicts(obj, "IC.7.1.1").values()) <= {"yes", "no"}


@pytest.mark.parametrize("x, status", [(-51, "needs_evidence"), (-50.9, "fail")])       # firewall's rear face x -21
def test_coolant_line_to_the_firewall(check, layout, frame, x, status):
    assert one(check, layout, frame, "T.1.6.3", line("coolant", [(x, 0, 300), (x, 0, 400)]))[0] == status


@pytest.mark.parametrize("rid, system", [("T.3.1.9", "brakeRear"), ("F.9.1.2", "fuelSupply"), ("F.9.1.2", "fuelVent")])
@pytest.mark.parametrize("z, status", [(92.4, "pass"), (92.2, "fail")])                 # tubes' lowest point 87.3
def test_below_the_chassis(check, layout, frame, rid, system, z, status):
    assert one(check, layout, frame, rid, line(system, [(-100, 0, 200), (-100, 0, z)]))[0] == status


def test_fuel_line_in_the_side_impact_bay(check, layout, frame):
    inside = line("fuelSupply", [(100, 0, 150), (150, 50, 250)])
    outside = line("fuelVent", [(100, 0, 250), (100, 400, 250)], id="vent", checkValve=True)
    behind = line("fuelReturn", [(-100, 0, 150), (-150, 0, 250)])
    assert one(check, layout, frame, "F.9.1.1.a", inside)[0] == "pass"
    assert one(check, layout, frame, "F.9.1.1.a", inside, outside)[0] == "fail"
    assert one(check, layout, frame, "F.9.1.1.a", behind)[0] == "undetermined"


@pytest.mark.parametrize("grommets, verdict", [
    ([], "no"),
    ([{"firewall": "firewall", "at": [-20.5, 0, 300]}], "yes"),
    ([{"firewall": "firewall", "at": [-20.5, 0, 302]}], "no"),               # 2 mm off the line
    ([{"firewall": "firewall", "at": [-24, 0, 300]}], "no"),                 # 3 mm off the firewall
    ([{"firewall": "another", "at": [-20.5, 0, 300]}], "no"),
])
def test_grommets(check, layout, frame, grommets, verdict):
    ln = line("throttleCable", [(-100, 0, 300), (100, 0, 300)], grommets=grommets)
    status, obj = one(check, layout, frame, "T.1.8.6.d", ln)
    assert verdicts(obj, "T.1.8.6.d") == {"throttleCable through firewall": verdict}
    assert status == ("needs_evidence" if verdict == "yes" else "fail")


def test_a_line_that_misses_the_firewall_needs_no_grommet(check, layout, frame):
    status, obj = one(check, layout, frame, "T.1.8.6.d", line("throttleCable", [(-100, 296, 300), (100, 296, 300)]))
    assert status == "needs_evidence" and verdicts(obj, "T.1.8.6.d") == {}


def test_fuel_ahead_of_the_firewall(check, layout, frame):
    """The fluids layout's tank is ahead of its only firewall: moved behind it, the line decides."""
    tank = dict(layout["boxes"]["fuel tank"], min=[-170, -100, 280], max=[-50, 100, 520])
    ok = line("fuelSupply", [(-100, 0, 300), (-26, 0, 300)])
    ahead = line("fuelSupply", [(-100, 0, 300), (-25, 0, 300)])
    kw = {"fuel tank": tank}
    assert one(check, layout, frame, "T.1.8.1.a", ok, **kw)[1] and \
        verdicts(one(check, layout, frame, "T.1.8.1.a", ok, **kw)[1], "T.1.8.1.a") == {"firewall": "yes"}
    assert verdicts(one(check, layout, frame, "T.1.8.1.a", ahead, **kw)[1], "T.1.8.1.a") == {"firewall": "unknown"}


PATH = [(-100, 0, 300), (-150, 0, 300)]


@pytest.mark.parametrize("rid, ln, status", [
    ("T.3.1.7", line("brakeFront", PATH, construction="steelTube"), "pass"),
    ("T.3.1.7", line("brakeFront", PATH, construction="stainlessBraidedPtfe"), "pass"),
    ("T.3.1.7", line("brakeFront", PATH, construction="plasticTube"), "fail"),
    ("T.3.1.7", line("brakeFront", PATH, construction="other"), "undetermined"),
    ("IC.5.7.3", line("fuelSupply", PATH, construction="plasticTube"), "fail"),
    ("IC.5.7.3", line("fuelReturn", PATH), "pass"),
    ("IC.5.7.4", line("fuelSupply", PATH), "pass"),
    ("IC.5.7.4", line("fuelSupply", PATH, construction="reinforcedRubberHose", fittings="barbed", clamps="fuelLine"), "pass"),
    ("IC.5.7.4", line("fuelSupply", PATH, construction="reinforcedRubberHose", fittings="barbed", clamps="constantTension"), "fail"),
    ("IC.5.7.4", line("fuelSupply", PATH, construction="reinforcedRubberHose", fittings="barbed"), "undetermined"),
    ("IC.5.7.5", line("fuelVent", PATH, fittings="barbed", clamps="wormGear"), "fail"),
    ("IC.5.7.5", line("fuelVent", PATH, fittings="barbed"), "undetermined"),
    ("IC.5.7.5", line("fuelVent", PATH), "pass"),
    ("IC.6.1.1", line("fuelSupply", PATH), "pass"),
    ("IC.6.1.1", line("fuelSupply", PATH, fittings="barbed"), "fail"),
    ("IC.6.1.1", line("fuelSupply", PATH, construction="reinforcedRubberHose"), "undetermined"),
    ("IC.6.1.1", line("fuelSupply", PATH, construction="reinforcedRubberHose", abrasionProtected=True), "pass"),
    ("IC.6.1.1", line("fuelSupply", PATH, construction="rubberHose"), "fail"),
    ("IC.5.6.2", line("fuelVent", PATH, checkValve=True), "needs_evidence"),
    ("IC.5.6.2", line("fuelVent", PATH, checkValve=False), "fail"),
])
def test_specifications(check, layout, frame, rid, ln, status):
    assert one(check, layout, frame, rid, ln)[0] == status


SIDE = {"min": [0, 280, 100], "max": [900, 282, 400], "role": "bodywork", "material": "aluminum"}
POD = {"min": [-100, 350, 100], "max": [900, 450, 400], "role": "bodywork", "material": "aluminum"}


@pytest.mark.parametrize("y, boxes, status", [
    (287, {"side": SIDE}, "pass"),
    (286.9, {"side": SIDE}, "undetermined"),                                 # the hose is not wholly outside
    (300, {"side": SIDE, "pod": POD}, "undetermined"),                       # a side pod outboard of it
    (300, {}, "undetermined"),                                               # no bodywork there
])
def test_vent_exit(check, layout, frame, y, boxes, status):
    ln = line("fuelVent", [(100, 0, 300), (100, y, 300)], checkValve=True)
    assert one(check, layout, frame, "IC.5.6.3", ln, **boxes)[0] == status


@pytest.mark.parametrize("path, idmm, status", [
    ([(-110, 250, 495), (-60, 250, 495), (-60, 250, 100)], 3, "pass"),
    ([(-110, 250, 495), (-60, 250, 495), (-60, 250, 100)], 2.9, "fail"),
    ([(-110, 250, 495), (-60, 250, 495), (-60, 250, 100.1)], 3, "fail"),     # lowest node z 100
    ([(-60, 250, 495), (-60, 250, 100)], 3, "fail"),                         # starts 10 mm from the can
])
def test_coolant_can_vent(check, layout, frame, path, idmm, status):
    assert one(check, layout, frame, "T.5.6.5", line("coolantVent", path, idMm=idmm))[0] == status


@pytest.mark.parametrize("path, verdict", [
    ([(-600, 0, 90), (-500, 0, 90)], "unknown"),
    ([(-600, 36, 90), (-500, 36, 90)], None),                                # beside it: 35 + 5 needs y > 35
    ([(-600, 0, 330), (-500, 0, 330)], None),                                # above it
])
def test_lines_below_the_chain(check, layout, frame, path, verdict):
    g = guard(lo=(-760, -30, 100), hi=(-350, 30, 320))
    status, obj = one(check, layout, frame, "T.5.2.2.d", line("brakeRear", path), g=g)
    assert status == "needs_evidence"
    assert verdicts(obj, "T.5.2.2.d") == ({} if verdict is None else {"brakeRear below g": verdict})


def test_unread_sections_are_named_and_bad_lines_rejected(check, layout, frame):
    ln = line("fuelSupply", PATH)
    code, obj, err = check([ln], car(layout), frame, {"paint": {}})
    assert obj is not None and "paint" in err
    for bad in (dict(ln, path=[[0, 0, 0]]), dict(ln, idMm=11), dict(ln, construction="rubber"), dict(ln, colour="red")):
        code, obj, err = check([bad], car(layout), frame)
        assert code == 3 and obj is None
    code, obj, err = check([ln, ln], car(layout), frame)
    assert code == 3 and "more than once" in err


# ---- fasteners, brackets and joints ----

def bolt(use="suspension", **kw):
    return {"id": f"{use} bolts", "use": use, "count": 4, "diameterMm": 10, "gradeStandard": "metricClass", "grade": "10.9",
            "head": "hex", "countersunk": False, "locking": "prevailingTorqueNut", "maxTemperatureC": 60,
            "threadsBeyondNut": 2, **kw}


def tab(**kw):
    """Two 4 mm plates, hole 10, centre to edge 20, width 40: at 180 MPa, tear-out 24 926 N, at the hole 43 200 N."""
    return {"id": "lap tabs", "use": "lapBelt", "beltsPerBracket": 1, "shear": "double", "platesPerBracket": 2,
            "thicknessMm": 4, "holeMm": 10, "edgeDistanceMm": 20, "widthMm": 40, "baseMm": 40, "yieldWeldedMPa": 180,
            "ultimateWeldedMPa": 300, "attachment": "welded", **kw}


def link(system="suspension", **kw):
    end = {"joint": "rodEnd", "mounting": "doubleShear", "jamNut": True, **kw}
    return {"id": f"{system} link", "system": system, "from": [0, 0, 0], "to": [0, 100, 0], "ends": [end]}


@pytest.fixture(scope="session")
def status(check, layout, frame):
    def go(rid, **sections):
        code, obj, err = check([], car(layout), frame, sections)
        assert obj is not None, err
        return rule(obj, rid)["status"]
    return go


@pytest.mark.parametrize("rid, changes, want", [
    ("T.8.2.1", {}, "pass"),
    ("T.8.2.1", {"grade": "5.8"}, "fail"),
    ("T.8.2.1", {"grade": "8.8"}, "pass"),
    ("T.8.2.1", {"gradeStandard": "SAE", "grade": "5"}, "pass"),
    ("T.8.2.1", {"gradeStandard": "SAE", "grade": "2"}, "fail"),
    ("T.8.2.1", {"gradeStandard": "SAE", "grade": "8.8"}, "undetermined"),        # not an SAE grade
    ("T.8.2.1", {"gradeStandard": "AN", "grade": "AN6"}, "pass"),
    ("T.8.2.2", {"head": "buttonHead"}, "fail"),
    ("T.8.2.2", {"head": "other"}, "undetermined"),
    ("T.8.2.3", {"countersunk": True}, "fail"),
    ("T.8.2.3", {"countersunk": False, "head": "other"}, "undetermined"),         # the field alone does not pass
    ("T.8.2.4", {"locking": "nylonLockNut", "maxTemperatureC": 80}, "pass"),
    ("T.8.2.4", {"locking": "nylonLockNut", "maxTemperatureC": 80.1}, "fail"),
    ("T.8.2.4", {"locking": "nylonLockNut", "maxTemperatureC": None}, "undetermined"),
    ("T.8.2.4", {"locking": "prevailingTorqueNut", "maxTemperatureC": 81}, "undetermined"),
    ("T.8.2.4", {"locking": "allMetalLockNut", "maxTemperatureC": 300}, "pass"),
    ("T.8.2.4", {"locking": "threadLocker"}, "fail"),
    ("T.8.2.4", {"locking": "none"}, "fail"),
    ("T.8.2.5", {"threadsBeyondNut": 1.9}, "fail"),
    ("T.8.2.5", {"threadsBeyondNut": None}, "undetermined"),
    ("T.8.2.5", {"threadsBeyondNut": None, "locking": "safetyWire"}, "pass"),
    ("T.8.3.1", {}, "needs_evidence"),
    ("T.8.3.1", {"lockingVisible": True}, "needs_evidence"),
    ("T.8.3.1", {"lockingVisible": False}, "fail"),
    ("V.3.1.4", {}, "pass"),
    ("V.3.1.4", {"threadsBeyondNut": 1}, "fail"),
    ("V.3.2.8", {}, "undetermined"),                                              # none of that use
])
def test_critical_fasteners(status, rid, changes, want):
    assert status(rid, fasteners=[bolt(**changes)]) == want


@pytest.mark.parametrize("rid, use", [("V.3.2.8", "steering"), ("T.3.1.10", "brake"), ("T.3.1.10", "brakePedal"),
                                      ("IC.6.1.2.d", "fuelRail"), ("T.5.2.9", "scatterShield"), ("F.5.4.2", "primaryStructure")])
def test_uses(status, rid, use):
    assert status(rid, fasteners=[bolt(use)]) == "pass"
    assert status(rid, fasteners=[bolt(use), bolt(use, id="weak", grade="4.8")]) == "fail"


@pytest.mark.parametrize("rid, use, changes, want", [
    ("T.5.2.9", "scatterShield", {"diameterMm": 6}, "pass"),
    ("T.5.2.9", "scatterShield", {"diameterMm": 5.9}, "fail"),
    ("T.2.5.8", "lapBelt", {"diameterMm": 9.525}, "pass"),
    ("T.2.5.8", "lapBelt", {"diameterMm": 9.5}, "undetermined"),                  # the maker's size may be smaller
    ("T.2.5.8", "lapBelt", {"diameterMm": 9.5, "manufacturerDiameterMm": 10}, "fail"),
    ("T.2.5.8", "lapBelt", {"diameterMm": 8, "manufacturerDiameterMm": 8}, "pass"),
    ("T.2.6.4", "shoulderBelt", {"diameterMm": 9.525}, "pass"),
    ("T.2.7.5", "antiSubmarineBelt", {"diameterMm": 7.9375}, "pass"),
    ("T.2.7.5", "antiSubmarineBelt", {"diameterMm": 7.9, "manufacturerDiameterMm": 9}, "fail"),
])
def test_bolt_sizes(status, rid, use, changes, want):
    assert status(rid, fasteners=[bolt(use, **changes)]) == want


def test_a_wrapped_belt_has_no_bolt(status):
    assert status("T.2.7.5", harness={"antiSubmarineAttachment": "wrapAroundTube"}) == "pass"
    assert status("T.2.7.5", harness={"antiSubmarineAttachment": "boltToTab"}) == "undetermined"
    assert status("T.2.7.5", harness={"antiSubmarineAttachment": "wrapAroundTube"},
                  fasteners=[bolt("antiSubmarineBelt", grade="4.8")]) == "fail"


@pytest.mark.parametrize("rid, changes, want", [
    ("T.2.4.3.a", {}, "needs_evidence"),
    ("T.2.4.3.a", {"beltsPerBracket": 2}, "needs_evidence"),
    ("T.2.4.3.a", {"beltsPerBracket": None}, "needs_evidence"),
    ("T.2.4.3.a", {"platesPerBracket": 1, "thicknessMm": 1, "beltsPerBracket": 2}, "fail"),      # 9 000 N at the hole
    ("T.2.4.3.b", {"thicknessMm": 1.6}, "pass"),
    ("T.2.4.3.b", {"thicknessMm": 1.59}, "fail"),
    ("T.2.4.4.a", {}, "pass"),
    ("T.2.4.4.a", {"attachment": "bolted", "boltCount": 1}, "fail"),
    ("T.2.4.4.a", {"attachment": "bolted", "boltCount": 2}, "undetermined"),                     # no harnessBracket bolts
    ("T.2.4.4.b", {"baseMm": 39.9}, "fail"),
    ("T.2.4.4.c", {"shear": "single", "weldedBothSides": False}, "fail"),
    ("T.2.4.4.c", {"shear": "single", "weldedBothSides": True}, "undetermined"),
])
def test_harness_brackets(status, rid, changes, want):
    assert status(rid, brackets=[tab(**changes)]) == want


@pytest.mark.parametrize("changes, verdict", [
    ({"widthMm": 23.888}, "unknown"),                            # 180 x 13.888 x 4 x 2 = 19 999 N: under the 30 kN of two belts
    ({"widthMm": 31}, "unknown"),                                # tear-out 24 926 N
    ({"widthMm": 31, "edgeDistanceMm": 24}, "yes"),              # 30 240 N at the hole, tear-out 31 573 N
    ({"widthMm": 22}, "no"),                                     # 28 800 N even at 300 MPa
])
def test_tab_strength(check, layout, frame, changes, verdict):
    _, obj, _ = check([], car(layout), frame, {"brackets": [tab(beltsPerBracket=2, **changes)]})
    assert verdicts(obj, "T.2.4.3.a") == {"lap tabs": verdict}


@pytest.mark.parametrize("use, edge, want", [("primaryStructure", 20, "pass"), ("primaryStructure", 19.9, "fail"),
                                             ("lapBelt", 20, "pass"), ("lapBelt", 19.9, "fail"), ("brakePedal", 19.9, "fail"),
                                             ("harnessBracket", 19.9, "fail"), ("seat", 19.9, "fail"),
                                             ("engineMount", 19.9, "undetermined"), ("suspension", 12, "pass")])
def test_edge_distance_ratio(status, use, edge, want):
    """e is from the hole's edge: 20 - 5 = 15 = 1.5 x 10."""
    assert status("F.5.4.3", brackets=[tab(use=use, edgeDistanceMm=edge)]) == want


def test_no_bolted_joints_in_the_primary_structure(status):
    assert status("F.5.4.1", frameDetails={"boltedPrimaryJoints": 0}) == "pass"
    assert status("F.5.4.1", frameDetails={"boltedPrimaryJoints": 0}, fasteners=[bolt("primaryStructure")]) == "undetermined"
    assert status("F.5.4.1") == "undetermined"


@pytest.mark.parametrize("changes, want", [
    ({}, "needs_evidence"),
    ({"mounting": "singleShear"}, "needs_evidence"),
    ({"mounting": "singleShear", "captureOdMm": 20, "housingIdMm": 20}, "fail"),
    ({"mounting": "singleShear", "captureOdMm": 20.1, "housingIdMm": 20}, "needs_evidence"),
])
def test_spherical_joints(status, changes, want):
    assert status("V.3.1.5", links=[link(), link("steering", **changes)]) == want


def test_jam_nuts(status):
    assert status("T.8.4", links=[link()]) == "needs_evidence"
    assert status("T.8.4", links=[link(jamNut=False)]) == "fail"


def test_bad_rows_are_rejected(check, layout, frame):
    for section, row in (("fasteners", bolt(diameterMm=0)), ("fasteners", bolt(color="red")), ("fasteners", bolt(locking="glue")),
                         ("brackets", tab(thicknessMm=-1)), ("links", link("hydraulic"))):
        code, obj, err = check([], car(layout), frame, {section: [row]})
        assert code == 3 and obj is None and section in err


# ---- brakes ----

def brakes(**kw):
    """Hand calculation, driver 500 N: pushrod 2000 N. Front 0.7: 1400 N x (30/15)^2 x 2 pads x 0.45 x 80 mm = 403.2 N m a
    caliper. Tyre friction 1.5, height 300, wheelbase 1550: transfer 0.29032 of the weight (300 kg: 2943 N). A front wheel at
    1.5 locks at 1.5 x 2943 x (0.5 + 0.29032) / 2 x 200 mm = 348.9 N m; a rear one, 172.8 N m a caliper, at 92.6 N m."""
    pedal = {"material": "steel", "construction": "fabricated", "padToPivotMm": 200, "pushrodToPivotMm": 50, "driverForceN": 500,
             "plates": 2, "plateThicknessMm": 5, "plateDepthMm": 45, **kw.pop("pedal", {})}
    light = {"colour": "red", "background": "black", "shape": "rectangular", "shiningAreaCm2": 15, "widthMm": 150, "heightMm": 30,
             "ledSpacingMm": 20, "diffuser": False, "ledRows": 1, **kw.pop("light", {})}
    circuits = [{"id": c, "wheels": w, "reservoir": f"{c} reservoir", "masterCylinder": f"{c} cylinder",
                 "masterCylinderBoreMm": 15, "balanceShare": s, **kw.pop(c, {})}
                for c, w, s in (("front", ["FL", "FR"], 0.7), ("rear", ["RL", "RR"], 0.3))]
    b = {"operatedBy": "singlePedal", "brakeByWire": False, "circuits": circuits,
         "caliper": {"pistonDiameterMm": 30, "pistonsPerPad": 1, "padsPerCaliper": 2, "padFriction": 0.45},
         "rotor": {"effectiveRadiusMm": 80}, "tyre": {"radiusMm": 200, "frictionCoefficient": 1.5},
         "car": {"massKg": 300, "cgHeightMm": 300, "rearWeightFraction": 0.5, "wheelbaseMm": 1550},
         "pedal": pedal, "lineBurstMPa": 80, "hoseBurstMPa": 80, "light": light}
    for k, v in kw.items():
        b[k] = {**b[k], **v} if isinstance(v, dict) else v
    return b


@pytest.fixture(scope="session")
def brake_car(check, layout, frame):
    """The reference frame's own wheels set the tyre radius and wheelbase; the cylinders are added to the layout."""
    lay = car(layout)
    lay["boxes"].update({f"{c} {n}": {"min": [1000, y, 300], "max": [1050, y + 40, 350], "role": r}
                         for c, y in (("front", 0), ("rear", 60))
                         for n, r in (("cylinder", "brakeMasterCylinder"), ("reservoir", "brakeReservoir"))})
    wheels = {w["position"]: w for w in frame["wheels"]} if isinstance(frame["wheels"], list) else frame["wheels"]
    wb = wheels["FL"]["center"]["x"] - wheels["RL"]["center"]["x"] if isinstance(wheels["FL"]["center"], dict) \
        else wheels["FL"]["center"][0] - wheels["RL"]["center"][0]
    radius = wheels["FL"].get("radius", wheels["FL"].get("radiusMm"))

    def go(rid, scale=1.0, **kw):
        b = brakes(**kw)
        if "tyre" not in kw:
            b["tyre"]["radiusMm"] = radius
        if "car" not in kw:
            b["car"].update(wheelbaseMm=wb, cgHeightMm=300 * wb / 1550)       # same load transfer as the hand calculation
        b["pedal"]["driverForceN"] *= scale * radius / 200                    # same margin as the hand calculation
        code, obj, err = check([], lay, frame, {"brakes": b})
        assert obj is not None, err
        return rule(obj, rid)["status"], verdicts(obj, rid)
    return go


def test_locking(brake_car):
    """The front is the tighter axle: 403.2 / 348.9 = 1.1556."""
    assert brake_car("T.3.1.2.c")[0] == "needs_evidence"
    assert brake_car("T.3.1.2.c")[1] == {"locking": "yes"}
    assert brake_car("T.3.1.2.c", scale=1 / 1.155)[1] == {"locking": "yes"}
    assert brake_car("T.3.1.2.c", scale=1 / 1.156)[1] == {"locking": "no"}
    assert brake_car("T.3.1.2.c", front={"balanceShare": 0.89}, rear={"balanceShare": 0.11})[1] == {"locking": "no"}    # rear short
    assert brake_car("T.3.1.2.c", tyre={"radiusMm": 150})[1] == {"locking": "unknown"}                                 # not the layout's


@pytest.mark.parametrize("rid, kw, want", [
    ("T.3.1.1", {}, "pass"),
    ("T.3.1.1", {"circuits": []}, "fail"),
    ("T.3.1.2.a", {}, "pass"),
    ("T.3.1.2.a", {"rear": {"wheels": ["RL"]}}, "fail"),
    ("T.3.1.2.b", {}, "pass"),
    ("T.3.1.2.b", {"operatedBy": "other"}, "undetermined"),
    ("T.3.1.3", {}, "needs_evidence"),
    ("T.3.1.3", {"rear": {"masterCylinder": "front cylinder"}}, "fail"),
    ("T.3.1.3", {"rear": {"wheels": ["RL"]}}, "fail"),                       # losing the front leaves one wheel
    ("T.3.1.4", {}, "pass"),
    ("T.3.1.4", {"rear": {"reservoir": "front reservoir"}}, "undetermined"),
    ("T.3.1.4", {"rear": {"reservoir": "no such box"}}, "undetermined"),
    ("T.3.1.6", {}, "needs_evidence"),
    ("T.3.1.6", {"brakeByWire": True}, "fail"),
    ("T.3.2.1", {}, "pass"),
    ("T.3.2.1", {"pedal": {"construction": "cast"}}, "fail"),
    ("T.3.2.1", {"pedal": {"material": "titanium"}}, "fail"),                # fabricated titanium
    ("T.3.2.1", {"pedal": {"material": "titanium", "construction": "machined"}}, "pass"),
    ("T.3.2.2", {"hoseBurstMPa": 20}, "fail"),                               # 5600 N on a 15 mm bore: 31.7 MPa
    ("T.3.4.2.a", {}, "pass"),
    ("T.3.4.2.a", {"light": {"background": "red"}}, "fail"),
    ("T.3.4.2.b", {}, "pass"),
    ("T.3.4.2.b", {"light": {"shiningAreaCm2": 14.9}}, "fail"),
    ("T.3.4.2.b", {"light": {"shiningAreaCm2": 46}}, "undetermined"),        # the outline is 45 cm2
    ("T.3.4.3", {}, "pass"),
    ("T.3.4.3", {"light": {"ledSpacingMm": 20.1}}, "fail"),
    ("T.3.4.3", {"light": {"ledSpacingMm": 30, "diffuser": True}}, "pass"),
    ("T.3.4.4", {}, "pass"),
    ("T.3.4.4", {"light": {"widthMm": 149}}, "fail"),
    ("T.3.4.4", {"light": {"widthMm": 100, "ledRows": 2}}, "pass"),
])
def test_brake_specification(brake_car, rid, kw, want):
    assert brake_car(rid, **kw)[0] == want


@pytest.mark.parametrize("pedal, verdict", [
    ({}, "yes"),                                                             # 2000 x 150 x 6 / (2 x 5 x 45^2) = 88.9 MPa
    ({"plateDepthMm": 31.7}, "yes"),                                         # 179.1 MPa, welded steel 180
    ({"plateDepthMm": 31.6}, "unknown"),                                     # 180.3 MPa
    ({"plateDepthMm": 31.6, "yieldMPa": 305}, "yes"),
    ({"material": "aluminum"}, "unknown"),                                   # no yield given
])
def test_pedal_at_2000_newtons(brake_car, pedal, verdict):
    assert brake_car("T.3.2.2", pedal=pedal)[1] == {"2000 N on the pedal": verdict}


def test_bad_brakes_are_rejected(check, layout, frame):
    for kw in ({"front": {"balanceShare": 0.8}}, {"pedal": {"pushrodToPivotMm": 200}}, {"rear": {"id": "front"}},
               {"front": {"wheels": ["XL"]}}):
        code, obj, err = check([], car(layout), frame, {"brakes": brakes(**kw)})
        assert code == 3 and "brakes" in err


# ---- harness, head restraint, cockpit, steering, suspension, wheels ----

HARNESS = {"points": 6, "specification": "SFI 16.1", "expiryYear": 2027, "lapAdjuster": "tiltLock", "shoulderType": "separateStraps",
           "lapAttachment": "boltToTab", "shoulderAttachment": "wrapAroundBar", "antiSubmarineAttachment": "wrapAroundTube",
           "antiSubmarineTube": "ASB", "antiSubmarineBeltCanTouchGround": False}
# y +-100, z 830 to 1100, in front of the Main Hoop (x 0, top 1162.7) and 30 mm from the firewall (x -20)
PAD = {"min": [10, -100, 830], "max": [60, 100, 1100], "role": "headRestraint"}
RESTRAINT = {"foam": "CONFOR CF45", "lateralLoadEccentricityMm": 90, "struts": {"members": ["S_L", "S_R"]}}


def with_tubes(frame, strut=(500, 25.4, 1.65), asb_y=235, asb_role="harnessAttachment"):
    """Struts at x 0, y +-150, up to z 1150; and a tube across the Lower Side Impact tubes, which are at y +-235 where x is 500."""
    f = json.loads(json.dumps(frame))
    length, od, wall = strut

    def tube(mid, role, a, b, od, wall):
        for end, (x, y, z) in (("a", a), ("b", b)):
            f["nodes"].append({"id": f"{mid}_{end}", "x": x, "y": y, "z": z})
        f["members"].append({"id": mid, "role": role, "material": "steel", "section": {"shape": "round", "od": od, "wall": wall},
                             "segments": [{"kind": "line", "from": f"{mid}_a", "to": f"{mid}_b"}], "sourceIds": []})
    for mid, y in (("S_L", 150), ("S_R", -150)):
        tube(mid, "structural", (0, y, 1150 - length), (0, y, 1150), od, wall)
    tube("ASB", asb_role, (500, -asb_y, 100), (500, asb_y, 100), 25.4, 1.65)
    return f


def driver(check, layout, frame, rid, boxes=None, travel=None, **sections):
    lay = car(layout)
    lay["boxes"].update(boxes or {})
    code, obj, err = check([], lay, frame, sections, travel)
    assert obj is not None, err
    vs = set(verdicts(obj, rid).values())
    return rule(obj, rid)["status"], "no" if "no" in vs else "unknown" if "unknown" in vs else "yes"


@pytest.mark.parametrize("rid, change, status", [
    ("T.2.2.1", {}, "pass"),
    ("T.2.2.1", {"points": 4}, "fail"),
    ("T.2.2.1", {"specification": "other"}, "undetermined"),
    ("T.2.2.2", {"labelled": True}, "needs_evidence"),
    ("T.2.2.2", {"labelled": False}, "fail"),
    ("T.2.2.3", {}, "pass"),
    ("T.2.2.3", {"expiryYear": 2026}, "fail"),
    ("T.2.2.6", {"modified": True}, "fail"),
    ("T.2.3.1", {}, "undetermined"),                                         # the reference driver is reclined by 40 degrees
    ("T.2.3.1", {"antiSubmarineAdjuster": "tiltLock"}, "pass"),
    ("T.2.3.1", {"antiSubmarineSets": 2}, "pass"),
    ("T.2.3.1", {"points": 5, "antiSubmarineAdjuster": "tiltLock"}, "fail"),
    ("T.2.3.2", {}, "pass"),
    ("T.2.3.2", {"lapAdjuster": "other"}, "undetermined"),
    ("T.2.3.3", {}, "pass"),
    ("T.2.3.3", {"shoulderType": "yType"}, "fail"),
    ("T.2.4.5", {}, "pass"),
    ("T.2.4.5", {"lapAttachment": "clipToEye"}, "undetermined"),
    ("T.2.4.6", {"antiSubmarineAttachment": None}, "undetermined"),
    ("T.2.5.2", {"touchesSeatOrStructure": True}, "fail"),
    ("T.2.5.3", {"seatOpeningsRolled": False}, "fail"),
    ("T.2.5.3", {"seatOpeningsRolled": True}, "needs_evidence"),
    ("T.2.5.6", {}, "pass"),
    ("T.2.5.6", {"lapAttachment": "wrapAroundTube"}, "fail"),
    ("T.2.5.7", {"lapPivotsFreely": False}, "fail"),
    ("T.2.6.3", {}, "pass"),
    ("T.2.6.3", {"shoulderAttachment": "boltToTab"}, "undetermined"),
    ("T.2.7.1", {}, "pass"),
    ("T.2.7.1", {"points": 5}, "undetermined"),
    ("T.2.7.4", {}, "needs_evidence"),
    ("T.2.7.4", {"antiSubmarineBeltCanTouchGround": True}, "fail"),
    ("T.2.7.4", {"antiSubmarineAttachment": "wrapAroundBar"}, "fail"),
])
def test_harness(check, layout, frame, rid, change, status):
    h = {k: v for k, v in {**HARNESS, **change}.items() if v is not None}
    assert driver(check, layout, with_tubes(frame), rid, harness=h)[0] == status


@pytest.mark.parametrize("tube, name, verdict", [
    ({}, "ASB", "yes"),
    ({"asb_y": 234}, "ASB", "unknown"),                                      # stops 1 mm short of the tubes' centrelines
    ({"asb_role": "structural"}, "ASB", "unknown"),
    ({}, "S_L", "unknown"),
])
def test_tube_for_the_anti_submarine_belts(check, layout, frame, tube, name, verdict):
    assert driver(check, layout, with_tubes(frame, **tube), "T.2.7.4", harness={**HARNESS, "antiSubmarineTube": name})[1] == verdict


@pytest.mark.parametrize("strut, change, pad, verdict", [
    # wall 1.65: I = 3.14 / 64 x (25.4^4 - 22.1^4) = 8717.8 mm4; 900 L / 4 x 12.7 / I = 0.32778 L MPa
    ((549, 25.4, 1.65), {}, {}, "yes"),                                      # 179.95
    ((550, 25.4, 1.65), {}, {}, "unknown"),                                  # 180.28
    ((500, 10, 1), {}, {}, "no"),                                            # 1942, over 2 x 600 for two struts
    ((500, 25.4, 1.65), {"lateralLoadEccentricityMm": 375}, {}, "yes"),      # 4/3 x 375 = 500
    ((500, 25.4, 1.65), {"lateralLoadEccentricityMm": 376}, {}, "unknown"),
    ((500, 25.4, 1.65), {"lateralLoadEccentricityMm": None}, {}, "unknown"),
    ((500, 25.4, 1.65), {"struts": {"members": ["S_L"]}}, {}, "unknown"),
    ((500, 25.4, 1.65), {"struts": {}}, {}, "unknown"),
    ((500, 25.4, 1.65), {}, {"max": [60, 151, 1100]}, "unknown"),            # padding beyond the struts
])
def test_head_restraint_struts(check, layout, frame, strut, change, pad, verdict):
    got = driver(check, layout, with_tubes(frame, strut), "T.2.8.5", {"pad": {**PAD, **pad}}, headRestraint={**RESTRAINT, **change})
    assert got == ("fail" if verdict == "no" else "needs_evidence", verdict)


@pytest.mark.parametrize("rid, change, boxes, verdict", [
    ("T.2.8.1", {}, {}, "yes"),
    ("T.2.8.2", {"nearVertical": False}, {}, "no"),
    ("T.2.8.3", {}, {}, "yes"),
    ("T.2.8.3", {}, {"pad": {**PAD, "min": [-50, -100, 830]}}, "unknown"),   # behind the hoop the brace is below z 1000
    ("T.2.8.3", {}, {"pad": {**PAD, "min": [10, -250, 830]}}, "unknown"),     # outside the hoop's bend
    ("T.2.8.4", {}, {}, "yes"),
    ("T.2.8.4", {}, {"camera": {"min": [85, -20, 900], "max": [100, 20, 950], "role": "other"}}, "no"),        # exactly 25
    ("T.2.8.4", {}, {"camera": {"min": [85.1, -20, 900], "max": [100, 20, 950], "role": "other"}}, "yes"),
    ("T.2.8.4", {"itemsAttached": True}, {}, "no"),
    ("T.2.8.7.a", {}, {}, "yes"),
    ("T.2.8.7.a", {"foam": "other"}, {}, "unknown"),
])
def test_head_restraint(check, layout, frame, rid, change, boxes, verdict):
    assert driver(check, layout, with_tubes(frame), rid, {"pad": PAD, **boxes}, headRestraint={**RESTRAINT, **change})[1] == verdict


def springs(**kw):
    """(200 / 2 - 15) x 9.81 = 833.85 N on a corner; 133.416 N/mm x 0.5^2 = 33.354 N/mm at the wheel: 25 mm of sag."""
    return {"springs": [{"axle": a, "springRateNPerMm": 133.416, "preloadMm": 0, "motionRatio": 0.5, "axleMassWithDriverKg": 200,
                         "unsprungPerCornerKg": 15, "sagMm": 99, **kw} for a in ("front", "rear")]}


@pytest.mark.parametrize("change, verdict", [
    ({}, "yes"),                                                             # 25 bump + min(25, 25)
    ({"springRateNPerMm": 133.5}, "no"),                                     # 24.98 of sag: the declared 99 is not used
    ({"preloadMm": 0.1}, "no"),                                              # 24.8
    ({"springRateNPerMm": 100}, "yes"),
])
def test_usable_wheel_travel(check, layout, frame, change, verdict):
    susp = steering_suspension()
    for w in ("RL", "RR"):
        susp["corners"][w] = {"wheelZStatic": 228.6, "wheelZFullBump": 253.6, "wheelZFullDroop": 203.6}
    assert driver(check, layout, frame, "V.3.1.1", travel=susp)[1] == "unknown"
    code, obj, err = check([], car(layout), frame, {"suspension": springs(**change)}, susp)
    assert obj is not None, err
    assert set(verdicts(obj, "V.3.1.1").values()) == {verdict}


@pytest.mark.parametrize("rid, sections, status", [
    ("T.1.3.4", {"cockpit": {"movingPartsShielded": {"shieldsRemovable": False}}}, "fail"),
    ("T.1.4.1", {"cockpit": {"accelerator": {"returnsToZero": True, "positiveStop": True}}}, "needs_evidence"),
    ("T.1.4.1", {"cockpit": {"accelerator": {"returnsToZero": True, "positiveStop": False}}}, "fail"),
    ("T.1.4.2", {"cockpit": {"accelerator": {"jammableMechanismCovered": False}}}, "fail"),
    ("V.3.1.3", {"suspension": {"mountingPointsVisible": False, "coversRemovable": False}}, "fail"),
    ("V.3.1.3", {"suspension": {"mountingPointsVisible": False, "coversRemovable": True}}, "needs_evidence"),
    ("V.3.2.1", {"steering": {"actuation": "mechanical"}}, "needs_evidence"),
    ("V.3.2.1", {"steering": {"actuation": "other"}}, "fail"),
    ("V.3.2.2", {"steering": {"electricallyOperated": True}}, "fail"),
    ("V.3.2.3", {"steering": {"rigidLinkage": False}}, "fail"),
    ("V.3.2.7", {"steering": {"bondedJoints": True}}, "fail"),
    ("V.3.2.10", {"steering": {"rearWheelSteering": False}}, "pass"),
    ("V.3.2.10", {"steering": {"rearWheelSteering": True}}, "undetermined"),
    ("V.3.3.2", {"steering": {"wheel": {"quickDisconnect": False}}}, "fail"),
    ("V.3.3.4", {"steering": {"wheel": {"perimeter": "nearRound", "concaveSections": True}}}, "fail"),
    ("V.4.1", {"wheels": {"rimDiameterMm": 203.2}}, "pass"),
    ("V.4.1", {"wheels": {"rimDiameterMm": 203.1}}, "fail"),
    ("V.4.2.1", {"wheels": {"lugsPerWheel": 4}}, "pass"),
    ("V.4.2.1", {"wheels": {"lugsPerWheel": 1}}, "undetermined"),
    ("V.4.2.2", {"wheels": {"customLugBolts": True}}, "undetermined"),
    ("V.4.2.3", {"wheels": {"lugNutMaterial": "aluminum"}}, "undetermined"),
    ("V.4.2.3", {"wheels": {"lugNutMaterial": "steel"}}, "pass"),
    ("V.4.3.2", {"tyres": {"wet": None}}, "pass"),
    ("V.4.3.2", {"tyres": {}}, "undetermined"),
    ("V.4.3.2", {"tyres": {"wet": {"treadDepthMm": 2.3}}}, "fail"),
    ("V.4.3.4", {"tyres": {"pressureKPa": 83, "pressureMinKPa": 70, "pressureMaxKPa": 83}}, "pass"),
    ("V.4.3.4", {"tyres": {"pressureKPa": 83, "pressureMinKPa": 84}}, "fail"),
    ("V.4.3.4", {"tyres": {"pressureKPa": 83}}, "undetermined"),
    ("V.4.3.5", {"tyres": {"warmers": True}}, "fail"),
])
def test_declared_systems(check, layout, frame, rid, sections, status):
    assert driver(check, layout, frame, rid, **sections)[0] == status


def test_bad_driver_sections_are_rejected(check, layout, frame):
    twice = {"springs": springs()["springs"][:1] * 2}
    for bad in ({"harness": {"specification": "SFI 99"}}, {"suspension": twice}, {"suspension": springs(motionRatio=0)},
                {"steering": {"wheel": {"quickDisconnect": "yes"}}}):
        code, obj, err = check([], car(layout), frame, bad)
        assert code == 3 and next(iter(bad)) in err


# ---- intake, fuel, exhaust, cooling, scatter shield, electrical system, firewall ----

def intake(**kw):
    return {"intake": kw}


def tank(part, **kw):
    return {"fuel": {part: kw}}


def electrical(part=None, **kw):
    return {"electrical": {part: kw} if part else kw}


BATTERY = {"chemistry": "leadAcid", "maximumDischargeA": 130, "overcurrentTripA": 130}


@pytest.mark.parametrize("rid, sections, status", [
    ("IC.2.3.1", intake(manifoldAttachment="boltedBracketToHead"), "pass"),
    ("IC.2.3.1", intake(manifoldAttachment="hoseClamp"), "fail"),
    ("IC.2.3.1", intake(manifoldAttachment="welded"), "undetermined"),
    ("IC.2.3.1", {}, "undetermined"),
    ("IC.2.3.2", {"fasteners": [bolt("intake")]}, "pass"),
    ("IC.2.3.2", {"fasteners": [bolt("intake", locking="none")]}, "fail"),
    ("IC.2.3.2", {"fasteners": [bolt()]}, "undetermined"),                    # no intake fastener listed
    ("IC.2.3.3.a", intake(supportToEngine="isolated"), "fail"),
    ("IC.2.3.3.b", intake(supportToChassis="rigid"), "fail"),
    ("IC.2.3.3.b", intake(supportToChassis="isolated"), "pass"),
    ("IC.2.4.5", intake(restrictorFixed=True), "needs_evidence"),
    ("IC.2.4.5", intake(restrictorFixed=False), "fail"),
    ("IC.2.4.6", {"throttle": {"body": "single butterfly"}}, "pass"),
    ("IC.2.4.6", {"throttle": {"body": "barrel"}}, "undetermined"),
    ("IC.2.4.6", {"throttle": {"body": "butterfly"}, **intake(restrictorInBarrelThrottle=True)}, "fail"),
    ("IC.2.5.1", intake(aspiration="natural"), "pass"),
    ("IC.2.5.4", intake(aspiration="turbocharged"), "undetermined"),
    ("IC.2.6", intake(breatherRoutedToIntake=False), "pass"),
    ("IC.2.6", intake(breatherRoutedToIntake=True), "undetermined"),
    ("IC.3.3.2", {"throttle": {"returnSpringsAtBody": 2, "tpsUsedAsSpring": False}}, "pass"),
    ("IC.3.3.2", {"throttle": {"returnSpringsAtBody": 1}}, "fail"),
    ("IC.3.3.2", {"throttle": {"returnSpringsAtBody": 2, "tpsUsedAsSpring": True}}, "fail"),
    ("IC.3.3.3", {"throttle": {"failsClosed": True}}, "needs_evidence"),
    ("IC.3.3.3", {"throttle": {"failsClosed": False}}, "fail"),
    ("IC.5.2.1.a", tank("tank", fillableWithoutMoving=False), "fail"),
    ("IC.5.3.1.b", tank("tank", rigid=True, carriesStructuralLoad=True), "fail"),
    ("IC.5.3.1.b", tank("tank", rigid=False, carriesStructuralLoad=True), "needs_evidence"),
    ("IC.5.3.2", tank("tank", rigid=True), "pass"),
    ("IC.5.3.2", tank("tank", rigid=False), "undetermined"),
    ("IC.5.3.4", tank("tank", variableCapacity=True), "fail"),
    ("IC.5.4.4.c", tank("filler", beadedEnds=False), "fail"),
    ("IC.5.4.5", tank("filler", levelLineBelowTopMm=12), "needs_evidence"),
    ("IC.5.4.5", tank("filler", levelLineBelowTopMm=11.9), "fail"),
    ("IC.5.4.5", tank("filler", levelLineBelowTopMm=25.1), "fail"),
    ("IC.5.4.5", tank("filler", levelLineBelowTopMm=18, levelLinePermanent=False), "fail"),
    ("IC.5.4.6", tank("filler", visibleWithoutRemovingParts=False), "fail"),
    ("IC.5.4.7", tank("filler", directCanAccess=False), "fail"),
    ("IC.6.1", tank("injection", pressureBar=9.9), "pass"),
    ("IC.6.1", tank("injection", pressureBar=10), "undetermined"),
    ("IC.6.1.2.b", tank("injection", rail="metal"), "pass"),
    ("IC.6.1.2.b", tank("injection", rail="rapidPrototyped"), "fail"),
    ("IC.6.1.2.c", tank("injection", railAttachment="plasticTie"), "fail"),
    ("IC.7.2.4", {"exhaust": {"wrapped": True}}, "fail"),
    ("IC.7.3.2", {"exhaust": {"adjustable": False}}, "pass"),
    ("IC.7.3.2", {"exhaust": {"adjustable": True}}, "undetermined"),
    ("IC.7.4", {"exhaust": {"breatherConnected": False, "vacuumDeviceConnected": True}}, "fail"),
    ("T.5.4.1", {"cooling": {"coolant": "plainWater", "additives": True}}, "fail"),
    ("T.5.4.1", {"cooling": {"coolant": "plainWater", "additives": False}}, "needs_evidence"),
    ("T.5.5.1", {"cooling": {"sealed": False}}, "fail"),
    ("T.5.6.2.a", {"cooling": {"catchCanMaterial": "aluminium"}}, "pass"),
    ("T.5.6.2.a", {"cooling": {}}, "undetermined"),
    ("T.5.6.2.c", {"cooling": {"catchCanRetention": "tape"}}, "fail"),
    ("T.5.2.5", {"chainGuard": {"maxGapMm": 2.99}}, "pass"),
    ("T.5.2.5", {"chainGuard": {"maxGapMm": 3}}, "fail"),
    ("T.5.2.7.a", {"chainGuard": {"material": "steel", "thicknessMm": 2.66}}, "pass"),
    ("T.5.2.7.a", {"chainGuard": {"material": "steel", "thicknessMm": 2.65}}, "fail"),
    ("T.5.2.7.a", {"chainGuard": {"material": "aluminum", "thicknessMm": 6}}, "fail"),
    ("T.5.2.10.c", {"chainGuard": {"fingerGuardMeshOpeningMm": 12}}, "fail"),
    ("IC.8.1", electrical(onboardStarter=False), "fail"),
    ("IC.8.3.1", electrical(maximumVoltageV=60), "pass"),
    ("IC.8.3.1", electrical(maximumVoltageV=60.1), "fail"),
    ("IC.9.1.3", electrical("cockpitSwitch", symbolAdjacent=False), "fail"),
    ("IC.9.4.2", electrical("cockpitSwitch", unobstructed=False), "fail"),
    ("T.9.2.2", electrical("battery", **BATTERY), "pass"),
    ("T.9.2.2", electrical("battery", **{**BATTERY, "overcurrentTripA": 131}), "fail"),
    ("T.9.2.2", electrical("battery", overcurrentTripA=100), "undetermined"),
    ("T.9.2.3", electrical("battery", positiveTerminalInsulated=False), "fail"),
    ("T.9.2.4", electrical("battery", wetCell=True, inDriverCompartment=False), "pass"),
    ("T.9.2.4", electrical("battery", wetCell=True, inDriverCompartment=True), "undetermined"),
    ("T.9.2.5", electrical("battery", **BATTERY), "pass"),
    ("T.9.2.6", electrical("battery", chemistry="lithium"), "undetermined"),
    ("T.1.8.4.a", electrical("battery", chemistry="lithium"), "undetermined"),
    ("T.9.3.2.a", electrical("masterSwitch", type="other"), "fail"),
    ("T.9.3.2.b", electrical("masterSwitch", rigidlyMounted=False), "fail"),
    ("T.9.3.2.c", electrical("masterSwitch", axis="lateral"), "pass"),
    ("T.9.3.2.c", electrical("masterSwitch", axis="longitudinal"), "fail"),
    ("T.9.3.2.d", electrical("masterSwitch", onHorizontal=True, onMarked=False), "fail"),
    ("T.9.3.2.e", electrical("masterSwitch", offMarked=False), "fail"),
    ("T.9.4.2", electrical("inertiaSwitch", resettable=True, rigidlyAttached=True, removableForTest=False), "fail"),
    ("T.9.4.3.a", electrical("inertiaSwitch", triggerG=[8, 11]), "pass"),
    ("T.9.4.3.a", electrical("inertiaSwitch", triggerG=[7.9, 11]), "fail"),
    ("T.9.4.3.a", electrical("inertiaSwitch", triggerG=[8, 11.1]), "fail"),
    ("T.9.4.3.a", electrical("inertiaSwitch", triggerG=[11, 8]), "fail"),
    ("T.1.8.3.a", {"firewall": {"rigid": True, "nonflammable": True, "permeable": True}}, "fail"),
    ("T.1.8.6.b", {"firewall": {"jointsSealed": True, "panelOverlapMm": 0}}, "fail"),
    ("T.1.8.6.b", {"firewall": {"jointsSealed": True, "panelOverlapMm": 15}}, "needs_evidence"),
    ("T.1.8.6.c", {"firewall": {"sealStressed": True}}, "fail"),
])
def test_powertrain_sections(check, layout, frame, rid, sections, status):
    assert driver(check, layout, frame, rid, **sections)[0] == status


def test_plenum_order(check, layout, frame):
    """IC.2.5.3 on boxes: the plenum is downstream of the throttle body, upstream of it, or undeclared."""
    def part(name, x, component, order):
        b = {"min": [x, 0, 400], "max": [x + 40, 40, 440], "role": "airIntake", "intakeComponent": component, "flowOrder": order}
        return {name: {k: v for k, v in b.items() if v is not None}}
    for throttle, plenum, want in ((1, 3, "yes"), (3, 1, "no"), (2, 2, "unknown"), (1, None, "unknown")):
        boxes = {**part("throttle", -400, "throttleBody", throttle), **part("plenum", -300, "plenum", plenum)}
        code, obj, err = check([], car(layout, **boxes), frame)
        if obj is None:                                                       # equal or missing orders may be rejected outright
            assert want == "unknown" and "flowOrder" in err
        else:
            assert set(verdicts(obj, "IC.2.5.3").values()) == {want}


# ---- attenuator, frame details, identification, equipment ----

def number(**kw):
    return {"identification": {"number": kw}}


def attenuator_car(layout, half_width, height):
    """The car with its attenuator's rear face set to 2 * half_width by height."""
    lay = car(layout)
    box = next(b for b in lay["boxes"].values() if b["role"] == "impactAttenuator")
    box["min"][1], box["max"][1], box["max"][2] = -half_width, half_width, box["min"][2] + height
    return lay


BOND = {"type": "standardHoneycomb", "attachment": "bonded", "bondAreaMm2": 7701, "adhesiveReferenceMPa": 10}


@pytest.mark.parametrize("rid, sections, status", [
    ("F.8.2.3", {"attenuator": {"plateAttachment": "welded", "plateWeldLengthMm": 25, "plateWeldGapMm": 25}}, "needs_evidence"),
    ("F.8.2.3", {"attenuator": {"plateAttachment": "welded", "plateWeldLengthMm": 24.9, "plateWeldGapMm": 20}}, "fail"),
    ("F.8.2.3", {"attenuator": {"plateAttachment": "welded", "plateWeldLengthMm": 25, "plateWeldGapMm": 25.1}}, "fail"),
    ("F.8.5.2", {"attenuator": BOND}, "pass"),
    ("F.8.5.2", {"attenuator": {**BOND, "attachment": "bolted"}}, "fail"),
    ("F.8.5.2", {"attenuator": {"type": "custom", "attachment": "bolted"}}, "undetermined"),
    ("F.8.5.3.b", {"attenuator": BOND}, "needs_evidence"),                    # 38,505 N against 38,500
    ("F.8.5.3.b", {"attenuator": {**BOND, "bondAreaMm2": 7700}}, "fail"),     # 38,500 is not over
    ("F.8.5.3.b", {"attenuator": {**BOND, "type": "standardFoam"}}, "fail"),
    ("F.8.5.3.c", {"attenuator": {"type": "standardFoam"}}, "undetermined"),
    ("F.5.3.1", {"frameDetails": {"holesAtLeast4mm": []}}, "pass"),
    ("F.5.3.1", {"frameDetails": {"holesAtLeast4mm": ["inspection hole"]}}, "undetermined"),
    ("F.5.3.3", {"frameDetails": {"openTubeEndsCapped": False}}, "fail"),
    ("F.5.11.2", {"frameDetails": {"externalItemsOnMainHoopBraces": []}}, "pass"),
    ("F.5.11.5", {"frameDetails": {"externalItemsOnMainHoopBraces": ["camera"]}}, "undetermined"),
    ("VE.1.1.1.a", number(places=["left", "right", "front"]), "pass"),
    ("VE.1.1.1.a", number(places=["front", "left"]), "fail"),
    ("VE.1.1.1.b", number(heightMm=149.9), "fail"),
    ("VE.1.1.1.c", number(font="serif"), "undetermined"),
    ("VE.1.1.1.d", number(strokeMm=18, spacingMm=17.9), "fail"),
    ("VE.1.1.1.d", number(strokeMm=18, spacingMm=18), "pass"),
    ("VE.1.1.1.e", number(numberColour="black", backgroundColour="white"), "pass"),
    ("VE.1.1.1.e", number(numberColour="red", backgroundColour="white"), "fail"),
    ("VE.1.1.1.e", number(numberColour="white"), "undetermined"),
    ("VE.1.1.1.f", number(backgroundShape="star"), "undetermined"),
    ("VE.1.1.1.g", number(marginMm=24), "fail"),
    ("VE.1.1.1.h", number(obscured=True), "fail"),
    ("VE.1.1.2", number(extraCharacters=True), "fail"),
    ("VE.1.2.b", {"identification": {"schoolNameHeightMm": 50, "schoolNameSides": ["left", "right"]}}, "pass"),
    ("VE.1.2.b", {"identification": {"schoolNameHeightMm": 50, "schoolNameSides": ["left"]}}, "fail"),
    ("VE.1.2.c", {"identification": {"schoolNameHighContrast": False}}, "fail"),
    ("VE.1.3", {"identification": {"saeLogo": ["front"]}}, "needs_evidence"),
    ("VE.1.3", {"identification": {"saeLogo": ["left"]}}, "fail"),
    ("VE.1.4", {"identification": {"inspectionStickerArea": {"widthMm": 250, "heightMm": 199}}}, "fail"),
    ("VE.2.1.2.c", {"jackingPoint": {"colour": "orange"}}, "pass"),
    ("VE.2.1.2.c", {"jackingPoint": {"colour": "red"}}, "fail"),
    ("VE.2.2.a", {"pushBar": {"removable": True, "people": 1}}, "fail"),
    ("VE.2.2.b", {"pushBar": {"canPull": False}}, "fail"),
    ("VE.2.3.1", {"extinguishers": {"count": 2, "withPushBar": 1, "inPaddock": 1}}, "pass"),
    ("VE.2.3.1", {"extinguishers": {"count": 2, "withPushBar": 2, "inPaddock": 0}}, "undetermined"),
    ("VE.2.3.1", {"extinguishers": {"count": 1, "inPaddock": 1}}, "undetermined"),   # an on board system may stand in
    ("VE.2.3.1", {"extinguishers": {"count": 0}}, "fail"),
    ("VE.2.3.2", {"extinguishers": {"mountedOnVehicle": True}}, "fail"),
    ("VE.2.3.3.a", {"extinguishers": {"capacityKg": 0.89}}, "fail"),
    ("VE.2.3.3.b", {"extinguishers": {"medium": "halon"}}, "fail"),
    ("VE.2.3.3.b", {"extinguishers": {"medium": "carbonDioxide"}}, "undetermined"),
    ("VE.2.3.3.c", {"extinguishers": {"gauge": False}}, "fail"),
    ("VE.2.3.3.d", {"extinguishers": {"rating": "34B"}}, "pass"),
    ("VE.2.3.3.d", {"extinguishers": {"rating": "5BC"}}, "undetermined"),
    ("VE.2.5.1", {"camera": {"mounts": 0}}, "pass"),
    ("VE.2.5.4", {"camera": {"mounts": 1}}, "undetermined"),
    ("VE.2.5.3", {"camera": {"helmetMounted": True}}, "fail"),
    ("T.2.9", {"rollBarPadding": {"specification": "SFI 45.1", "thicknessMm": 12}}, "needs_evidence"),
    ("T.2.9", {"rollBarPadding": {"specification": "SFI 45.1", "thicknessMm": 11.9}}, "fail"),
    ("T.2.9", {"rollBarPadding": {"specification": "foam", "thicknessMm": 25}}, "needs_evidence"),
    ("VE.3.1.3", {"driverEquipment": {"syntheticUndergarments": True}}, "fail"),
    ("VE.3.2.1", {"driverEquipment": {"helmet": {"closedFace": False}}}, "fail"),
    ("VE.3.2.2", {"driverEquipment": {"helmet": {"standard": "Snell M2025R"}}}, "pass"),
    ("VE.3.2.2", {"driverEquipment": {"helmet": {"standard": "Snell M2010"}}}, "undetermined"),
    ("VE.3.3.1", {"driverEquipment": {"suit": {"standard": "SFI 3.2A/5", "pieces": 1, "layers": 2}}}, "pass"),
    ("VE.3.3.1", {"driverEquipment": {"suit": {"standard": "SFI 3.2A/1", "pieces": 1, "layers": 2}}}, "undetermined"),
    ("VE.3.3.1", {"driverEquipment": {"suit": {"standard": "SFI 3.2A/5", "pieces": 2, "layers": 2}}}, "fail"),
    ("VE.3.3.3", {"driverEquipment": {"balaclava": "Nomex"}}, "pass"),
    ("VE.3.3.4", {"driverEquipment": {"socks": "cotton"}}, "undetermined"),
    ("VE.3.3.5", {"driverEquipment": {"shoes": "SFI 3.3"}}, "pass"),
    ("VE.3.3.6", {"driverEquipment": {"gloves": {"allLeather": True}}}, "fail"),
    ("VE.3.3.7.b", {"driverEquipment": {"armRestraints": "SFI 3.3"}}, "pass"),
])
def test_identification_sections(check, layout, frame, rid, sections, status):
    if rid == "F.8.5.3.b":                                                   # the bond must fit the attenuator box's rear face
        got, obj, err = check([], attenuator_car(layout, 100, 100), frame, sections)
        assert obj is not None, err
        assert rule(obj, rid)["status"] == status
        return
    assert driver(check, layout, frame, rid, **sections)[0] == status


def test_bond_larger_than_the_attenuator(check, layout, frame):
    code, obj, err = check([], attenuator_car(layout, 40, 80), frame, {"attenuator": BOND})      # 6400 mm²
    assert obj is not None, err
    assert set(verdicts(obj, "F.8.5.3.b").values()) == {"unknown"}


def test_bad_powertrain_sections_are_rejected(check, layout, frame):
    for bad in ({"electrical": {"inertiaSwitch": {"triggerG": [8]}}}, {"intake": {"manifoldAttachment": "glue"}},
                {"fuel": {"tank": {"rigid": "yes"}}}, {"attenuator": {"type": "crumple"}}, {"identification": {"saeLogo": "front"}},
                {"driverEquipment": {"helmet": {"standard": 2020}}}):
        code, obj, err = check([], car(layout), frame, bad)
        assert code == 3 and next(iter(bad)) in err, (bad, err)
