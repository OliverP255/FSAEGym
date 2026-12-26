"""systems-check, lines: on a small frame-and-layout car whose numbers are easy to work out by hand.

The reference frame (refframe.py) has its lowest tube surface at z 87.3 and lowest nodes at z 100. The fluids layout of
test_layout_frame.py puts the firewall at x -21..-20, |y| <= 290; a floor panel is added under it.
"""

import json
import os
import subprocess
import tempfile

import pytest

from test_layout_frame import frame, layout, panel, exhaust, with_fluids, statuses, rule, verdicts, guard   # noqa: F401

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CHECK = os.path.join(ROOT, ".lake", "build", "bin", "systems-check")


@pytest.fixture(scope="session")
def check():
    subprocess.run(["lake", "build", "systems-check"], cwd=ROOT, check=True, capture_output=True)

    def go(lines, layout, frame, extra=None):
        systems = {"format": "fsae-car-systems", "formatVersion": 1, "lines": lines, **(extra or {})}
        paths = []
        try:
            for obj in (systems, layout, frame):
                with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
                    json.dump(obj, f)
                    paths.append(f.name)
            p = subprocess.run([CHECK, paths[0], "--layout", paths[1], "--frame", paths[2], "--json"],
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
    code, obj, err = check([ln], car(layout), frame, {"brakes": {}})
    assert obj is not None and "brakes" in err
    for bad in (dict(ln, path=[[0, 0, 0]]), dict(ln, idMm=11), dict(ln, construction="rubber"), dict(ln, colour="red")):
        code, obj, err = check([bad], car(layout), frame)
        assert code == 3 and obj is None
    code, obj, err = check([ln, ln], car(layout), frame)
    assert code == 3 and "more than once" in err
