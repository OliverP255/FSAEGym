"""systems-check: tilt test (V.1.3.1, IN.11.2.2), welded plate outline (F.8.2.2.a), tank protection (F.9.2), vision (V.2.2).

The tilt's expected numbers are worked out here with trigonometry on the true rotation; the checker uses rational bounds,
which are up to 1 mm of CG height stricter.
"""

import copy
import math

import pytest

from test_layout_frame import frame, layout, panel, rule, PLATE, with_fluids   # noqa: F401
from test_systems import check, status                                         # noqa: F401

TILT = ("V.1.3.1", "IN.11.2.2")
POS = ("FL", "FR", "RL", "RR")
R3 = math.sqrt(3)


def result(obj, rid):
    r = rule(obj, rid)
    (f,) = [f for rr in r["readings"] for f in rr["findings"]]
    return r["status"], f["verdict"], f["detail"]


def car(layout, track_f=1200, track_r=1200):
    lay = copy.deepcopy(layout)
    for p in POS:
        w = lay["wheels"][p]
        w["center"][1] = (1 if p.endswith("L") else -1) * (track_f if p[0] == "F" else track_r) / 2
    return lay


def middle(lay):
    return (lay["wheels"]["FL"]["center"][0] + lay["wheels"]["RL"]["center"][0]) / 2


def susp(lay, droop=30, corners=POS):
    z = {p: lay["wheels"][p]["center"][2] for p in POS}
    return {"format": "fsae-suspension", "formatVersion": 1, "drive": "RWD", "corners": {
        p: {"wheelZStatic": z[p], "wheelZFullBump": z[p] + 30, "wheelZFullDroop": z[p] - droop} for p in corners}}


def masses(cg, **kw):
    """Two items whose centre is `cg`: 100 kg and 200 kg."""
    x, y, z = cg
    b = {"driverAboard": "95th", "fuelFull": True, "items": [
        {"name": "car", "kg": 200, "at": [x + 10, y - 5, z - 20]}, {"name": "driver", "kg": 100, "at": [x - 20, y + 10, z + 40]}], **kw}
    return {"massProperties": {k: v for k, v in b.items() if v is not None}}


def margin(half, h, droop, track):
    """Distance inside the downhill line at 60°, with the body turned about that line until the uphill side is lifted by `droop`."""
    s = droop / track
    c = math.sqrt(1 - s * s)
    return (half * c - h * s) - R3 * (h * c + half * s)


@pytest.fixture(scope="session")
def tilt(check, frame):
    def go(lay, cg, droop=30, corners=POS, **kw):
        code, obj, err = check([], lay, frame, masses(cg, **kw), susp(lay, droop, corners) if corners else None)
        assert obj is not None, err
        a, b = (result(obj, r) for r in TILT)
        assert a == b
        assert a[0] == ("fail" if a[1] == "no" else "needs_evidence")
        return a[1], a[2]
    return go


def height_for(half, droop, track):
    """The CG height at which the leaned car is on the line."""
    lo, hi = 0.0, 1000.0
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if margin(half, mid, droop, track) > 0 else (lo, mid)
    return lo


def test_the_three_verdicts(tilt, layout):
    """Stands with the lean included: yes. Stands only as a rigid body: undetermined. Rolls as a rigid body: fail."""
    lay = car(layout)
    x = middle(lay)
    rigid, lean = 600 / R3, height_for(600, 30, 1200)
    assert lean < rigid - 15
    for h, want in ((lean - 0.5, "yes"), (lean + 0.5, "unknown"), (rigid - 0.01, "unknown"), (rigid + 0.01, "no")):
        got, detail = tilt(lay, (x, 0, h))
        assert got == want, (h, detail)
        assert "300.000 kg" in detail


def test_each_direction_is_tried(tilt, layout):
    lay = car(layout)
    x = middle(lay)
    h = 580 / R3 - 0.01
    assert tilt(lay, (x, 0, h), droop=0)[0] == "yes"
    for y in (19.9, -19.9):
        assert tilt(lay, (x, y, h), droop=0)[0] == "yes"
    for y in (20.1, -20.1):                                   # 20.1 mm nearer one side
        assert tilt(lay, (x, y, h), droop=0)[0] == "no"


def test_unequal_tracks(tilt, layout):
    """The line runs from one contact centre to the other: at a quarter of the wheelbase from the front it is a quarter of the way."""
    lay = car(layout, 1240, 1200)
    f, r = (lay["wheels"][p]["center"][0] for p in ("FL", "RL"))
    x, half = f + (r - f) / 4, 615
    assert tilt(lay, (x, 0, half / R3 - 0.01), droop=0)[0] == "yes"
    assert tilt(lay, (x, 0, half / R3 + 0.01), droop=0)[0] == "no"


def test_the_larger_lean_of_the_two_axles_counts(tilt, layout, check, frame):
    lay = car(layout)
    s = susp(lay, 30)
    for p in ("RL", "RR"):
        s["corners"][p]["wheelZFullDroop"] -= 20
    x = middle(lay)
    for h, want in ((height_for(600, 50, 1200) - 1, "yes"), (height_for(600, 50, 1200) + 0.5, "unknown")):
        code, obj, err = check([], lay, frame, masses((x, 0, h)), s)
        assert result(obj, "V.1.3.1")[1] == want, err


def test_missing_data(tilt, layout):
    lay = car(layout)
    x = middle(lay)
    low, high = (x, 0, 200), (x, 0, 500)
    assert tilt(lay, low, corners=())[0] == "unknown"
    assert tilt(lay, low, corners=("FL", "FR", "RL"))[0] == "unknown"
    assert tilt(lay, high, corners=())[0] == "no"             # rolls whatever the droop
    for kw in ({"driverAboard": None}, {"driverAboard": "50th"}, {"fuelFull": False}, {"fuelFull": None}, {"items": []}):
        for cg in (low, high):
            assert tilt(lay, cg, **kw)[0] == "unknown", kw
    assert tilt(lay, (x + 5000, 0, 200))[0] == "unknown"      # the CG is not between the axles


def test_no_mass_section(status):
    for r in TILT:
        assert status(r) == "needs_evidence"


def test_item_keys(check, layout, frame):
    for item in ({"name": "a", "kg": 0, "at": [0, 0, 0]}, {"name": "a", "kg": 1}, {"name": "a", "kg": 1, "at": [0, 0, 0], "mass": 2}):
        code, obj, err = check([], car(layout), frame, {"massProperties": {"items": [item]}})
        assert code == 3 and "massProperties" in err


# The reference bulkhead's tube centrelines: y -150..150, z 100..450 (the plate reaches one tube radius past them)
@pytest.mark.parametrize("change, want", [
    ({}, "yes"),
    ({"min": [1512.7, -150, 100], "max": [1514.2, 150, 450]}, "yes"),
    ({"min": [1512.7, -149.9, 100]}, "no"),
    ({"min": [1512.7, -150, 100.1]}, "no"),
    ({"max": [1514.2, 149.9, 450]}, "no"),
    ({"max": [1514.2, 150, 449.9]}, "no"),
])
def test_welded_plate_outline(check, layout, frame, change, want):
    lay = copy.deepcopy(layout)
    lay["boxes"][PLATE].update(change)
    code, obj, err = check([], lay, frame, {"attenuator": {"plateAttachment": "welded"}})
    assert result(obj, "F.8.2.2.a")[1] == want, err
    for section in ({"attenuator": {"plateAttachment": "bolted"}}, {}):
        code, obj, err = check([], lay, frame, section)
        assert result(obj, "F.8.2.2.a")[1] == "unknown"


@pytest.mark.parametrize("lo, hi, want", [
    ([40, -170, 120], [150, 170, 300], "yes"),
    ([40, -170, 120], [150, 170, 520], "unknown"),            # above the upper side impact tubes
    ([5, -170, 120], [150, 170, 300], "unknown"),             # beside the Main Hoop's tubes
    ([-200, -170, 120], [-100, 170, 300], "unknown"),         # behind the hoop, with structure behind it
    ([-3000, -170, 120], [-2900, 170, 300], "no"),            # behind the whole frame
    ([40, -170, 120], [150, 900, 300], "no"),                 # outboard of the whole frame, left
    ([40, -900, 120], [150, 170, 300], "no"),
])
def test_fuel_tank_protection(check, layout, frame, lo, hi, want):
    lay = with_fluids(layout, tank=(lo, hi))
    lay["boxes"]["fuel tank"]["fuelComponent"] = "tank"
    code, obj, err = check([], lay, frame)
    assert obj is not None, err
    st, v, detail = result(obj, "F.9.2")
    assert v == want, detail
    assert st == ("fail" if want == "no" else "needs_evidence")


def test_visibility_needs_evidence(status):
    assert [status(r) for r in ("V.2.2.a", "V.2.2.b", "V.2.2.c")] == ["needs_evidence"] * 3
