"""systems-check: tilt test (V.1.3.1, IN.11.2.2), welded plate outline (F.8.2.2.a), tank protection (F.9.2), vision (V.2.2).

A rigid car's limits are worked out here with trigonometry. For a car on springs and tyres, `tilt_solver.py` finds the tilt at which it
falls by solving its balance, and must agree with every yes and every no; and there must be a yes or a no unless it falls within 0.1° of 60°.
"""

import copy
import math
import random
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor

import pytest

import tilt_solver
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


def susp(lay, droop=30, corners=POS, bump=0):
    """`droop`, `bump`: one number, or one for each axle."""
    z = {p: lay["wheels"][p]["center"][2] for p in POS}
    at = lambda v, p: v["FR".index(p[0])] if isinstance(v, tuple) else v
    return {"format": "fsae-suspension", "formatVersion": 1, "drive": "RWD", "corners": {
        p: {"wheelZStatic": z[p], "wheelZFullBump": z[p] + at(bump, p), "wheelZFullDroop": z[p] - at(droop, p)} for p in corners}}


def stiffness(kt=1e7, kl=1e7, kw=(1e7, 1e7), rc=((0, 0), (0, 0)), unsprung=10, axle_kg=(150, 150), motion_ratio=1, kb=(0, 0), shift=(0, 0)):
    """Tyres and springs, rigid unless given."""
    return {"tyres": {"verticalStiffnessNPerMm": kt, "lateralStiffnessNPerMm": kl,
                      **({"loadShiftMinMm": shift[0], "loadShiftMaxMm": shift[1]} if shift else {})},
            "suspension": {"springs": [
                {"axle": a, "springRateNPerMm": k / motion_ratio ** 2, "preloadMm": 0, "motionRatio": motion_ratio, "antiRollNPerMm": b,
                 "axleMassWithDriverKg": m, "unsprungPerCornerKg": unsprung, "rollCentreMinMm": r[0], "rollCentreMaxMm": r[1]}
                for a, k, r, m, b in zip(("front", "rear"), kw, rc, axle_kg, kb)]}}


def masses(cg, **kw):
    """Two items whose centre is `cg`: 100 kg and 200 kg."""
    x, y, z = cg
    b = {"driverAboard": "95th", "fuelFull": True, "items": [
        {"name": "car", "kg": 200, "at": [x + 10, y - 5, z - 20]}, {"name": "driver", "kg": 100, "at": [x - 20, y + 10, z + 40]}], **kw}
    return {"massProperties": {k: v for k, v in b.items() if v is not None}}


@pytest.fixture(scope="session")
def tilt(check, frame):
    def go(lay, cg, droop=30, corners=POS, bump=0, stiff=None, **kw):
        code, obj, err = check([], lay, frame, {**(stiffness() if stiff is None else stiff), **masses(cg, **kw)},
                               susp(lay, droop, corners, bump) if corners else None)
        assert obj is not None, err
        a, b = (result(obj, r) for r in TILT)
        assert a == b
        assert a[0] == ("fail" if a[1] == "no" else "needs_evidence")
        return a[1], a[2]
    return go


def limit(half):
    """The CG height at which a rigid car is on the line at 60°."""
    return half / R3


def test_a_rigid_car(tilt, layout):
    lay = car(layout)
    x = middle(lay)
    for h, want in ((limit(600) - 0.05, "yes"), (limit(600) + 0.05, "no"), (200, "yes"), (600, "no")):
        got, detail = tilt(lay, (x, 0, h), droop=0)
        assert got == want, (h, detail)
        assert "300.000 kg" in detail


def test_each_direction_is_tried(tilt, layout):
    lay = car(layout)
    x = middle(lay)
    h = limit(580)
    for y, want in ((19.9, "yes"), (-19.9, "yes"), (20.1, "no"), (-20.1, "no")):
        assert tilt(lay, (x, y, h), droop=0)[0] == want, y


def test_unequal_tracks(tilt, layout):
    """The line runs from one contact centre to the other: at a quarter of the wheelbase from the front it is a quarter of the way."""
    lay = car(layout, 1240, 1200)
    f, r = (lay["wheels"][p]["center"][0] for p in ("FL", "RL"))
    x = f + (r - f) / 4
    assert tilt(lay, (x, 0, limit(615) - 0.05), droop=0)[0] == "yes"
    assert tilt(lay, (x, 0, limit(615) + 0.05), droop=0)[0] == "no"


def test_load_shift(tilt, layout):
    """The load can move from the middle of the tyre to its edge; a yes holds for the least shift given and a no for the greatest."""
    lay = car(layout)
    x, edge = middle(lay), max(lay["wheels"][p]["width"] for p in POS) / 2
    for shift, lo, hi in (((20, 20), 20, 20), ((5, 20), 5, 20), (None, 0, edge)):
        for at, want in ((limit(600 + lo) - 0.05, "yes"), (limit(600 + hi) + 0.05, "no"), *(
                [(limit(600 + lo) + 0.1, "unknown"), (limit(600 + hi) - 0.1, "unknown")] if lo < hi else [])):
            assert tilt(lay, (x, 0, at), droop=0, stiff=stiffness(shift=shift))[0] == want, (shift, at)


def test_missing_data(tilt, layout):
    lay = car(layout)
    x = middle(lay)
    low, high = (x, 0, 200), (x, 0, 500)
    assert tilt(lay, low, corners=())[0] == "unknown"
    assert tilt(lay, low, corners=("FL", "FR", "RL"))[0] == "unknown"
    assert tilt(lay, high, corners=())[0] == "no"             # past the tyres' edges whatever the springs
    for kw in ({"driverAboard": None}, {"driverAboard": "50th"}, {"fuelFull": False}, {"fuelFull": None}, {"items": []}):
        for cg in (low, high):
            assert tilt(lay, cg, **kw)[0] == "unknown", kw
    assert tilt(lay, (x + 5000, 0, 200))[0] == "unknown"      # the CG is not between the axles


def test_missing_stiffness(tilt, layout):
    """Without any one of the values there is no yes, and a car whose weight passes outside the tyres still fails."""
    lay = car(layout)
    x = middle(lay)
    edge = limit(600 + max(lay["wheels"][p]["width"] for p in POS) / 2)
    assert tilt(lay, (x, 0, 200))[0] == "yes"
    for section, key in (("tyres", "verticalStiffnessNPerMm"), ("tyres", "lateralStiffnessNPerMm"),
                         ("springs", "rollCentreMinMm"), ("springs", "rollCentreMaxMm"), ("springs", "antiRollNPerMm")):
        s = stiffness(shift=None)
        (s["tyres"] if section == "tyres" else s["suspension"]["springs"][1]).pop(key)
        for h, want in ((200, "unknown"), (edge - 0.05, "unknown"), (edge + 0.05, "no")):
            assert tilt(lay, (x, 0, h), stiff=s)[0] == want, (key, h)
    s = stiffness()
    del s["suspension"]["springs"][0]
    assert tilt(lay, (x, 0, 200), stiff=s)[0] == "unknown"


def test_bad_stiffness(check, layout, frame):
    one = stiffness(shift=None)
    one["tyres"]["loadShiftMaxMm"] = 5
    for s in (stiffness(kt=0), stiffness(kl=-1), stiffness(rc=((50, 40), (0, 0))), stiffness(kb=(-1, 0)), stiffness(shift=(6, 5)), one):
        code, obj, err = check([], car(layout), frame, s)
        assert code == 3 and err


def test_tyre_side_give(tilt, layout):
    """Rigid but for the tyres' sideways give: the car moves by sin 60° of each axle's half of the weight, over 100 N/mm."""
    lay = car(layout)
    x, at = middle(lay), limit(600 - math.sin(math.pi / 3) * 300 * 9.81 / 2 / 100)
    assert tilt(lay, (x, 0, at - 0.05), droop=0, stiff=stiffness(kl=100))[0] == "yes"
    assert tilt(lay, (x, 0, at + 0.05), droop=0, stiff=stiffness(kl=100))[0] == "no"


def test_roll_centre_range(tilt, layout):
    """A yes holds for every pair of roll centres in the ranges, and so does a no. The worst pair is one low and one high."""
    lay = car(layout)
    x = middle(lay)
    say = lambda h, f, r: tilt(lay, (x, 0, h), bump=30, stiff=stiffness(150, 120, (30, 30), (f, r)))[0]
    def edge(ends):
        lo, hi = 314.0, 324.0
        while hi - lo > 0.4:
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if say(mid, *((q, q) for q in ends)) == "yes" else (lo, mid)
        return lo
    with ThreadPoolExecutor(4) as pool:
        at = dict(zip(ends := [(0, 0), (40, 40), (0, 40), (40, 0)], pool.map(edge, ends)))
    a, b = min(at.values()), max(at.values())
    assert a < b == at[0, 0]
    assert [say(h, (0, 40), (0, 40)) for h in (a - 1, (a + b) / 2, b + 1)] == ["yes", "unknown", "no"]


def falls_at(a):
    """The tilt at which this car falls. Its two sides are alike, so it falls first to the side the CG is nearer to."""
    front, y, h, axles, kt, kl, shift = a
    return tilt_solver.Car(300, front, abs(y), h, axles, kt, kl, shift).tips_at()[0]


def test_solver_on_a_rigid_car():
    """The solver itself: a rigid car falls at arctan(half track / height)."""
    heights = (250, 300, 346, 400, 500)
    with ProcessPoolExecutor(5) as pool:
        falls = list(pool.map(falls_at, [(0.5, 0, h, [(1200, 0.05, 0.05, 300, 0, 10)] * 2, 3000, 20000, 0) for h in heights]))
    for h, a in zip(heights, falls):
        assert abs(a - math.degrees(math.atan(600 / h))) < 0.1, h


def test_against_the_solver(tilt, layout):
    """Random sprung cars, most with the CG near the edge: a yes stands past 60°, a no falls before, and only a car that falls within
    0.1° of 60° may be undetermined. Half of them have anti-roll bars, and half a load shift."""
    rng = random.Random(7)
    cars, asked = [], []
    for n in range(40):
        tf, tr = rng.uniform(1100, 1300), rng.uniform(1100, 1300)
        lay = car(layout, tf, tr)
        f, r = (lay["wheels"][p]["center"][0] for p in ("FL", "RL"))
        front, y = rng.uniform(0.4, 0.6), rng.uniform(-15, 15)
        half = front * tf / 2 + (1 - front) * tr / 2 - abs(y)
        h = half / R3 - rng.uniform(10, 60)
        kt, kl, kw = rng.uniform(80, 250), rng.uniform(60, 200), (rng.uniform(15, 60), rng.uniform(15, 60))
        kb = (rng.uniform(0, 60), rng.uniform(0, 60)) if n % 2 else (0, 0)
        shift = rng.uniform(0, 30) if n % 4 < 2 else 0
        rc = rng.uniform(-30, 80), rng.uniform(-30, 80)
        droop, bump = ((rng.uniform(20, 40), rng.uniform(20, 40)) for _ in range(2))
        asked.append((lay, (r + front * (f - r), y, h), droop, bump, stiffness(
            kt, kl, kw, tuple((q, q) for q in rc), 10, (300 * front, 300 * (1 - front)), kb=kb, shift=(shift, shift))))
        cars.append((front, y, h, [(t, *c, 10, b) for t, *c, b in zip((tf, tr), droop, bump, kw, rc, kb)], kt, kl, shift))
    with ThreadPoolExecutor(6) as pool:
        said = list(pool.map(lambda a: tilt(a[0], a[1], droop=a[2], bump=a[3], stiff=a[4]), asked))
    # the shortcut for missing springs: a car whose weight passes outside the load's place even if nothing gives does fall before 60°
    past = [(f, y, (f * a[0][0] / 2 + (1 - f) * a[1][0] / 2 - abs(y) + s) / R3 + 0.5, a, kt, kl, s) for f, y, _, a, kt, kl, s in cars[:12]]
    with ProcessPoolExecutor(6) as pool:
        falls = list(pool.map(falls_at, cars + past))
    assert max(falls[40:]) < 60
    for n, ((verdict, detail), at) in enumerate(zip(said, falls)):
        assert verdict != "yes" or at > 59.95, (n, at, detail)
        assert verdict != "no" or at < 60.05, (n, at, detail)
        assert verdict != "unknown" or abs(at - 60) < 0.1, (n, at, detail)
    seen = [v for v, _ in said]
    assert seen.count("yes") >= 10 and seen.count("no") >= 10, seen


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
