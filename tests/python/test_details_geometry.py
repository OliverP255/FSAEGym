"""The detail rules that Lean works out from shapes, against separate calculations: the cockpit templates (T.1.1, T.1.2) by brute force on a
grid, ground clearance (V.1.4.1), the steering wheel's rim (V.3.3.4), and where the hoop braces meet the hoops (F.5.9.4, F.6.3.4)."""

import copy
import math
import random
import re
from concurrent.futures import ThreadPoolExecutor

import pytest

from details_cars import CARS
from details_rest import COCKPIT, thing
from test_details import cars, statuses, with_section  # noqa: F401
from test_layout_frame import frame, layout  # noqa: F401

def detail(result, rule):
    return " ".join(f["detail"] for r in result[1]["rules"] if r["id"] == rule for reading in r["readings"] for f in reading["findings"])


# the templates, as the rulebook's figures give them: half width of T.1.1's at a distance behind its front edge, half height of T.1.2's at a distance from its centre

def half_width(s):
    return 200 + 75 * s / 500 if s <= 500 else 275 - 100 * (s - 500) / 100


def half_height(y):
    return 175 if y <= 125 else 300 - y


STEP = 12.5      # between places across; every edge of the boxes below falls on this grid


def t11_shadow(o, x):
    """With its front edge at x some point of the template is over the box. The edges fall on the grid, so sampling between is enough."""
    return any(half_width(s) > o["innerMm"] and o["rearMm"] < x - s < o["frontMm"] for s in (6.25 + 12.5 * k for k in range(48)))


def t12_shadow(o, h):
    return any(o["innerMm"] < y < o["outerMm"] and o["bottomMm"] < h + half_height(y) and h - half_height(y) < o["topMm"] for y in (26 + 2 * k for k in range(75)))


def brute(obstacles, shadow, along, levels, across, entry, outside):
    """Walk the levels in order; at each the template may slide across in steps. True if it gets to the last. `outside(level, a)`: not in the cockpit."""
    half = [across[0] + STEP / 2 * k for k in range(2 * len(across) - 1)]
    shadows = [(along(o), {a for a in half if shadow(o, a)}) for o in obstacles]

    def free(level, a):
        return not outside(level, a) and not any(lo < level < hi and a in sh for (lo, hi), sh in shadows)
    reached = set()
    for n, level in enumerate(levels):
        if n:
            reached = {a for a in reached if free((levels[n - 1] + level) / 2, a) and free(level, a)}
        reached |= {a for a in across if entry(level, a) and free(level, a)}
        todo = list(reached)
        while todo:
            a = todo.pop()
            for b in (a - STEP, a + STEP):
                if b not in reached and across[0] <= b <= across[-1] and free(level, b) and free(level, (a + b) / 2):
                    reached.add(b)
                    todo.append(b)
    return bool(reached)


SEAT = thing("seat", (0, 7), (0, 25), (0, 25))      # must be listed, and is out of both templates' way
FAR = [thing("structure", (-3000, -2975), (300, 400), (0, 25)), thing("firewall", (-3000, -2975), (300, 400), (0, 25)), SEAT]


def box(r, x, z, inner, kind="bodywork"):
    a, b = sorted(r.sample(x, 2))
    c, d = sorted(r.sample(z, 2))
    y = r.choice(inner)
    return thing(kind, (a, b), (y, y + 100), (c, d))


# the test frame: Main Hoop at x = 0, Front Hoop at x = 1000 with its top tube's centre at z = 720, lowest tubes at z = 100
def hoop_radius(cars):
    return next(m["section"]["od"] for m in cars.frame["members"] if m["role"] == "frontHoop") / 2


def test_the_cockpit_opening_template(cars):  # noqa: F811
    r = random.Random(1)
    under = 720 - hoop_radius(cars)
    blocked = [thing("structure", (0, 1500), (0, 300), (0, 2000)), thing("firewall", (0, 5), (0, 300), (0, 2000))]
    needed = float(re.findall(r"and ([\d.]+)", detail(cars({"cockpitObstacles": blocked}), "T.1.1.1"))[-1])
    low = math.floor(needed / 25) * 25
    cases = []
    for _ in range(90):
        wall = thing("structure", (r.choice([600, 625, 700, 800, 900]), 1500), (0, 300), (0, low + 400))
        cases.append(FAR + [wall] + [box(r, range(0, 825, 25), range(low, low + 425, 25), [100, 200, 237.5, 275]) for _ in range(r.randint(0, 3))])
    top = max(low + 400, 737.5) + 12.5
    levels = [z for z in (top - 12.5 * k for k in range(60)) if z > needed] + [needed]
    across = [STEP * k for k in range(0, 140)]

    def go(c):
        return statuses(cars({"cockpitObstacles": c}))["T.1.1.1"] == "pass"
    with ThreadPoolExecutor(6) as pool:
        found = list(pool.map(go, cases))
    expected = [brute(c, t11_shadow, lambda o: (o["bottomMm"], o["topMm"]), levels, across, lambda z, a: z == top,
                      lambda z, a: a < 600 or a > 880 + under or (z > under and a > 280 + under)) for c in cases]
    assert found == expected
    assert 15 < sum(found) < 75


def test_the_cockpit_internal_template(cars):  # noqa: F811
    r = random.Random(2)
    radius = hoop_radius(cars)
    floor = thing("floor", (-1400, 2100), (0, 300), (0, 25))
    cases = [FAR + [floor] + [box(r, range(0, 1400, 70), range(25, 1000, 25), [0, 100, 125, 150, 175]) for _ in range(r.randint(1, 5))] for _ in range(90)]
    column = 420
    levels = [3.5 * k for k in range(361)]      # boxes' ends are multiples of 7 and the template is 7 thick
    across = [STEP * k for k in range(0, 110)]

    def go(c):
        return statuses(cars({"cockpitObstacles": c, "cockpitTest": dict(steeringColumnRearMm=column, rearmostPedalFaceMm=1360, pedalsFromForwardmostMm=0)}))["T.1.2.1"] == "pass"
    with ThreadPoolExecutor(6) as pool:
        found = list(pool.map(go, cases))
    expected = [brute(c, t12_shadow, lambda o: (o["rearMm"], o["frontMm"] + 7), levels, across, lambda x, h: x <= column and h == across[-1],
                      lambda x, h: h - 175 < 100 - radius or (1000 - radius < x < 1007 + radius and h + 175 > 720 - radius)) for c in cases]
    assert found == expected
    assert 15 < sum(found) < 75


def test_the_cockpit_of_the_test_car_is_at_its_limit(cars):  # noqa: F811
    """Every obstacle that touches a template fails it when it is 1 mm further in; what may come out does not."""
    def go(i=None, **change):
        o = copy.deepcopy(COCKPIT)
        if i is not None:
            o[i].update(change)
        s = statuses(cars(with_section("plain", cockpitObstacles=o)))
        return s["T.1.1.1"], s["T.1.2.1"]
    kinds = [o["kind"] for o in COCKPIT]
    assert go() == ("pass", "pass")
    assert go(0, innerMm=274)[0] == go(3, frontMm=301)[0] == go(1, rearMm=899)[0] == "fail"
    assert go(2, innerMm=174)[1] == go(kinds.index("floor"), topMm=91)[1] == go(kinds.index("bodywork"), bottomMm=439)[1] == "fail"
    assert go(kinds.index("padding"), comesOutByHandFromTheSeat=False) == ("pass", "pass")     # above the template's way
    assert go(kinds.index("padding"), kind="cable")[0] == "fail"
    assert go(kinds.index("shifter"), comesOutWithSteeringWheel=False)[0] == "fail"
    assert go(kinds.index("steeringColumn"), outerMm=26)[1] == "fail"
    assert go(kinds.index("steeringColumn"), kind="hose")[0] == "fail"
    assert go(kinds.index("seat"), topMm=900)[0] == "pass"


def test_ground_clearance_in_a_load_case(cars):  # noqa: F811
    """V.1.4.1: every corner of every box, and every end of every tube, taken down by the case's drops. The bends of the test frame are high up."""
    f, lay = cars.frame, cars.layout
    nodes = {n["id"]: n for n in f["nodes"]}
    points = [(x, y, b["min"][2]) for b in lay["boxes"].values() for x in (b["min"][0], b["max"][0]) for y in (b["min"][1], b["max"][1])]
    wheels = {w["position"]: w["center"] for w in f["wheels"]}
    front, rear = wheels["FL"]["x"], wheels["RL"]["x"]
    track = max(abs(w["y"]) for w in wheels.values())
    ground = min(w["center"]["z"] - w["radius"] for w in f["wheels"])

    def least(a, b, roll, flex):
        def at(x, y, z):
            return z - ground - (b + (a - b) * (x - rear) / (front - rear)) - roll * abs(y) / track - flex
        tubes = [(at(*(nodes[n][k] for k in "xyz")), m) for m in f["members"] for s in m["segments"] for n in (s["from"], s["to"])]
        return min(min(at(*p) for p in points), min(z - m["section"]["od"] / 2 for z, m in tubes))
    for a, b, roll, flex in ((15, -10, 0, 0), (-10, 30, 0, 2), (0, 0, 40, 0), (20, 20, 5, 1), (40, -20, 20, 3)):
        want = least(a, b, roll, 0) - flex
        for change, status in ((-0.3, "pass"), (0.1, "fail")):   # a tube's surface is taken up to 0.3 mm low
            case = dict(frontAxleDropMm=a, rearAxleDropMm=b, rollDropMm=roll, flexMm=round(flex + want + change, 6))
            cases = copy.deepcopy(CARS["plain"]["groundCases"])
            cases[0].update(case)
            s = statuses(cars(with_section("plain", groundCases=cases)))
            assert (s["V.1.4.1"], s["T.7.4"]) == (status, status), (case, want)


def rim(points):
    return [dict(xMm=x, yMm=y) for x, y in points]


def ellipse(a, b, n=24):
    return [(round(a * math.cos(2 * math.pi * k / n), 3), round(b * math.sin(2 * math.pi * k / n), 3)) for k in range(n)]


def test_the_templates_may_not_go_round_the_car(cars):  # noqa: F811
    """With the cockpit filled up there is no way, though there is nothing above, below or ahead of the car."""
    full = [thing("structure", (0, 1000), (0, 300), (60, 800)), SEAT, thing("firewall", (0, 25), (0, 300), (60, 800))]
    for outside in ([], [thing("bodywork", (-500, 2000), (0, 300), (900, 950))]):
        s = statuses(cars({"cockpitObstacles": full + outside, "cockpitTest": dict(steeringColumnRearMm=700, rearmostPedalFaceMm=1400, pedalsFromForwardmostMm=0)}))
        assert s["T.1.1.1"] == s["T.1.2.1"] == "fail"


@pytest.mark.parametrize("points,status", [
    (ellipse(130, 130), "pass"), (ellipse(150, 91), "pass"), (ellipse(150, 89), "fail"), (ellipse(89, 150), "fail"),
    (ellipse(130, 130)[::-1], "fail"),                                                     # clockwise: every turn is the wrong way
    ([(x, y if y > -100 else -100) for x, y in ellipse(130, 130)], "pass"),                  # a flat bottom
    (ellipse(130, 130)[:6] + [(0, 110)] + ellipse(130, 130)[7:], "fail"),                    # a dent
    ([(130, 0), (130, 130), (0, 130), (-130, 130), (-130, 0), (-130, -130), (0, -130), (130, -130)], "fail"),   # a square
    (ellipse(130, 130, 7), "fail"),                                                        # too few points
])
def test_the_rim(cars, points, status):  # noqa: F811
    assert statuses(cars(with_section("plain", steeringWheelRim=rim(points))))["V.3.3.4"] == status


@pytest.mark.parametrize("nodes,rule,lower_end,bad", [(("N8", "N13"), "F.5.9.4.should", 1050, "warning"), (("N23", "N24"), "F.6.3.4", 640, "fail")])
def test_hoop_braces_near_the_top(cars, nodes, rule, lower_end, bad):  # noqa: F811
    """A brace may meet the hoop one brace diameter (25.4 mm) below the lower end of its topmost bend."""
    for z, status in ((lower_end - 25.4, "pass"), (lower_end - 25.5, bad)):
        f = copy.deepcopy(cars.frame)
        for n in f["nodes"]:
            if n["id"] == nodes[0]:
                n["z"] = z       # one brace too low is enough
        assert statuses(cars({}, frame=f))[rule] == status


@pytest.mark.parametrize("protector,breaches", [
    ("steelTube", dict(diagonal="partWay", diagonalEndsN=29999, odMm=20, wallMm=1.1, inertiaMm4=8000, areaMm2=113)),
    ("equivalent", dict(diagonal="none", diagonalEndsN=29999, protector="none", bendingStiffnessNmm2=1e9, tensionYieldN=34000, tensionUltimateN=41000))])
def test_a_big_bulkhead_rests_on_its_brace(cars, protector, breaches):  # noqa: F811
    """F.8.4.3 a, with the plate bent too far for b: every fact of the brace then counts."""
    outline = next(c["bulkheadOutline"] for c in CARS.values() if c["bulkheadOutline"].get("protector") == protector)
    attenuator = dict(CARS["plain"]["impactAttenuator"], platePermanentDeflectionMm=25.1)

    def go(o):
        return statuses(cars(with_section("plain", bulkheadOutline=o, impactAttenuator=attenuator)))["F.8.4.3"]
    assert go(outline) == "pass"
    for k, v in breaches.items():
        assert go(dict(outline, **{k: v})) == "fail", k
    for k in outline.keys() - {"widthMm", "heightMm"}:
        assert go({n: x for n, x in outline.items() if n != k}) == "undetermined", k


def test_the_other_ways_all_closed(cars):  # noqa: F811
    """Rules that fail only when more than one field is wrong."""
    def go(rule, **sections):
        return statuses(cars(with_section("plain", **sections)))[rule]
    big = dict(widthMm=401, heightMm=350, diagonal="none")
    attenuator = dict(CARS["plain"]["impactAttenuator"], platePermanentDeflectionMm=25.1)
    assert go("F.8.4.3", bulkheadOutline=big, impactAttenuator=attenuator) == "fail"
    assert go("F.8.4.3", bulkheadOutline=big, impactAttenuator=dict(attenuator, platePermanentDeflectionMm=25)) == "pass"
    assert go("F.8.4.3", impactAttenuator=dict(attenuator, type="standardHoneycomb"), bulkheadOutline=dict(big, widthMm=400)) == "fail"
    wet = dict(CARS["plain"]["batteries"][1], cell="wet", place="driverCompartment", container="none")
    assert go("T.9.2.4", batteries=[wet]) == "fail"
