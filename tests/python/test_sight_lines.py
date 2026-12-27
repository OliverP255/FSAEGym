"""systems-check T.1.8.2: lines of sight in any direction, against a separate calculation here.

The firewall is one thin upright panel, so a straight segment from the driver to a part behind it crosses the panel's plane
once, and the farthest crossings come from corners. The oracle below finds how far they reach; the panel is then made half a
millimetre larger or smaller. x is forward: the driver is ahead of x = -60, the parts behind x = -61.
"""

import copy
import itertools
import re

import pytest

from test_layout_frame import frame, layout, panel, rule   # noqa: F401
from test_systems import check, line                       # noqa: F401

RID = "T.1.8.2"


def driver_boxes(lay):
    """The driver region as docs/car-systems.md states it."""
    hx, hz = lay["driver95"]["hips"]
    sx, sz = lay["driver95"]["shoulder"]
    cx, cz = lay["driver95"]["head"]
    boxes = lay["boxes"].values()
    floor = min([hz - 100] + [b["max"][2] for b in boxes if b.get("role") == "floorCloseout"])
    wheel = max([hx + 100] + [b["min"][0] for b in boxes if b.get("role") == "steeringColumn"])
    feet = max([hx + 100] + [b["max"][0] for b in boxes if b.get("role") == "pedalBox"])
    knee, chin = (hx + feet) / 2, cz - 150
    out = []
    for i in range(4):
        (x0, z0), (x1, z1) = [(hx + (sx - hx) * t, hz + (sz - hz) * t) for t in (i / 4, (i + 1) / 4)]
        out.append(((min(x0, x1) - 100, -250, min(z0, z1) - 100), (max(x0, x1) + 100, 250, max(z0, z1) + 100)))
    out += [((sx, -250, hz + 100), (wheel, 250, sz + 100)),
            ((min(cx, sx) - 100, -100, sz), (max(cx, sx) + 100, 100, chin)),
            ((cx - 112, -112, chin), (cx + 112, 112, chin + 50)), ((cx - 142, -142, chin + 50), (cx + 142, 142, chin + 100)),
            ((hx, -200, hz - 100), (knee, 200, hz + 250)), ((knee, -200, floor), (feet, 200, hz + 250))]
    return [b for b in out if all(lo <= hi for lo, hi in zip(*b))]


def corners(b):
    return itertools.product(*zip(*b))


def reach(lay, part, x):
    """The box in y and z that every segment from the driver to the part crosses at this x."""
    at = []
    for d in driver_boxes(lay):
        for p in corners(d):
            for q in corners(part):
                t = (p[0] - x) / (p[0] - q[0])
                at.append(tuple(p[k] + t * (q[k] - p[k]) for k in (1, 2)))
    return [f(a[k] for a in at) for k in (0, 1) for f in (min, max)]


def bare(layout, **boxes):
    """The reference layout without its fuel tank, plus these boxes."""
    lay = copy.deepcopy(layout)
    lay["boxes"].pop("fuel tank")
    lay["boxes"].update(boxes)
    return lay


def box(lo, hi, role, **kw):
    return {"min": list(lo), "max": list(hi), "role": role, **kw}


def wall(y0, y1, z0, z1, x=-60):
    return box((x - 1, y0, z0), (x, y1, z1), "firewall")


def sight(check, lay, frame, *lines, **sections):
    code, obj, err = check(list(lines), lay, frame, sections)
    assert obj is not None, err
    r = rule(obj, RID)
    rows = [f for rr in r["readings"] for f in rr["findings"]]
    got = {f["verdict"] for f in rows}
    v = "no" if "no" in got else "unknown" if "unknown" in got else "yes"
    assert r["status"] == ("fail" if v == "no" else "needs_evidence")      # a yes covers only what is drawn
    return v, rows


PART = ((-300, -150, 150), (-100, 150, 400))
BIG = wall(-900, 900, 0, 1600)


def test_the_driver_is_ahead_of_the_wall(layout):
    assert min(b[0][0] for b in driver_boxes(bare(layout))) > -60


def ends(finding):
    m = re.search(r"from \((.*?)\) to \((.*?)\) meets no", finding["detail"])
    return [[float(v) for v in g.split(",")] for g in m.groups()]


def misses(p, q, b):
    """The segment misses the box."""
    lo, hi = 0.0, 1.0
    for k in range(3):
        d = q[k] - p[k]
        if d == 0:
            if not b["min"][k] <= p[k] <= b["max"][k]:
                return True
            continue
        s = sorted(((b["min"][k] - p[k]) / d, (b["max"][k] - p[k]) / d))
        lo, hi = max(lo, s[0]), min(hi, s[1])
    return lo > hi


@pytest.mark.parametrize("edge", range(4))
def test_each_edge_of_the_firewall(check, layout, frame, edge):
    """Left, right, bottom and top: 0.5 mm past the farthest line of sight hides the part, 0.5 mm short of it does not."""
    lay = bare(layout, engine=box(*PART, "engine"))
    far = [reach(lay, PART, x) for x in (-60, -61)]
    limit = [(min if k % 2 == 0 else max)(f[k] for f in far) for k in range(4)]
    out = [-0.5, 0.5, -0.5, 0.5]
    lay["boxes"]["firewall"] = wall(*[v + o for v, o in zip(limit, out)])
    status, rows = sight(check, lay, frame)
    assert status == "yes" and len(rows) == 1
    near = [min(f[k] for f in far) if k % 2 else max(f[k] for f in far) for k in range(4)]
    vals = [v + o for v, o in zip(limit, out)]
    vals[edge] = near[edge] - out[edge]
    lay["boxes"]["firewall"] = w = wall(*vals)
    status, rows = sight(check, lay, frame)
    assert status == "no"
    seen = [ends(r) for r in rows if r["verdict"] == "no"]
    assert seen
    for p, q in seen:                                  # both ends are where they should be, and nothing is between them
        assert any(all(lo - 1e-3 <= v <= hi + 1e-3 for v, lo, hi in zip(p, *b)) for b in driver_boxes(lay))
        assert all(lo - 1e-3 <= v <= hi + 1e-3 for v, lo, hi in zip(q, *PART))
        assert misses(p, q, w)


def test_a_floor_closeout_blocks_and_other_boxes_do_not(check, layout, frame):
    """A tank under the floor, ahead of the firewall."""
    tank = box((300, -50, -100), (400, 50, 0), "fuelSystem")
    for role, want in (("floorCloseout", "yes"), ("firewall", "yes"), ("bodywork", "no"), ("other", "no")):
        under = {**panel(lo=(-900, -900, 73.8), hi=(2500, 900, 75)), "role": role}
        lay = bare(layout, tank=tank, under=under, firewall=BIG)
        assert sight(check, lay, frame)[0] == want, role


def test_two_panels_with_and_without_a_gap(check, layout, frame):
    lay = bare(layout, engine=box(*PART, "engine"), left=wall(-900, 0, 0, 1600), right=wall(0, 900, 0, 1600))
    assert sight(check, lay, frame)[0] == "yes"
    lay["boxes"]["right"] = wall(5, 900, 0, 1600)
    assert sight(check, lay, frame)[0] in ("no", "unknown")


def test_a_wall_with_a_step(check, layout, frame):
    """The upper panel is 30 mm behind the lower one; a shelf joins them, and without it the driver sees through the step."""
    lay = bare(layout, engine=box(*PART, "engine"), low=wall(-900, 900, 0, 300), high=wall(-900, 900, 300, 1600, x=-90),
               shelf=box((-91, -900, 299), (-60, 900, 300), "firewall"))
    assert sight(check, lay, frame)[0] == "yes"
    del lay["boxes"]["shelf"]
    lay["boxes"]["high"] = wall(-900, 900, 320, 1600, x=-90)
    assert sight(check, lay, frame)[0] == "no"


@pytest.mark.parametrize("system, path, want", [
    ("fuelSupply", [(-100, -200, 200), (-400, 150, 500)], "yes"),
    ("fuelSupply", [(-100, -200, 200), (-55, -200, 200)], "no"),            # comes through the firewall
    ("coolant", [(-100, -200, 200), (50, -200, 200)], "no"),
    ("fuelVent", [(-100, 0, 1500), (-100, 0, 1800)], "no"),                 # above it
    ("brakeRear", [(-100, 0, 200), (50, 0, 200)], "unknown"),            # not a line T.1.8.1.a names
])
def test_lines(check, layout, frame, system, path, want):
    assert sight(check, bare(layout, firewall=BIG), frame, line(system, path))[0] == want


def test_catch_cans_and_batteries(check, layout, frame):
    ahead = ((100, -50, 200), (150, 50, 300))
    can = {"role": "catchCan", "material": "aluminum"}
    for system, want in (("coolant", "no"), ("engineOil", "no"), ("differential", "unknown")):
        lay = bare(layout, firewall=BIG, can={**box(*ahead, "catchCan"), **can, "system": system})
        assert sight(check, lay, frame)[0] == want, system
    for chemistry, want in (("lithium", "no"), ("leadAcid", "unknown"), (None, "unknown")):
        extra = {"electrical": {"battery": {"chemistry": chemistry}}} if chemistry else {}
        assert sight(check, bare(layout, firewall=BIG), frame, **extra)[0] == want, chemistry


def test_nothing_to_go_by(check, layout, frame):
    lay = bare(layout, engine=box(*PART, "engine"))
    assert sight(check, lay, frame)[0] == "unknown"                      # no firewall
    lay["boxes"]["firewall"] = BIG
    del lay["driver95"]
    assert sight(check, lay, frame)[0] == "unknown"


def test_grommets_at_a_floor_closeout(check, layout, frame):
    """A grommet may name a floorCloseout box. Without one the crossing is undetermined there, a fail at a firewall."""
    path = [(400, 0, 200), (400, 0, 0)]
    for grommets, want in (([{"firewall": "under", "at": [400, 0, 74]}], "yes"), ([], "unknown"),
                           ([{"firewall": "firewall", "at": [400, 0, 74]}], "unknown")):
        lay = bare(layout, firewall=BIG, under=panel())
        code, obj, err = check([line("wiring", path, construction="sheathedCopperCable", fittings=None, grommets=grommets)], lay, frame)
        assert obj is not None, err
        r = rule(obj, "T.1.8.6.d")
        assert [f["verdict"] for rr in r["readings"] for f in rr["findings"]] == [want]
        assert r["status"] == "needs_evidence"
