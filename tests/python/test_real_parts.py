"""--parts: the rules that read boxes, decided on the real parts' own bounds (docs/real-parts.md).

`full` fills every layout box with a solid block, which must change nothing. Each test then changes one part. Rules that do not need
the frame run without it, which is a hundred times faster.
"""

import copy
import json
import math
import os
import random
import subprocess

import pytest

from test_layout_frame import (CHAIN, CHECK as LAYOUT_CHECK, PLATE, frame, guard, hole, layout, panel, rule,   # noqa: F401
                               steering_suspension, travel_suspension, with_fluids)
from test_sight_lines import BIG, PART, bare, box as lbox
from test_systems import CHECK as SYSTEMS_CHECK, line   # noqa: F401

SYSTEMS = {"format": "fsae-car-systems", "formatVersion": 1, "lines": [line("coolant", [(-100, 0, 300), (-100, 0, 400)])]}


def box(lo, hi):
    return {"min": list(lo), "max": list(hi)}


def corners(lo, hi):
    return [[x, y, z] for x in (lo[0], hi[0]) for y in (lo[1], hi[1]) for z in (lo[2], hi[2])]


def block(*boxes, **kw):
    """A solid made of these boxes, described exactly."""
    lo = [min(b[0][k] for b in boxes) for k in range(3)]
    hi = [max(b[1][k] for b in boxes) for k in range(3)]
    e = {"geometry": "teamCad", "match": "exact", "coverToleranceMm": 0.5, "extent": box(lo, hi), "cover": [box(*b) for b in boxes],
         "points": [p for b in boxes for p in corners(*b)], "filled": [box(*b) for b in boxes], **kw}
    return {k: v for k, v in e.items() if v is not None}


def full(lay):
    return {n: block((b["min"], b["max"])) for n, b in lay["boxes"].items() if b["role"] != "jackingPoint"}


@pytest.fixture(scope="session")
def car(layout):
    lay = with_fluids(layout, boxes={"floor": panel()})
    return lay


@pytest.fixture(scope="session")
def go(frame, tmp_path_factory):
    subprocess.run(["lake", "build", "layout-check", "systems-check"], check=True, capture_output=True,
                   cwd=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
    d = tmp_path_factory.mktemp("parts")

    def run(lay, parts, systems=False, head=None, with_frame=False, susp=None, extra=None):
        files = {"lay": lay, "frame": frame, "sys": {**SYSTEMS, **(extra or {})}, "susp": susp}
        if parts is not None:
            files["parts"] = {"format": "fsae-car-parts", "formatVersion": 1, "units": "mm", "parts": parts, **(head or {})}
        for k, v in files.items():
            (d / k).write_text(json.dumps(v))
        cmd = [SYSTEMS_CHECK, d / "sys", "--layout", d / "lay"] if systems else [LAYOUT_CHECK, d / "lay"]
        p = subprocess.run([*cmd, *(["--frame", d / "frame"] if systems or with_frame else []), "--json", *(["--suspension", d / "susp"] if susp else []), *(["--parts", d / "parts"] if parts is not None else [])],
                           capture_output=True, text=True, timeout=120)
        return p.returncode, (json.loads(p.stdout) if p.stdout.strip() else None), p.stderr
    return run


def ok(res):
    assert res[1] is not None, res[2]
    return res[1]


def details(obj, rid):
    return {f["subject"]: f for r in rule(obj, rid)["readings"] for f in r["findings"]}


def verdict(obj, rid):
    return [r["verdict"] for r in rule(obj, rid)["readings"]]


@pytest.mark.parametrize("systems", [False, True])
def test_blocks_that_fill_their_boxes_change_nothing(go, car, systems):
    a, b = ok(go(car, None, systems, with_frame=True)), ok(go(car, full(car), systems, with_frame=True))
    assert not any(r["id"].startswith("PARTS") for r in a["rules"])
    for r in a["rules"]:
        assert (r["status"], verdict(a, r["id"])) == (rule(b, r["id"])["status"], verdict(b, r["id"])), r["id"]
    assert [rule(b, f"PARTS.{i}")["status"] for i in (1, 2, 3, 4)] == ["pass"] * 4
    assert not any(r.get("parts") for r in b["rules"])


# ---------------------------------------------------------------- a part out of its box

def moved(lay, name, lo=(0, 0, 0), hi=(0, 0, 0)):
    b = lay["boxes"][name]
    P = full(lay)
    P[name] = block(([a + d for a, d in zip(b["min"], lo)], [a + d for a, d in zip(b["max"], hi)]))
    return P


@pytest.mark.parametrize("systems", [False, True])
@pytest.mark.parametrize("lo, hi, text", [
    ((0, 0, 0), (2.5, 0, 0), "+x by 2.500 mm"), ((-1, 0, 0), (0, 0, 0), "-x by 1.000 mm"), ((0, 0, 0), (0, 0.002, 0), "+y by 0.002 mm"),
    ((0, -3, 0), (0, 0, 4), "-y by 3.000 mm, +z by 4.000 mm")])
def test_a_part_out_of_its_box_is_caught(go, car, systems, lo, hi, text):
    code, obj, err = go(car, moved(car, "engine", lo, hi), systems)
    assert obj, err
    assert code == 1
    assert rule(obj, "PARTS.1")["status"] == "fail"
    f = details(obj, "PARTS.1")
    assert [n for n, x in f.items() if x["verdict"] == "no"] == ["engine"]
    assert f["engine"]["detail"] == "sticks out of its box: " + text


def test_export_rounding_is_not_out_of_the_box(go, car):
    assert rule(ok(go(car, moved(car, "engine", hi=(0.001, 0, 0)))), "PARTS.1")["status"] == "pass"


def test_the_rules_read_the_part_that_sticks_out(go, car):
    """The box is clear of the rear left tyre, the part is not."""
    w = car["wheels"]["RL"]
    y = w["center"][1]
    z = w["center"][2]
    lay = copy.deepcopy(car)
    lay["boxes"]["ecu"] = {**box([-900, 100, z], [-880, 140, z + 20]), "role": "other"}
    assert verdict(ok(go(lay, full(lay))), "V.1.1.c") == ["yes"]
    lay["boxes"]["ecu"] = {**box([w["center"][0], 100, z], [w["center"][0] + 20, 140, z + 20]), "role": "other"}
    P = moved(lay, "ecu", hi=(0, y - 140, 0))
    obj = ok(go(lay, P))
    assert verdict(ok(go(lay, None)), "V.1.1.c") == ["yes"]
    assert verdict(obj, "V.1.1.c") == ["no"]
    assert rule(obj, "PARTS.1")["status"] == "fail"


def test_a_tyre_out_of_its_wheel(go, car):
    w = car["wheels"]["FL"]
    c, r, h = w["center"], w["radius"], w["width"] / 2
    for wide, status in ((0, "pass"), (1, "fail")):
        P = full(car)
        P["FL tyre"] = block(([c[0] - r, c[1] - h, c[2] - r], [c[0] + r, c[1] + h + wide, c[2] + r]), tyre="FL")
        obj = ok(go(car, P))
        assert rule(obj, "PARTS.1")["status"] == status
        assert details(obj, "PARTS.1")["FL tyre"]["detail"] == ("inside its box" if not wide else "sticks out of its box: +y by 1.000 mm")
        assert verdict(obj, "V.1.1.c") == ["yes"]          # a tyre is not read as a part in its own zone


def test_a_rim_is_the_wheel(go, car):
    """V.1.1.b: a rim flush with the tyre is not something in front of it; given as a part at the wheel, it is."""
    w = car["wheels"]["FL"]
    c, h = w["center"], w["width"] / 2
    rim = ([c[0] - 100, c[1] - h, c[2] - 100], [c[0] + 100, c[1] + h, c[2] + 100])
    out = ([c[0] - 100, c[1] - h, c[2] - 100], [c[0] + 100, c[1] + h + 2, c[2] + 100])
    for blk, kw, parts1, side in ((rim, {"tyre": "FL"}, "pass", ["yes"]), (out, {"tyre": "FL"}, "fail", ["yes"]), (out, {"wheel": "FL"}, "pass", ["no"])):
        obj = ok(go(car, {**full(car), "FL rim": block(blk, **kw)}, with_frame=True))
        assert (rule(obj, "PARTS.1")["status"], verdict(obj, "V.1.1.b")) == (parts1, side), kw


# ---------------------------------------------------------------- frame tubes and the steering wheel

TUBE = "SID_L"


def tube(frame, mid, move=0, **kw):
    """A block round a straight tube, moved forward."""
    at = {n["id"]: n for n in frame["nodes"]}
    m = next(m for m in frame["members"] if m["id"] == mid)
    ends = [at[m["segments"][0]["from"]], at[m["segments"][0]["to"]]]
    r = m["section"]["od"] / 2
    lo, hi = ([f(e[k] for e in ends) + s * r for k in "xyz"] for f, s in ((min, -1), (max, 1)))
    return block(([lo[0] + move, *lo[1:]], [hi[0] + move, *hi[1:]]), **({"body": True} | kw))


def test_a_frame_tube_is_read_from_the_frame(go, car, frame):
    before = ok(go(car, full(car), with_frame=True))
    P = full(car)
    P["frame " + TUBE] = tube(frame, TUBE)
    obj = ok(go(car, P, with_frame=True))
    for r in before["rules"]:
        assert verdict(obj, r["id"]) == verdict(before, r["id"]), r["id"]
    P["frame " + TUBE] = tube(frame, TUBE, move=300)       # not on the tube of that name: a part like any other
    obj = ok(go(car, P, with_frame=True))
    assert list(details(obj, "PARTS.2")) == ["frame " + TUBE, "layout boxes"]
    assert rule(obj, "PARTS.2")["status"] == "undetermined"


def test_a_tube_name_hides_nothing(go, layout):
    """A block across the cockpit stops the T.1.2 template, whatever it is called."""
    assert verdict(ok(go(layout, full(layout), with_frame=True)), "T.1.2") == ["yes"]
    for name in ("block", "frame " + TUBE):
        obj = ok(go(layout, {**full(layout), name: block(([900, -300, 100], [1000, 300, 700]), body=True)}, with_frame=True))
        assert verdict(obj, "T.1.2") == ["unknown"], name


def test_the_steering_wheel_may_be_removed(go, layout, frame):
    """T.1.2.3.b, if the entry is where the frame file has the steering wheel."""
    c, r = [frame["steeringWheel"]["center"][k] for k in "xyz"], frame["steeringWheel"]["outerRadius"]

    def ring(x):
        return ([x - 20, c[1] - r, c[2] - r], [x + 20, c[1] + r, c[2] + r])
    for x, role, t12, status in ((c[0], "steeringWheel", ["yes"], "pass"), (c[0] + 100, "other", ["unknown"], "pass"),
                                 (c[0] + 150, "steeringWheel", ["unknown"], "undetermined")):
        obj = ok(go(layout, {**full(layout), "wheel ring": block(ring(x), body=True, role=role)}, with_frame=True))
        assert (verdict(obj, "T.1.2"), rule(obj, "PARTS.2")["status"]) == (t12, status), (x, role)


# ---------------------------------------------------------------- completeness and stand-ins

def test_a_box_without_an_entry_is_listed_and_still_read(go, car):
    P = full(car)
    del P["engine"]
    obj = ok(go(car, P))
    assert rule(obj, "PARTS.2")["status"] == "undetermined"
    assert list(details(obj, "PARTS.2")) == ["engine"]
    assert rule(obj, "V.1.1.c")["parts"] == {"boxOnly": ["engine"]}
    assert "parts" not in rule(obj, "F.8.2.1")             # reads the plate only
    lay = copy.deepcopy(car)
    lay["boxes"]["engine"].update(box(lay["wheels"]["RL"]["center"], [v + 1 for v in lay["wheels"]["RL"]["center"]]))
    assert verdict(ok(go(lay, P)), "V.1.1.c") == ["no"]


@pytest.mark.parametrize("match", ["standIn", "simplified"])
def test_stand_ins_are_shown_with_every_rule_that_reads_them(go, car, match):
    P = full(car)
    P["engine"]["match"] = match
    obj = ok(go(car, P))
    assert rule(obj, "PARTS.3")["status"] == "undetermined"
    assert list(details(obj, "PARTS.3")) == ["engine"]
    assert rule(obj, "V.1.1.c")["parts"] == {match: ["engine"]}
    assert "parts" not in rule(obj, "F.8.2.1")


def bad(**kw):
    return lambda P: P["engine"].update(kw)


@pytest.mark.parametrize("change, text", [
    (lambda P: P.update({"enginee": P["engine"]}), '"enginee"'),
    (bad(wheel="FL"), "wheel, body and tyre are not allowed"),
    (lambda P: P.update({"hub": {**P["engine"], "wheel": "FM"}}), "unknown wheel"),
    (lambda P: P.update({"hub": {**P["engine"], "tyre": "FL", "body": True}}), "not both"),
    (lambda P: P.update({"hub": {**P["engine"], "wheel": "FL", "role": "firewall"}}), "as a box in the layout"),
    (bad(role="engine"), "are the layout box's"),
    (bad(geometry="cad"), "geometry"), (bad(match="same"), "match"), (bad(colour="red"), "colour"),
    (bad(cover=[]), "at least one box"), (bad(points=[]), "at least one point"), (bad(coverToleranceMm=6), "0 to 5"),
    (lambda P: P["engine"].pop("extent"), "extent"),
    (lambda P: P["engine"]["points"].append([0, 0, 0]), "not inside the extent"),
    (lambda P: P["engine"].update(points=P["engine"]["points"][:4]), "all six faces"),
    (lambda P: P["engine"]["filled"].append(box([0, 0, 0], [1, 1, 1])), "not inside the extent"),
    (lambda P: P["engine"].update(cover=[box(P["engine"]["extent"]["min"], [-400, 215, 270])]), "in no cover box"),
])
def test_rejected(go, car, change, text):
    P = full(car)
    change(P)
    for systems in (False, True):
        code, obj, err = go(car, P, systems)
        assert (code, obj) == (3, None)
        assert text in err


def test_rejected_header(go, car):
    for head in ({"units": "m"}, {"formatVersion": 2}, {"format": "x"}, {"extra": 1}):
        assert go(car, full(car), head=head)[0] == 3


# ---------------------------------------------------------------- the box is stricter than the part

def in_tyre(car):
    """A box whose far end is in the rear left tyre's zone, and the two halves of a part in it."""
    w = car["wheels"]["RL"]
    x, y, z = w["center"]
    lay = copy.deepcopy(car)
    lay["boxes"]["ecu"] = {**box([x, 100, z], [x + 20, y, z + 20]), "role": "other"}
    near = ([x, 100, z], [x + 20, 140, z + 20])
    far = ([x, 100, z], [x + 20, y, z + 5])
    return lay, near, far


def test_the_cover_clears_what_the_box_fails(go, car):
    lay, near, far = in_tyre(car)
    assert verdict(ok(go(lay, None)), "V.1.1.c") == ["no"]
    P = full(lay)
    P["ecu"] = block(near)
    assert verdict(ok(go(lay, P)), "V.1.1.c") == ["yes"]
    P["ecu"] = block(near, far)
    obj = ok(go(lay, P))
    assert verdict(obj, "V.1.1.c") == ["no"]
    assert [f["subject"] for f in rule(obj, "V.1.1.c")["readings"][0]["findings"] if f["verdict"] == "no"].count("ecu") <= 1


def test_a_cover_without_a_point_there_is_undetermined(go, car):
    """The cover reaches 4 mm into the tyre's zone; the part's farthest point is 0.5 mm short of it."""
    lay, near, far = in_tyre(car)
    w = lay["wheels"]["RL"]
    zone = w["center"][1] - w["width"] / 2
    arm = (far[0], [far[1][0], zone + 4, far[1][2]])
    P = full(lay)
    P["ecu"] = {**block(near, arm, filled=None), "coverToleranceMm": 5,
                "points": corners(*near) + corners(arm[0], [arm[1][0], zone - 0.5, arm[1][2]])}
    obj = ok(go(lay, P))
    assert verdict(obj, "V.1.1.c") == ["unknown"]
    assert any("ecu" in f["detail"] and "not shown by the part's points" in f["detail"] for f in details(obj, "V.1.1.c").values())
    P["ecu"]["points"].append([arm[0][0], zone + 0.5, arm[0][2]])
    assert verdict(ok(go(lay, P)), "V.1.1.c") == ["no"]


# ---------------------------------------------------------------- material must be there

def halves(b, k, gap):
    """Box `b` with a slot of `gap` mm across its middle, normal to axis `k`."""
    lo, hi = b["min"], b["max"]
    m = (lo[k] + hi[k]) / 2
    a, c = list(hi), list(lo)
    a[k], c[k] = m - gap / 2, m + gap / 2
    return (lo, a), (c, hi)


def test_no_filled_box_no_pass(go, car, layout):
    walled = bare(layout, wall=BIG, engine=lbox(*PART, "engine"), floor=panel())
    for lay, name, rid, systems, with_frame in (
            (car, PLATE, "F.8.2.1", False, False), (car, "floor", "T.1.7.2", False, True),
            (walled, "wall", "T.1.8.2", True, True), (walled, "floor", "T.1.8.2", True, True)):
        P = full(lay)
        assert verdict(ok(go(lay, P, systems, with_frame=with_frame)), rid) == ["yes"], (name, rid)
        P[name].pop("filled")
        assert verdict(ok(go(lay, P, systems, with_frame=with_frame)), rid) == ["unknown"], (name, rid)


def tiles(b, n, axes, skip=()):
    """The box as n x n tiles over two axes, without those listed."""
    out = []
    for i in range(n):
        for j in range(n):
            if (i, j) in skip:
                continue
            lo, hi = list(b["min"]), list(b["max"])
            for a, t in zip(axes, (i, j)):
                d = b["max"][a] - b["min"][a]
                lo[a], hi[a] = b["min"][a] + d * t / n, b["min"][a] + d * (t + 1) / n
            out.append({"min": lo, "max": hi})
    return out


def test_a_panel_in_tiles_is_the_whole_panel(go, layout):
    lay = bare(layout, wall=BIG, engine=lbox(*PART, "engine"))
    P = full(lay)
    P["wall"]["cover"] = P["wall"]["filled"] = tiles(BIG, 8, (1, 2))
    obj = ok(go(lay, P, True))
    assert verdict(obj, "T.1.8.2") == ["yes"]
    assert verdict(ok(go(lay, P, with_frame=True)), "T.1.8") == ["yes"]


def test_a_missing_tile_is_seen(go, layout):
    """No tile right ahead of the engine. Not shown, or a hole, as the cover has that tile or not."""
    lay = bare(layout, wall=BIG, engine=lbox(*PART, "engine"))
    P = full(lay)
    P["wall"]["cover"] = tiles(BIG, 8, (1, 2))
    P["wall"]["filled"] = tiles(BIG, 8, (1, 2), {(i, j) for i in (3, 4) for j in (1, 2)})
    assert verdict(ok(go(lay, P, True)), "T.1.8.2") == ["unknown"]
    P["wall"]["cover"] = P["wall"]["filled"]
    assert verdict(ok(go(lay, P, True)), "T.1.8.2") == ["no"]


def test_a_hole_in_the_firewall(go, layout):
    """A slot in the wall opens a line of sight that the wall's extent hides."""
    lay = bare(layout, wall=BIG, engine=lbox(*PART, "engine"))
    P = full(lay)
    P["wall"] = block(*halves(BIG, 1, 40))
    assert verdict(ok(go(lay, P, True)), "T.1.8.2") == ["no"]


def test_the_plate_is_solid_over_nine_tenths(go, car):
    P = full(car)
    base = ok(go(car, P))
    assert verdict(base, "F.8.2.1") == ["yes"]
    for gap, v in ((30, "yes"), (60, "unknown")):          # of 325.4 mm
        P[PLATE] = block(*halves(car["boxes"][PLATE], 1, gap))
        assert verdict(ok(go(car, P)), "F.8.2.1") == [v]
    thin = copy.deepcopy(car["boxes"][PLATE])
    thin["min"][0] += 0.2
    P[PLATE] = block((thin["min"], thin["max"]))
    assert verdict(ok(go(car, P)), "F.8.2.1") == ["no"]


def test_a_hole_in_the_floor(go, car):
    P = full(car)
    base = verdict(ok(go(car, P, with_frame=True)), "T.1.7.2")
    P["floor"] = block(*halves(car["boxes"]["floor"], 0, 50))
    holed = verdict(ok(go(car, P, with_frame=True)), "T.1.7.2")
    assert (base, holed) == (["yes"], ["no"])


# ---------------------------------------------------------------- holes closed round a line or tube

X0, X1 = BIG["min"][0], BIG["max"][0]
Y, Z = 0, 300                                                  # the hole's middle


def cut(b, lo, hi):
    """Box `b` with a rectangular hole through it along x, as four pieces."""
    (x0, y0, z0), (x1, y1, z1) = b["min"], b["max"]
    return [((x0, y0, z0), (x1, lo[0], z1)), ((x0, hi[0], z0), (x1, y1, z1)),
            ((x0, lo[0], z0), (x1, hi[0], lo[1])), ((x0, lo[0], hi[1]), (x1, hi[0], z1))]


def holed(layout, half=20, pipe=10, x=(X0 - 30, X1 + 30), at=(Y, Z), seal="pipe"):
    lay = bare(layout, wall=BIG, engine=lbox(*PART, "engine"))
    P = full(lay)
    P["wall"] = block(*cut(BIG, (Y - half, Z - half), (Y + half, Z + half)))
    P["pipe"] = block(([x[0], at[0] - pipe, at[1] - pipe], [x[1], at[0] + pipe, at[1] + pipe]), body=True)
    if seal:
        P["wall"]["sealed"] = [{"box": box([X0, Y - half, Z - half], [X1, Y + half, Z + half]), "by": seal}]
    return lay, P


def test_a_closed_hole_is_solid(go, layout):
    lay, P = holed(layout, seal=None)
    assert verdict(ok(go(lay, P, True)), "T.1.8.2") == ["no"]
    lay, P = holed(layout)
    obj = ok(go(lay, P, True))
    assert verdict(obj, "T.1.8.2") == ["yes"]
    assert rule(obj, "PARTS.4")["status"] == "pass"
    assert "closed round pipe: read as solid; its seal needs evidence" in details(obj, "PARTS.4")["wall"]["detail"]
    assert verdict(ok(go(lay, P, with_frame=True)), "T.1.8") == ["yes"]


@pytest.mark.parametrize("change", [
    {"at": (Y + 200, Z)},                                      # the pipe is somewhere else
    {"at": (Y + 1, Z)},                                        # 11 mm free on one side
    {"half": 20.1},                                            # 10.1 mm free on each side
    {"half": 50.1, "pipe": 50},                                # too wide a hole
    {"x": (X0 - 30, X1 - 0.5)}, {"x": (X0 + 0.5, X1 + 30)},    # it stops in the hole
    {"seal": "engine"}])
def test_a_hole_the_part_does_not_fill_stays_open(go, layout, change):
    lay, P = holed(layout, **change)
    obj = ok(go(lay, P, True))
    assert verdict(obj, "T.1.8.2") == ["unknown"]
    assert rule(obj, "PARTS.4")["status"] == "undetermined"


@pytest.mark.parametrize("name, change, text", [
    ("engine", lambda s: None, "only a firewall or floorCloseout box may have it"),
    ("wall", lambda s: s.update(by="wall"), "must be the name of another entry"),
    ("wall", lambda s: s.update(by="nobody"), "must be the name of another entry"),
    ("wall", lambda s: s["box"]["max"].__setitem__(0, X1 + 1), "is not inside the extent"),
    ("wall", lambda s: s.update(grommet=True), "grommet")])
def test_rejected_seals(go, layout, name, change, text):
    lay, P = holed(layout)
    s = P["wall"].pop("sealed")
    change(s[0])
    P[name]["sealed"] = s
    code, obj, err = go(lay, P)
    assert code == 3 and text in err


# ---------------------------------------------------------------- the floor follows the frame

def width(frame, x0, x1):
    """The farthest side of any tube over [x0, x1], to one side."""
    at = {n["id"]: n for n in frame["nodes"]}
    out = [0]
    for m in frame["members"]:
        od = m["section"].get("od") or max(m["section"].get(k, 0) for k in ("width", "height", "side"))
        for s in m["segments"]:
            a, b = at[s["from"]], at[s["to"]]
            lo, hi = max(x0, min(a["x"], b["x"])), min(x1, max(a["x"], b["x"]))
            if lo > hi:
                continue
            for x in (lo, hi):
                ys = [a["y"], b["y"]] if a["x"] == b["x"] else [a["y"] + (b["y"] - a["y"]) * (x - a["x"]) / (b["x"] - a["x"])]
                out += [abs(y) + od / 2 for y in ys]
    return max(out)


def shaped(car, frame, less, step=20):
    b = car["boxes"]["floor"]
    (x0, _, z0), (x1, _, z1) = b["min"], b["max"]
    xs = [x0 + (x1 - x0) * i / round((x1 - x0) / step) for i in range(round((x1 - x0) / step) + 1)]
    out = []
    for a, c in zip(xs, xs[1:]):
        w = max(width(frame, a - 5, c + 5) - less, 1)
        w = min(w, b["max"][1])
        out.append(((a, -w, z0), (c, w, z1)))
    return out


def test_the_floor_follows_the_frame(go, car, frame):
    """Cut to the frame's outline it covers what is asked; the outline is narrower than the box."""
    P = full(car)
    P["floor"] = block(*shaped(car, frame, 2.9))
    assert min(b["max"][1] for b in P["floor"]["filled"]) < car["boxes"]["floor"]["max"][1] - 20
    assert verdict(ok(go(car, P, with_frame=True)), "T.1.7.2") == ["yes"]
    P["floor"] = block(*shaped(car, frame, 6))
    assert verdict(ok(go(car, P, with_frame=True)), "T.1.7.2") != ["yes"]


def floor_with_holes(car, holes):
    b = car["boxes"]["floor"]
    pieces = [(b["min"], b["max"])]
    for x, y, h in holes:
        out = []
        for lo, hi in pieces:
            if lo[0] <= x - h and x + h <= hi[0] and lo[1] <= y - h and y + h <= hi[1]:
                out += [(lo, [x - h, hi[1], hi[2]]), ([x + h, lo[1], lo[2]], hi),
                        ([x - h, lo[1], lo[2]], [x + h, y - h, hi[2]]), ([x - h, y + h, lo[2]], [x + h, hi[1], hi[2]])]
            else:
                out.append((lo, hi))
        pieces = out
    return block(*pieces)


DRAINS = [(500, -100), (500, 100), (900, -100), (900, 100), (1100, 0)]


@pytest.mark.parametrize("n, d, cut_, z, v", [
    (2, 25, 25, 73.8, "yes"), (4, 50, 50, 75, "yes"),
    (2, 25, 60, 73.8, "no"),                                   # cut wider than the drain hole
    (2, 60, 60, 73.8, "no"),                                   # too large for a drain hole
    (2, 25, 25, 90, "no"),                                     # not in the floor
    (5, 25, 25, 73.8, "no")])                                  # one more than two sets
def test_drain_holes_in_the_floor(go, car, n, d, cut_, z, v):
    lay = copy.deepcopy(car)
    lay["points"] = {k: p for k, p in lay["points"].items() if p.get("role") != "drainHole"}
    lay["points"].update({f"drain {i}": hole(x, y, z, d) for i, (x, y) in enumerate(DRAINS[:n])})
    P = full(lay)
    P["floor"] = floor_with_holes(lay, [(x, y, cut_ / 2) for x, y in DRAINS[:n]])
    assert verdict(ok(go(lay, P, with_frame=True)), "T.1.7.2") == [v]


# ---------------------------------------------------------------- a guard closed round the chain

def ring(z0=95, z1=320, x0=-765, x1=-345, t=3, gap=0.0):
    """Four sheets round the chain, 60 mm wide; `gap` is between the bottom one and the rear one."""
    a, b = 870, 930
    return [((x0, a, z1), (x1, b, z1 + t)), ((x0, a, z0), (x0 + t, b, z1)), ((x1 - t, a, z0), (x1, b, z1)),
            ((x0 + t + gap, a, z0), (x1 - t, b, z0 + t))]


def guarded(go, layout, pieces, z0=95):
    lay = copy.deepcopy(layout)
    lo = [min(p[0][k] for p in pieces) for k in range(3)]
    hi = [max(p[1][k] for p in pieces) for k in range(3)]
    lay["boxes"]["g"] = guard(lo=lo, hi=hi)
    P = full(lay)
    P["g"] = block(*pieces)
    return verdict(ok(go(lay, P, with_frame=True, susp={**travel_suspension(), "chain": CHAIN})), "T.5.2.2.c")


HIGH = 150                                                     # above the sprockets' lowest point, 110


@pytest.mark.parametrize("pieces, v", [
    (ring(), "yes"),
    (ring(gap=2.9), "yes"),
    (ring()[:3], "unknown"),                                   # no bottom: its ends are low, but beyond the chain's tips
    ([((-765, 870, 320), (-345, 930, 323))], "no"),            # a lid
    (ring(z0=HIGH)[:3], "no"),                                 # its ends are too high
])
def test_a_closed_guard_has_no_ends(go, layout, pieces, v):
    assert guarded(go, layout, pieces) == [v]


def tucked(gap=0.0, half=30):
    """Drawn in under the driven sprocket: at the chain's rear end the sheet is 20 mm above the sprockets' lowest point, 110."""
    a, b = 870, 930
    return [((-765, a, 320), (-345, b, 323)), ((-348, a, 95), (-345, b, 320)), ((-765, a, 130), (-762, b, 320)),
            ((-762, a, 130), (-715, b, 133)), ((-718, 900 - half, 95 + gap), (-715, 900 + half, 130 - gap)),
            ((-715, a, 95), (-348, b, 98))]


def test_a_ring_that_is_drawn_in(go, layout):
    assert guarded(go, layout, tucked()) == ["yes"]
    assert guarded(go, layout, tucked(gap=2.9)) == ["yes"]
    assert guarded(go, layout, tucked(gap=3)) == ["unknown"]                       # T.5.2.5: less than 3 mm
    assert guarded(go, layout, tucked(half=8)) == ["unknown"]                      # narrower than the chain, 17 mm


def test_a_ring_beside_or_across_the_chain_is_no_guard(go, layout):
    """Closed, but round nothing: a tube beyond the driven sprocket. And one whose bottom sheet runs through the sprocket."""
    lid = ((-765, 870, 320), (-345, 930, 323))
    beside = [((-840, 870, 95), (-837, 930, 320)), ((-790, 870, 95), (-787, 930, 320)), ((-840, 870, 95), (-787, 930, 98)),
              ((-840, 870, 320), (-787, 930, 323))]
    assert guarded(go, layout, [lid, *beside]) == ["unknown"]
    assert guarded(go, layout, [*ring(z0=HIGH), ((-600, 870, 95), (-597, 930, 98))]) == ["unknown"]


# ---------------------------------------------------------------- parts at a wheel

def hub(car, pos="FL", lo=(-40, -80, -40), hi=(40, 20, 40), **kw):
    c = car["wheels"][pos]["center"]
    s = 1 if c[1] > 0 else -1
    y = sorted((c[1] + s * lo[1], c[1] + s * hi[1]))
    return block(([c[0] + lo[0], y[0], c[2] + lo[2]], [c[0] + hi[0], y[1], c[2] + hi[2]]), **({"wheel": pos} | kw))


def test_a_hub_may_be_in_its_own_wheel(go, car):
    P = full(car)
    before = ok(go(car, P, with_frame=True))
    P["hub"] = hub(car)
    P["rear hub"] = hub(car, "RR")
    obj = ok(go(car, P, with_frame=True))
    for rid in ("V.1.1.a", "V.1.1.b", "V.1.1.c", "V.1.4.1", "V.3.2.4.a", "V.1.2", "T.1.6.3"):
        assert verdict(obj, rid) == verdict(before, rid), rid
    assert verdict(obj, "V.1.1.a") == verdict(obj, "V.1.1.c") == ["yes"]
    for rid in ("V.1.1.a", "V.1.1.c", "V.1.4.1"):
        assert details(obj, rid)["hub"]["verdict"] == details(obj, rid)["rear hub"]["verdict"] == "yes"


def test_a_bracket_on_the_body_may_not(go, car):
    P = full(car)
    P["bracket"] = hub(car, wheel=None, body=True)
    assert verdict(ok(go(car, P)), "V.1.1.c") == ["no"]
    P["bracket"] = hub(car, body=True)                     # at both, like a half shaft: read as a wheel part
    assert verdict(ok(go(car, P)), "V.1.1.c") == ["yes"]


def test_a_wheel_part_past_the_tyre(go, car):
    r = car["wheels"]["FL"]["radius"]
    P = full(car)
    P["hub"] = hub(car, hi=(r + 10, 0, 40))
    assert verdict(ok(go(car, P)), "V.1.1.c") == ["no"]


def test_a_wheel_part_in_another_tyre(go, car):
    P = full(car)
    P["hub"] = hub(car, "FL", wheel="FR")
    assert verdict(ok(go(car, P)), "V.1.1.c") == ["no"]


def test_a_wheel_part_on_the_ground(go, car):
    r = car["wheels"]["FL"]["radius"]
    P = full(car)
    P["hub"] = hub(car, lo=(-1, -80, -r - 1))
    obj = ok(go(car, P, with_frame=True))
    assert details(obj, "V.1.4.1")["hub"]["verdict"] == "no"
    assert rule(obj, "V.1.4.1")["status"] == "fail"


def test_wheel_parts_near_the_track(go, car):
    """V.1.4.3: a wheel part comes down as its tyre flattens (10 mm), not with the body's 25 mm of bump. One fixed to the car too is
    passed only where it would clear the ground on the body, and failed only where it touches at rest."""
    r = car["wheels"]["FL"]["radius"]
    z = {p: w["center"][2] for p, w in car["wheels"].items()}
    susp = {"format": "fsae-suspension", "formatVersion": 1, "drive": "RWD", "corners": {
        p: {"wheelZStatic": z[p], "wheelZFullBump": z[p] + 25, "wheelZFullDroop": z[p] - 25} for p in z}}
    ground = {"groundClearance": {"tyreFlattenMm": 10, "flexMm": 5, "touchingDevices": False}}
    for body, low, want in ((False, 16, "yes"), (False, 14, "unknown"), (False, 9, "no"), (True, 60, "yes"), (True, 16, "unknown"),
                            (True, 9, "unknown"), (True, -1, "no")):
        P = full(car)
        P["hub"] = hub(car, lo=(-1, -80, low - r), **({"body": True} if body else {}))
        obj = ok(go(car, P, systems=True, susp=susp, extra=ground))
        assert details(obj, "V.1.4.3")["hub"]["verdict"] == want, (body, low)
        assert (rule(obj, "V.1.4.3")["status"] == "fail") == (want == "no"), (body, low)


# ---------------------------------------------------------------- links that end inside a front rim (V.3.2.4.a)

LOWER, UPPER = (1330, 560, 110), (1322, 545, 330)              # the FL steering axis in steering_suspension
C, FACE = (1330, 600, 228.6), 600 - 177.8 / 2
NARROW = 135                    # a rim that the tie rod clears only because it steers with the wheel


def ring_boxes(r0, r1, y0, y1, n):
    """The n mm cells that meet the ring from r0 to r1 about the axle."""
    out, k = [], int(r1 // n) + 1
    for i in range(-k, k):
        for j in range(-k, k):
            near = math.hypot(max(i, -i - 1, 0) * n, max(j, -j - 1, 0) * n)
            far = math.hypot(max(abs(i), abs(i + 1)) * n, max(abs(j), abs(j + 1)) * n)
            if near < r1 and far > r0:
                lo, hi = (i * n, j * n), ((i + 1) * n, (j + 1) * n)
                out.append(([max(C[0] + lo[0], C[0] - r1), y0, max(C[2] + lo[1], C[2] - r1)],
                            [min(C[0] + hi[0], C[0] + r1), y1, min(C[2] + hi[1], C[2] + r1)]))
    return out


def whole_wheel(bore=160):
    return {"FL barrel": block(*ring_boxes(bore, bore + 10, FACE + 5, 680, 10), wheel="FL", rim=True, filled=None),
            "FL centre": block(*ring_boxes(30, bore, 650, 660, 20), wheel="FL", rim=True, filled=None),
            "FL tyre": block(*ring_boxes(bore + 12, bore + 30, FACE, 600 + 177.8 / 2, 12), tyre="FL", filled=None)}   # its inner part


def rod(a, b, r=8, n=24):
    """A straight link of radius r, as n boxes."""
    at = [[a[k] + (b[k] - a[k]) * i / n for k in range(3)] for i in range(n + 1)]
    return [([min(p[k], q[k]) - r for k in range(3)], [max(p[k], q[k]) + r for k in range(3)]) for p, q in zip(at, at[1:])]


def moves(body, wheel, steers=False, **kw):
    return {"body": [list(p) for p in body], "wheel": list(wheel), "steers": steers, **kw}


def linked(go, car, links, wheel=None, turn=25):
    P = full(car) | (whole_wheel() if wheel is None else wheel) | (links if "extent" not in links else {"link": links})
    return details(ok(go(car, P, with_frame=True, susp=steering_suspension(turn, turn))), "V.3.2.4.a")


ARM, ARM2 = (1330, 250, 130), (1100, 250, 130)
TIE, RACK = (1240, 550, 230), (1240, 200, 215)


def link(a, b, m, r=8, **kw):
    return block(*rod(a, b, r), wheel="FL", body=True, filled=None, moves=m, **kw)


def test_links_in_a_hollow_rim(go, car):
    f = linked(go, car, {"one pivot": link(ARM, LOWER, moves([ARM], LOWER)), "two": link(ARM, LOWER, moves([ARM, ARM2], LOWER)),
                         "tie rod": link(RACK, TIE, moves([RACK], TIE, True, rack=True)),
                         "hub": block(*rod(ARM, LOWER), wheel="FL", filled=None)})      # only turns with the wheel: left out
    assert {k: v["verdict"] for k, v in f.items() if not k.startswith("tyre")} == {"one pivot": "yes", "two": "yes", "tie rod": "yes"}, f


def without(name):
    return {k: v for k, v in whole_wheel().items() if k != name}


@pytest.mark.parametrize("change, text", [
    ({"link": link(ARM, LOWER, None)}, "needs moves"),
    ({"wheel": {}}, "no part of its rim"),
    ({"wheel": without("FL tyre")}, "its tyre is not given"),
    ({"wheel": without("FL centre")}, "wheel centre is missing"),
    ({"wheel": without("FL barrel") | {"FL centre": whole_wheel()["FL centre"]}}, "inner half is missing"),
    ({"wheel": {k: {a: b for a, b in v.items() if a != "rim"} for k, v in whole_wheel().items()}}, "no part of its rim"),
    ({"wheel": whole_wheel(100)}, "cover boxes not shown clear"),                             # the rim is too narrow
    ({"link": link(ARM, (1330, 645, 110), moves([ARM], LOWER))}, "cover boxes not shown clear"),   # its end is in the wheel centre
    # a rod to the tie rod's place that does not steer with the wheel meets the rim when it turns
    ({"link": link(RACK, TIE, moves([RACK], TIE)), "wheel": whole_wheel(NARROW)}, "cover boxes not shown clear")])
def test_links_not_shown_clear(go, car, change, text):
    change = {"link": link(ARM, LOWER, moves([ARM], LOWER)), **change}
    f = linked(go, car, change["link"], change.get("wheel"))
    assert f["link"]["verdict"] == "unknown" and text in f["link"]["detail"], f["link"]


@pytest.mark.parametrize("change, text", [
    (dict(body=False), "both wheel and body"), (dict(rim=True), "rim: only a part with wheel"),
    (dict(moves=moves([], LOWER)), "needs one pivot, or two"), (dict(moves=moves([LOWER], LOWER)), "one point"),
    (dict(moves=moves([ARM, ARM2], (900, 250, 130))), "on their axis"),
    (dict(moves=moves([ARM], LOWER, rack=True)), "a tie rod has one pivot"),
    (dict(moves={"body": [list(ARM)], "wheel": list(LOWER)}), "steers")])
def test_rejected_moves(go, car, change, text):
    code, obj, err = go(car, full(car) | {"link": link(ARM, LOWER, moves([ARM], LOWER)) | change})
    assert code == 3 and text in err, err


def turn(k, t, v):
    n = math.sqrt(sum(a * a for a in k))
    k = [a / n for a in k]
    d = sum(a * b for a, b in zip(k, v))
    x = (k[1] * v[2] - k[2] * v[1], k[2] * v[0] - k[0] * v[2], k[0] * v[1] - k[1] * v[0])
    return [v[i] * math.cos(t) + x[i] * math.sin(t) + k[i] * d * (1 - math.cos(t)) for i in range(3)]


def deepest(a, b, m, wheel, deg, r=8):
    """Move the link's axis by hand; how far its surface gets into the rim and tyre at any turn of the wheel on its axle (> 0 is contact)."""
    axis = [UPPER[i] - LOWER[i] for i in range(3)]
    rings = [(q["min"][1], q["max"][1], math.hypot(max(q["min"][0] - C[0], C[0] - q["max"][0], 0), max(q["min"][2] - C[2], C[2] - q["max"][2], 0)))
             for p in wheel.values() for q in p["cover"]]
    A, B = m["body"][0], m["wheel"]
    worst = -1e9
    for i in range(-10, 11):
        t = math.radians(deg) * i / 10
        for h in (-25, -10, 0, 10, 25):
            B1 = [LOWER[k] + v + (h if k == 2 else 0) for k, v in enumerate(turn(axis, t, [B[k] - LOWER[k] for k in range(3)]))] if m["steers"] \
                else [B[0], B[1], B[2] + h]
            A1 = list(A)
            if m.get("rack"):
                L2 = sum((B[k] - A[k]) ** 2 for k in range(3))
                A1[1] = B1[1] - math.sqrt(L2 - (B1[0] - A[0]) ** 2 - (B1[2] - A[2]) ** 2)
            for j in range(41):
                s = 1 - 0.5 * j / 40                                       # the outer half of the link
                p = [a[k] + s * (b[k] - a[k]) for k in range(3)]
                n = sum((p[k] - A[k]) * (B[k] - A[k]) for k in range(3)) / sum((B[k] - A[k]) ** 2 for k in range(3))
                q = [p[k] + n * (B1[k] - B[k]) + (1 - n) * (A1[k] - A[k]) for k in range(3)]      # each moves by its share
                w = turn(axis, -t, [q[k] - LOWER[k] - (h if k == 2 else 0) for k in range(3)])
                w = [w[k] + LOWER[k] for k in range(3)]
                rad = math.hypot(w[0] - C[0], w[2] - C[2])
                for y0, y1, near in rings:
                    if y0 - r < w[1] < y1 + r:
                        worst = max(worst, rad + r - near)
    return worst


def test_a_pass_is_clear_when_moved_by_hand(go, car):
    rnd, seen = random.Random(7), []
    for bore, deg in ((110, 20), (125, 28), (140, 10)):
        ms = {}
        for i in range(8):
            if i % 2:
                b = (1330 + rnd.choice([-1, 1]) * rnd.uniform(60, 110), rnd.uniform(530, 570), rnd.uniform(180, 270))
                a = (b[0], 200, b[2] - 20)
                ms[f"tie rod {i}"] = a, b, moves([a], b, True, rack=True)
            else:
                a, b = (1330 + rnd.uniform(-150, 150), 250, rnd.uniform(100, 160)), (1330, rnd.uniform(535, 560), rnd.uniform(110, 135))
                ms[f"arm {i}"] = a, b, moves([a], LOWER)
        w = whole_wheel(bore)
        f = linked(go, car, {n: link(*x) for n, x in ms.items()}, w, deg)
        for n, x in ms.items():
            seen.append(f[n]["verdict"])
            assert seen[-1] == "unknown" or deepest(*x, w, deg) < 0, (n, x, bore, deg)
    assert min(seen.count("yes"), seen.count("unknown")) >= 5, seen


def test_a_rod_that_does_not_steer_really_meets_the_rim():
    """The by-hand motion agrees with test_links_not_shown_clear and test_links_in_a_hollow_rim on what steering changes."""
    assert deepest(RACK, TIE, moves([RACK], TIE), whole_wheel(NARROW), 25) > 0
    assert deepest(RACK, TIE, moves([RACK], TIE, True, rack=True), whole_wheel(NARROW), 25) < 0


def test_every_point_must_be_in_the_cover(go, car):
    """Whatever the size and place of the boxes: small ones, one over many cells of the index, a point on a face, one 1 mm outside."""
    small = [([-300 + 7 * i, 0, 300], [-300 + 7 * i + 7, 5, 305]) for i in range(20)]
    large = ([-300, 0, 400], [-100, 200, 500])
    on = [[-300, 0, 300], [-297, 3, 302], [-160, 5, 305], [-200, 100, 450], [-100, 200, 500]]
    for extra, bad in ([], None), ([[-230, 6, 302]], "6.000"), ([[-200, 100, 399]], "399.000"):
        p = block(*small, large, body=True, filled=None)
        p["points"] = on + extra
        code, obj, err = go(car, full(car) | {"bracket": p})
        if bad is None:
            assert obj is not None, err
        else:
            assert code == 3 and "is in no cover box" in err and bad in err, err
