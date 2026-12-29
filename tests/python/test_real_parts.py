"""--parts: the rules that read boxes, decided on the real parts' own bounds (docs/real-parts.md).

`full` fills every layout box with a solid block, which must change nothing. Each test then changes one part. Rules that do not need
the frame run without it, which is a hundred times faster.
"""

import copy
import json
import os
import subprocess

import pytest

from test_layout_frame import CHECK as LAYOUT_CHECK, PLATE, frame, layout, panel, rule, with_fluids   # noqa: F401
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

    def run(lay, parts, systems=False, head=None, with_frame=False):
        files = {"lay": lay, "frame": frame, "sys": SYSTEMS}
        if parts is not None:
            files["parts"] = {"format": "fsae-car-parts", "formatVersion": 1, "units": "mm", "parts": parts, **(head or {})}
        for k, v in files.items():
            (d / k).write_text(json.dumps(v))
        cmd = [SYSTEMS_CHECK, d / "sys", "--layout", d / "lay"] if systems else [LAYOUT_CHECK, d / "lay"]
        p = subprocess.run([*cmd, *(["--frame", d / "frame"] if systems or with_frame else []), "--json", *(["--parts", d / "parts"] if parts is not None else [])],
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
    assert [rule(b, f"PARTS.{i}")["status"] for i in (1, 2, 3)] == ["pass"] * 3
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
