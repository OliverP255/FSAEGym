"""The Lean checker against hand-made broken designs, and against the Python
mirror on randomly corrupted ones. For every input both must give the same
verdict, and Lean's message must point at the problem."""

import copy
import random
from decimal import Decimal as D

import pytest

import framegen
from fsae_export.validate import validate_text
from helpers import export
from jsontext import dump, load


@pytest.fixture(scope="module")
def sample():
    return export(framegen.sample_frame())


def mini(nodes, segments_list, od="25.4", wall="1.65", **extra):
    """A small design: nodes = [(id, x, y, z)], segments_list = list of segment lists (one per member)."""
    obj = {
        "format": "fsae-chassis-design", "formatVersion": 1, "units": {"length": "mm"},
        "source": {"tool": "test", "document": "", "exporter": "test", "exportedAt": ""},
        "vehicle": {"powertrain": "IC", "construction": "tubeFrame"},
        "nodes": [{"id": i, "x": D(str(x)), "y": D(str(y)), "z": D(str(z))} for i, x, y, z in nodes],
        "members": [{"id": f"M{k}", "role": "structural", "material": "steel",
                     "section": {"shape": "round", "od": D(od), "wall": D(wall)}, "segments": segs}
                    for k, segs in enumerate(segments_list)],
    }
    obj.update(extra)
    return obj


def L(a, b):
    return {"kind": "line", "from": a, "to": b}


def A(a, via, b):
    return {"kind": "arc", "from": a, "via": {"x": D(str(via[0])), "y": D(str(via[1])), "z": D(str(via[2]))}, "to": b}


def verdicts(lean, text):
    code, out, err = lean(text)
    py_design, py_problems = validate_text(text)
    assert code in (0, 1), err
    return code == 0, py_design is not None, err


def assert_rejected(lean, text, expect):
    lean_ok, py_ok, err = verdicts(lean, text)
    assert not lean_ok, "Lean accepted a broken design"
    assert not py_ok, "Python mirror accepted a broken design"
    assert expect in err, err


def assert_accepted(lean, text):
    lean_ok, py_ok, err = verdicts(lean, text)
    assert lean_ok, err
    assert py_ok


# ---------------------------------------------------------------- shape errors


def m_set(path, value):
    def f(o):
        cur = o
        for k in path[:-1]:
            cur = cur[k]
        cur[path[-1]] = value
    return f


def m_del(path):
    def f(o):
        cur = o
        for k in path[:-1]:
            cur = cur[k]
        del cur[path[-1]]
    return f


SHAPE_CASES = [
    (m_set(["format"], "fsae-chassis"), '$.format: expected "fsae-chassis-design"'),
    (m_set(["formatVersion"], D(2)), "this checker reads version 1"),
    (m_set(["units", "length"], "cm"), '$.units.length: must be "mm"'),
    (m_set(["colour"], "red"), '$: unknown key "colour"'),
    (m_del(["nodes"]), '$: missing key "nodes"'),
    (m_set(["nodes", 0, "x"], "1"), "$.nodes[0].x: expected a number"),
    (m_set(["nodes", 0, "x"], True), "$.nodes[0].x: expected a number"),
    (m_set(["members", 0, "role"], "MainHoop"), 'unknown role "MainHoop"'),
    (m_set(["members", 0, "material"], "Steel"), 'unknown material "Steel"'),
    (m_set(["members", 0, "segments", 0, "kind"], "spline"), 'unknown segment kind "spline"'),
    (m_set(["members", 0, "segments", 0, "from"], "N999"), 'unknown node "N999"'),
    (m_set(["steeringWheel"], None), "$.steeringWheel: null is not allowed"),
    (m_set(["members", 0, "segments", 0, "via"], {"x": D(1), "y": D(2), "z": D(3)}), 'unknown key "via"'),
    (m_del(["members", 0, "section", "wall"]), 'missing key "wall"'),
    (m_set(["wheels", 0, "position"], "XX"), 'unknown wheel position "XX"'),
    (m_set(["members", 0, "sourceIds"], [D(1)]), "sourceIds[0]: expected a string"),
    (m_set(["members", 0, "sourceIds"], "tok"), "sourceIds: expected an array"),
    (m_set(["nodes"], {}), "$.nodes: expected an array"),
    (m_set(["vehicle", "construction"], "monocoque"), 'unknown construction "monocoque"'),
    (m_set(["wheels", 0, "center"], {"x": D(1), "y": D(2)}), 'missing key "z"'),
]


@pytest.mark.parametrize("mutate, expect", SHAPE_CASES)
def test_shape_errors(lean, sample, mutate, expect):
    o = load(sample)
    mutate(o)
    assert_rejected(lean, dump(o), expect)


def test_arc_without_via(lean, sample):
    o = load(sample)
    arc = next(s for m in o["members"] for s in m["segments"] if s["kind"] == "arc")
    del arc["via"]
    assert_rejected(lean, dump(o), 'missing key "via"')


def test_top_level_array(lean):
    assert_rejected(lean, "[]", "$: expected an object")


# ---------------------------------------------------------------- raw text


@pytest.mark.parametrize("text, expect", [
    ('{"a": 1, "a": 2}', 'duplicate key "a"'),
    ('{"\\u0061": 1}', "contains an escape sequence"),
    ('{"format": 1e999}', "exponent larger than 400"),
    ('{"format": 1' + "0" * 61 + "}", "more than 60 digits"),
    ('{"format": 1e100000000}', "exponent larger than 400"),
    ('{"format": NaN}', "invalid JSON"),
    ('{"format": 1,}', "invalid JSON"),
    ("", "invalid JSON"),
    ('{"format": "x"} junk', "invalid JSON"),
    ('{"format": 01}', "invalid JSON"),
    ('{"format": 1e}', "invalid JSON"),
    ('{"format": 1E+401}', "exponent larger than 400"),
    pytest.param("[" * 65 + "]" * 65, "nested more than 64 deep", id="depth-65"),
    pytest.param("[" * 100000 + "]" * 100000, "nested more than 64 deep", id="depth-100000"),
    pytest.param(" " * 5000001, "larger than 5000000 bytes", id="oversized"),
])
def test_raw_text_errors(lean, text, expect):
    assert_rejected(lean, text, expect)
    assert "PANIC" not in lean(text)[2]


def test_nesting_at_the_limit_is_fine(lean):
    code, out, err = lean("[" * 64 + "]" * 64)
    assert "nested" not in err and "$: expected an object" in err


def test_duplicate_key_inside_sample(lean, sample):
    text = sample.replace('"od": 25.4', '"od": 25.4, "od": 50', 1)
    assert_rejected(lean, text, 'duplicate key "od"')


def test_reformatting_is_accepted(lean, sample):
    """Whitespace, key order and equivalent number spellings do not matter."""
    o = load(sample)
    o = dict(reversed(list(o.items())))
    text = dump(o).replace('"od":25.4', '"od":2.540E1')
    assert '2.540E1' in text
    assert_accepted(lean, text)
    assert_accepted(lean, sample.replace("\n", "\r\n   "))


# ---------------------------------------------------------------- well-formedness

NODES = [("A", 0, 0, 0), ("B", 1000, 0, 0), ("C", 2000, 0, 0)]


def test_mini_ok(lean):
    assert_accepted(lean, dump(mini(NODES, [[L("A", "B"), L("B", "C")]])))


@pytest.mark.parametrize("nodes, segs, expect", [
    ([("A", 0, 0, 0), ("A", 1, 0, 0)], [[L("A", "A")]], 'duplicate node ids ["A"]'),
    ([("A b", 0, 0, 0), ("B", 1, 0, 0)], [[L("A b", "B")]], 'id "A b" must be 1-64 characters'),
    ([("A", 0, 0, 0), ("B", D("10000.001"), 0, 0)], [[L("A", "B")]], "is outside ±10000"),
    ([("A", 0, 0, 0), ("B", 0, 0, D("0.001"))], [[L("A", "B")]], "within 0.001000 mm"),
    (NODES, [[]], "has no segments"),
    (NODES, [[L("B", "C"), L("A", "B")]], "segments must be listed in order"),
    (NODES, [[L("A", "B"), L("C", "B")]], "segments must be listed in order"),
    (NODES, [[L("A", "B"), L("B", "A")]], "passes through node(s)"),
    (NODES, [[L("A", "B"), L("B", "B")]], "passes through node(s)"),
    (NODES, [[A("A", (500, 0, 0), "B")]], "collinear"),
    (NODES, [[A("A", (500, 0, D("10001")), "B")]], "collinear or out of range"),
    ([("A", 0, 0, 0), ("B", 1000, 0, 0), ("C", 1000, 1000, 0)], [[L("A", "B"), L("B", "C")]], "kink of about 90"),
])
def test_wellformedness_errors(lean, nodes, segs, expect):
    assert_rejected(lean, dump(mini(nodes, segs)), expect)


def test_duplicate_member_ids(lean):
    o = mini(NODES, [[L("A", "B")], [L("B", "C")]])
    o["members"][1]["id"] = "M0"
    assert_rejected(lean, dump(o), 'duplicate member ids ["M0"]')


@pytest.mark.parametrize("x, ok", [(D("10000"), True), (D("-10000"), True), (D("10000.0000001"), False)])
def test_coordinate_bound_is_inclusive(lean, x, ok):
    text = dump(mini([("A", 0, 0, 0), ("B", x, 0, 0)], [[L("A", "B")]]))
    (assert_accepted(lean, text) if ok else assert_rejected(lean, text, "outside"))


@pytest.mark.parametrize("gap, ok", [(D("0.001"), False), (D("0.0010001"), True)])
def test_node_separation_boundary(lean, gap, ok):
    text = dump(mini([("A", 0, 0, 0), ("B", gap, 0, 0)], [[L("A", "B")]]))
    (assert_accepted(lean, text) if ok else assert_rejected(lean, text, "within"))


@pytest.mark.parametrize("od, wall, ok", [
    ("150", "1", True), ("150.0001", "1", False), ("5", "0.3", True), ("4.9999", "0.3", False),
    ("25", "0.2999", False), ("25", "12.5", False), ("25", "12.4999", True), ("100", "25", True),
    ("100", "25.0001", False),
])
def test_section_bounds(lean, od, wall, ok):
    text = dump(mini(NODES[:2], [[L("A", "B")]], od=od, wall=wall))
    (assert_accepted(lean, text) if ok else assert_rejected(lean, text, ".section"))


@pytest.mark.parametrize("cy, ok", [(D(1), True), (D("1.001"), False), (D("-1"), True), (D("0.999"), True)])
def test_smoothness_threshold(lean, cy, ok):
    """Kink sine limit is 0.001: C = (2000, cy, 0) after A=(0,0,0), B=(1000,0,0)."""
    text = dump(mini([("A", 0, 0, 0), ("B", 1000, 0, 0), ("C", 2000, cy, 0)], [[L("A", "B"), L("B", "C")]]))
    (assert_accepted(lean, text) if ok else assert_rejected(lean, text, "kink"))


def fillet_nodes(r):
    """Quarter-circle fillet joining a line along +x to a line along +y, exact rationals."""
    return [("A", 0, 0, 0), ("T1", 1000, 0, 0), ("T2", 1000 + r, r, 0), ("B", 1000 + r, 1000, 0)]


def test_tangent_fillet_accepted(lean):
    r = 100
    via = (D(1000) + D(r) * D(3) / D(5), D(r) - D(r) * D(4) / D(5), 0)  # on the circle centred (1000, 100)
    text = dump(mini(fillet_nodes(r), [[L("A", "T1"), A("T1", via, "T2"), L("T2", "B")]]))
    assert_accepted(lean, text)


def test_arc_the_long_way_round_is_a_kink(lean):
    """Same endpoints, but the via point puts the arc on the far side of the circle:
    the tube would reverse direction at both joints."""
    r = 100
    via = (D(1000) - D(r) * D(3) / D(5), D(r) + D(r) * D(4) / D(5), 0)
    text = dump(mini(fillet_nodes(r), [[L("A", "T1"), A("T1", via, "T2"), L("T2", "B")]]))
    assert_rejected(lean, text, "kink")


def test_wheels(lean, sample):
    o = load(sample)
    o["wheels"] = o["wheels"][:3]
    assert_rejected(lean, dump(o), "give either no wheels or exactly one each")
    o = load(sample)
    o["wheels"][3]["position"] = "FL"
    assert_rejected(lean, dump(o), "give either no wheels or exactly one each")
    o = load(sample)
    del o["wheels"]
    assert_accepted(lean, dump(o))
    o = load(sample)
    o["wheels"][0]["radius"] = D("99.999")
    assert_rejected(lean, dump(o), "wheels[0] (FL)")


def test_steering_wheel_zero_normal(lean, sample):
    o = load(sample)
    o["steeringWheel"]["normal"] = {"x": D(0), "y": D(0), "z": D(0)}
    assert_rejected(lean, dump(o), "steeringWheel")


@pytest.mark.parametrize("rule, ok", [
    ("F.8.8.2.a", True), ("IN.11.2.1", True), ("T.1.1", True), ("F.8.8.2.ab", False), ("F", False),
    ("f.1", False), ("ABC.1", False), ("F..1", False), ("F.1.", False), ("F.a.1", False), ("F.1.A", False),
])
def test_certificate_rule_ids(lean, rule, ok):
    cert = {"rule": rule, "quantity": "peakG", "value": D("38.2"), "unit": "g", "source": "IAD"}
    text = dump(mini(NODES[:2], [[L("A", "B")]], certificates=[cert]))
    (assert_accepted(lean, text) if ok else assert_rejected(lean, text, "certificates[0]"))


@pytest.mark.parametrize("value, ok", [(D("1000000000"), True), (D("-1000000000"), True), (D("1000000000.1"), False)])
def test_certificate_value_bound(lean, value, ok):
    cert = {"rule": "F.8.8.2.a", "quantity": "peakG", "value": value, "unit": "g", "source": "IAD"}
    text = dump(mini(NODES[:2], [[L("A", "B")]], certificates=[cert]))
    (assert_accepted(lean, text) if ok else assert_rejected(lean, text, "certificates[0]"))


def test_lean_reports_every_problem_at_once(lean):
    o = mini([("A", 0, 0, 0), ("B", 1000, 0, 0), ("C", 1000, 1000, 0)], [[L("A", "B"), L("B", "C")]],
             od="2.54", wall="0.165")
    o["nodes"][2]["x"] = D(20000)
    code, out, err = lean(dump(o))
    assert code == 1
    assert "outside ±10000" in err and "kink" in err and ".section" in err
    assert "3 problem(s)" in err


# ---------------------------------------------------------------- differential fuzz


def mutations(rng, o):
    """Apply one random structural mutation; returns a description."""
    choice = rng.randrange(14)
    nodes, members = o["nodes"], o["members"]
    m = rng.choice(members) if members else None
    if choice == 0 and nodes:
        n = rng.choice(nodes)
        k = rng.choice("xyz")
        n[k] = n[k] + D(rng.choice(["0.0001", "0.001", "0.5", "-3", "1e-9", "12000", "-0.0005"]))
        return "nudge node"
    if choice == 1 and m:
        m["section"]["od"] = m["section"]["od"] * D(rng.choice(["0.1", "0.5", "2", "10", "1"]))
        return "scale od"
    if choice == 2 and m:
        m["section"]["wall"] = D(rng.choice(["0.29", "0.3", "12.7", "25", "25.1", "1"]))
        return "set wall"
    if choice == 3 and m and len(m["segments"]) > 1:
        i = rng.randrange(len(m["segments"]) - 1)
        m["segments"][i], m["segments"][i + 1] = m["segments"][i + 1], m["segments"][i]
        return "swap segments"
    if choice == 4 and m and m["segments"]:
        s = rng.choice(m["segments"])
        s["from"], s["to"] = s["to"], s["from"]
        return "flip segment"
    if choice == 5 and len(nodes) > 1:
        nodes[1]["id"] = nodes[0]["id"]
        return "duplicate node id"
    if choice == 6 and len(members) > 1:
        members[1]["id"] = members[0]["id"]
        return "duplicate member id"
    if choice == 7 and m:
        arcs = [s for s in m["segments"] if s["kind"] == "arc"]
        if arcs:
            s = rng.choice(arcs)
            k = rng.choice("xyz")
            s["via"][k] = s["via"][k] + D(rng.choice(["1e-6", "0.01", "5", "-40"]))
            return "move via"
    if choice == 8 and m and m["segments"]:
        s = rng.choice(m["segments"])
        s["to"] = rng.choice(nodes)["id"]
        return "rewire segment"
    if choice == 9 and m and m["segments"]:
        del m["segments"][rng.randrange(len(m["segments"]))]
        return "drop segment"
    if choice == 10 and o.get("wheels"):
        del o["wheels"][rng.randrange(len(o["wheels"]))]
        return "drop wheel"
    if choice == 11 and nodes:
        n = rng.choice(nodes)
        other = rng.choice(nodes)
        n["x"], n["y"], n["z"] = other["x"] + D("0.0005"), other["y"], other["z"]
        return "near-duplicate node"
    if choice == 12 and m:
        m["id"] = rng.choice(["", "has space", "x" * 65, "ok_id", "é"])
        return "member id"
    if choice == 13 and nodes:
        n = rng.choice(nodes)
        n["id"] = rng.choice(["", "N 1", "N/1", "ok", "Ñ"])
        return "node id"
    return "none"


@pytest.mark.parametrize("seed", range(60))
def test_lean_and_python_agree_on_random_corruptions(lean, seed):
    rng = random.Random(1000 + seed)
    base = load(export(framegen.random_frame(seed)))
    for trial in range(8):
        o = copy.deepcopy(base)
        what = [mutations(rng, o) for _ in range(rng.randint(1, 3))]
        text = dump(o)
        lean_ok, py_ok, err = verdicts(lean, text)
        assert lean_ok == py_ok, (seed, trial, what, err, validate_text(text)[1])


@pytest.mark.parametrize("seed", range(40))
def test_lean_and_python_agree_on_byte_fuzz(lean, sample, seed):
    rng = random.Random(seed)
    text = sample
    for _ in range(rng.randint(1, 4)):
        i = rng.randrange(len(text))
        op = rng.randrange(3)
        junk = rng.choice(['"', "{", "}", "[", "]", ",", ":", "0", "-", "e", "1e5", "null", '\\', "é", " ", "x"])
        if op == 0:
            text = text[:i] + text[i + 1:]
        elif op == 1:
            text = text[:i] + junk + text[i:]
        else:
            text = text[:i] + junk + text[i + 1:]
    lean_ok, py_ok, err = verdicts(lean, text)
    assert lean_ok == py_ok, (seed, err, validate_text(text)[1])


@pytest.mark.parametrize("b, ok", [
    ((0, D("0.0005"), 0), False),                    # same x, close in y
    ((D("0.0009"), D("0.0009"), 0), True),           # each gap under tolerance, distance over it
    ((D("0.0007"), D("0.0007"), 0), False),          # distance 0.00098995 mm
    ((D("0.0006"), D("0.0008"), 0), False),          # distance exactly 0.001
    ((D("0.0006"), D("0.0008"), D("0.0000001")), True),
    ((5, 0, 0), True),
])
def test_separation_uses_true_distance(lean, b, ok):
    nodes = [("A", 0, 0, 0), ("B", *b), ("C", 1000, 0, 0)]
    text = dump(mini(nodes, [[L("A", "C")], [L("B", "C")]]))
    (assert_accepted(lean, text) if ok else assert_rejected(lean, text, "within"))


def test_separation_checked_between_all_pairs_not_just_neighbours(lean):
    """Many nodes on one x; the close pair is far apart in the input order."""
    nodes = [(f"N{i}", 0, 100 * i, 0) for i in range(30)] + [("Z", 0, D("2900.0004"), 0), ("E", 1000, 0, 0)]
    text = dump(mini(nodes, [[L(n[0], "E")] for n in nodes[:-1]]))
    assert_rejected(lean, text, 'nodes "N29" and "Z"')


TEMPLATE = {"hip": {"x": D("487.5"), "y": D(0), "z": D(200)},
            "shoulder": {"x": D("172.537"), "y": D(0), "z": D("575.362")},
            "head": {"x": D("100.068"), "y": D(0), "z": D("845.821")}}


def test_driver_template(lean, sample):
    o = load(sample)
    o["driverTemplate"] = copy.deepcopy(TEMPLATE)
    assert_accepted(lean, dump(o))
    o["driverTemplate"]["head"]["z"] = D("10000.001")
    assert_rejected(lean, dump(o), "driverTemplate")
    o = load(sample)
    o["driverTemplate"] = {k: v for k, v in TEMPLATE.items() if k != "head"}
    assert_rejected(lean, dump(o), "$.driverTemplate")
    o["driverTemplate"] = dict(TEMPLATE, neck=TEMPLATE["head"])
    assert_rejected(lean, dump(o), "$.driverTemplate")
    o["driverTemplate"] = [TEMPLATE["hip"]]
    assert_rejected(lean, dump(o), "$.driverTemplate")
