"""Pure-Python parts of the drawing helpers: tube planning and size presets."""

import math
import os
import re
from decimal import Decimal, getcontext

import pytest

from fsae_export import contract as C
from fsae_export.tubeplan import Arc, DrawError, Line, plan_circle, plan_tube

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))


# ---------------------------------------------------------------- plan_tube


def test_straight_tube():
    p = plan_tube([(0, 0, 0), (1000, 0, 0)])
    assert [type(x) for x in p.pieces] == [Line]
    assert p.normal == pytest.approx((0, -1, 0)) or p.normal == pytest.approx((0, 1, 0))


def test_collinear_split_points_need_no_fillet():
    p = plan_tube([(0, 0, 0), (300, 0, 0), (1000, 0, 0)])
    assert [type(x) for x in p.pieces] == [Line, Line]
    p = plan_tube([(0, 0, 0), (300, 0, 0), (1000, 0, 0)], 50)  # one radius: collinear points skipped
    assert p.radii == [None]


def test_hoop_with_two_fillets_matches_hand_calculation():
    p = plan_tube([(0, -250, 100), (0, -250, 1150), (0, 250, 1150), (0, 250, 100)], 100)
    kinds = [type(x).__name__ for x in p.pieces]
    assert kinds == ["Line", "Arc", "Line", "Arc", "Line"]
    a1 = p.pieces[1]
    assert a1.start == pytest.approx((0, -250, 1050))
    assert a1.end == pytest.approx((0, -150, 1150))
    assert a1.center == pytest.approx((0, -150, 1050))
    h = 100 / math.sqrt(2)
    assert a1.via == pytest.approx((0, -150 - h, 1050 + h))


def test_tilted_bend():
    p = plan_tube([(100, 0, 0), (400, 300, 200), (700, 300, 600)], 80)
    arc = p.pieces[1]
    assert math.dist(arc.via, arc.center) == pytest.approx(80)
    assert math.dist(arc.start, arc.center) == pytest.approx(80)
    # tangent: radius at the tangent point is perpendicular to the incoming leg
    d_in = [b - a for a, b in zip((100, 0, 0), (400, 300, 200))]
    r = [s - c for s, c in zip(arc.start, arc.center)]
    assert sum(x * y for x, y in zip(d_in, r)) == pytest.approx(0, abs=1e-9)


@pytest.mark.parametrize("points, fillets, msg", [
    ([(0, 0, 0)], None, "at least two points"),
    ([(0, 0, 0), (0, 0, 0)], None, "points 0 and 1 are the same point"),
    ([(0, 0, 0), (1, 2)], None, "three finite numbers"),
    ([(0, 0, 0), (1, 2, float("nan"))], None, "three finite numbers"),
    ([(0, 0, 0), (20000, 0, 0)], None, "points are in millimetres"),
    ([(0, 0, 0), (500, 0, 0), (500, 500, 0)], None, "turns 90.000 degrees at point 1 with no fillet"),
    ([(0, 0, 0), (500, 0, 0), (500, 500, 0)], [None], "turns 90.000 degrees"),
    ([(0, 0, 0), (500, 0, 0), (0, 0, 0)], 10, "doubles back"),
    ([(0, 0, 0), (500, 0, 0), (500, 500, 0)], [10, 10], "one fillet radius per interior point"),
    ([(0, 0, 0), (500, 0, 0), (1000, 0, 0)], [10], "on a straight line"),
    ([(0, 0, 0), (500, 0, 0), (500, 500, 0)], [-5], "positive number of mm"),
    ([(0, 0, 0), (500, 0, 0), (500, 500, 0)], [True], "positive number of mm"),
    ([(0, 0, 0), (100, 0, 0), (100, 100, 0)], 100, "need 100.000 mm of straight tube"),
    ([(0, 0, 0), (500, 0, 0), (500, 500, 0), (500, 500, 500)], 50, "must lie in one plane"),
])
def test_plan_errors(points, fillets, msg):
    with pytest.raises(DrawError) as e:
        plan_tube(points, fillets)
    assert msg in str(e.value)


def test_fillets_that_just_fit():
    plan_tube([(0, 0, 0), (100.02, 0, 0), (100.02, 500, 0)], 100)  # leaves 0.02 mm of straight
    with pytest.raises(DrawError):
        plan_tube([(0, 0, 0), (100.005, 0, 0), (100.005, 500, 0)], 100)


def test_non_planar_tube_is_fine_without_bends():
    plan_tube([(0, 0, 0), (100, 0, 0), (200, 0, 0)])


@pytest.mark.parametrize("args", [((0, 0, 0), (0, 0, 0), 10), ((0, 0, 0), (0, 0, 1), 0),
                                  ((0, 0, 0), (0, 0, 1), -1), ((0, 0, 0), "up", 5)])
def test_plan_circle_errors(args):
    with pytest.raises(DrawError):
        plan_circle(*args)


# ---------------------------------------------------------------- sizes

getcontext().prec = 50
PI = Decimal("3.14159265358979323846264338327950288419716939937510")


def tube_props(od, wall):
    od, wall = Decimal(od), Decimal(wall)
    i = od - 2 * wall
    return PI / 64 * (od ** 4 - i ** 4), PI / 4 * (od ** 2 - i ** 2)


@pytest.mark.parametrize("size", ["A", "B", "C", "D"])
def test_presets_meet_f341(size):
    od, wall = C.SIZE_PRESETS[size]
    I, A = tube_props(od, wall)
    mi, ma, mod, mw = C.SIZE_MINIMUMS[size]
    assert I >= mi and A >= ma and Decimal(od) >= Decimal(mod.numerator) / mod.denominator
    assert Decimal(wall) >= Decimal(mw.numerator) / mw.denominator


def test_rulebook_example_sizes_that_fail():
    """Why the presets don't copy F.3.4.1's 'example sizes' column."""
    I, _ = tube_props("25.4", "1.6")
    assert I < 8509                                  # Size B metric example
    assert Decimal("1.375") * Decimal("25.4") < 35   # Size D inch example OD


@pytest.mark.parametrize("role, size, bent, want", [
    ("mainHoop", None, False, ("25.4", "2.4")),
    ("mainHoop", "auto", False, ("25.4", "2.4")),
    ("frontBulkheadSupport", None, False, ("25.4", "1.25")),
    ("sideImpactUpper", None, False, ("25.4", "1.65")),
    ("sideImpactUpper", None, True, ("35", "1.2")),
    ("structural", "A", False, ("25.4", "2.4")),
])
def test_section_for(role, size, bent, want):
    assert C.section_for(role, "steel", "round", size, None, None, bent) == want


@pytest.mark.parametrize("kw, msg", [
    (dict(role="nonStructural"), "has no required size"),
    (dict(role="mainHoop", material="aluminum"), "for round aluminum"),
    (dict(role="mainHoop", shape="square"), "for square steel"),
    (dict(role="mainHoop", size="E"), "size must be one of"),
    (dict(role="mainHoop", od_mm=25.4), "give both od_mm and wall_mm"),
    (dict(role="mainHoop", size="A", od_mm=25.4, wall_mm=2.4), "not both"),
    (dict(role="mainHoop", od_mm="1e3", wall_mm=2), "not a plain decimal"),
])
def test_section_for_errors(kw, msg):
    args = dict(role="mainHoop", material="steel", shape="round", size=None, od_mm=None, wall_mm=None)
    args.update(kw)
    with pytest.raises(ValueError) as e:
        C.section_for(args["role"], args["material"], args["shape"], args["size"], args["od_mm"], args["wall_mm"])
    assert msg in str(e.value)


def test_explicit_section_passes_through():
    assert C.section_for("nonStructural", "aluminum", "square", None, 20, "1.5") == ("20", "1.5")


def test_role_rows_match_lean():
    src = open(os.path.join(ROOT, "Chassis", "Design.lean"), encoding="utf-8").read()
    body = src.split("def Role.f321Row")[1].split("\ndef ")[0]
    lean = {}
    for m in re.finditer(r"\| \.(\w+) => (some '(\w)'|none)", body):
        lean[m.group(1)] = m.group(3)
    assert lean == C.ROLE_F321_ROW
