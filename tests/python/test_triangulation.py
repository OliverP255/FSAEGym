"""Triangulation (F.1.17) on the reference frame and its variants: F.6.4.6.b,
F.6.2.3.d, F.6.6.2, F.5.6.2, F.5.6.3 and F.5.9.3.

The reference frame's side impact bay is two quadrilaterals (one diagonal from
near the Main Hoop base to near the Front Hoop top), and its Front Hoop bends are
below the Front Hoop Braces with no node on them, so those rules are
undetermined there; the variants below add the members that close them.
"""

import pytest

import refframe
from test_rules import checker, rule, statuses  # noqa: F401  (fixture)

TRI = ("F.6.4.6.b", "F.6.2.3.d", "F.6.6.2", "F.5.6.2", "F.5.6.3", "F.5.9.3")


def hw(x):
    """Side tube half width at x on the reference frame (vertical Main Hoop)."""
    d = refframe.DEFAULTS
    return d["MH_W"] + (d["FH_W"] - d["MH_W"]) * x / d["X_FH"]


def w_truss():
    """SIW_M from the Main Hoop at the upper side tube to the diagonal's lower end, and SIW_F from the
    diagonal's upper end to the Front Hoop at the lower side tube: four triangles in the side impact bay."""
    d = refframe.DEFAULTS
    zb, zu = d["Z_BASE"], d["Z_USIM"]
    out = []
    for sfx, sg in (("R", -1), ("L", 1)):
        out.append((f"SIW_M_{sfx}", "structural", "C", [(0.0, sg * hw(0), zu), (50.0, sg * hw(50), zb)]))
        out.append((f"SIW_F_{sfx}", "structural", "C", [(950.0, sg * hw(950), zu), (1000.0, sg * hw(1000), zb)]))
    return tuple(out)


def fh_bend_ties():
    """A member from each Front Hoop bend's lower end to the bulkhead top: the bend's end node is then a
    corner of the triangle it, the bulkhead top and the Front Hoop at the upper side tube make."""
    d = refframe.DEFAULTS
    z = d["Z_FH_TOP"] - d["FH_FILLET"]
    return tuple((f"FHT_{sfx}", "structural", "C",
                  [(d["X_FH"], sg * d["FH_W"], z), (d["X_FB"], sg * d["FB_W"], d["Z_FB_TOP"])])
                 for sfx, sg in (("R", -1), ("L", 1)))


@pytest.fixture(scope="module")
def ref(checker):  # noqa: F811
    _, obj, _ = checker(refframe.build())
    return statuses(obj), obj


def test_reference_frame(ref):
    s, obj = ref
    assert {k: s[k] for k in TRI} == {
        "F.6.4.6.b": "undetermined", "F.6.2.3.d": "pass", "F.6.6.2": "pass", "F.5.6.2": "undetermined",
        "F.5.6.3": "undetermined", "F.5.9.3": "pass"}
    found = [f for rr in rule(obj, "F.6.4.6.b")["readings"] for f in rr["findings"]]
    assert len(found) == 2 and all("no split into triangles" in f["detail"] for f in found)
    bends = {f["subject"]: f["verdict"] for rr in rule(obj, "F.5.6.3")["readings"] for f in rr["findings"]}
    assert sum(1 for k in bends if k.startswith("Main Hoop arc")) == 2
    assert all(v == "yes" for k, v in bends.items() if k.startswith("Main Hoop"))
    assert sorted(v for k, v in bends.items() if k.startswith("Front Hoop")) == ["unknown", "unknown"]


def test_w_truss_triangulates_the_side_impact_bay(checker):  # noqa: F811
    _, obj, _ = checker(refframe.build(EXTRA=w_truss()))
    s = statuses(obj)
    assert s["F.6.4.6.b"] == s["F.5.6.2"] == "pass"


def test_bend_ties_triangulate_the_front_hoop_bends(checker):  # noqa: F811
    _, obj, _ = checker(refframe.build(EXTRA=fh_bend_ties()))
    assert statuses(obj)["F.5.6.3"] == "pass"


def test_half_a_w_truss_is_not_enough(checker):  # noqa: F811
    _, obj, _ = checker(refframe.build(EXTRA=w_truss()[:2]))   # right side only
    s = statuses(obj)
    assert s["F.6.4.6.b"] == "undetermined"
    by_side = {f["subject"]: f["verdict"] for rr in rule(obj, "F.6.4.6.b")["readings"] for f in rr["findings"]}
    assert by_side == {"right side": "yes", "left side": "unknown"}


def test_no_bulkhead_diagonal(checker):  # noqa: F811
    _, obj, _ = checker(refframe.build(DROP=("FBS_D_R", "FBS_D_L")))
    s = statuses(obj)
    assert s["F.6.2.3.d"] == "undetermined" and s["F.5.6.2"] == "undetermined"


def test_one_brace_support(checker):  # noqa: F811
    _, obj, _ = checker(refframe.build(DROP=("MHBS_U_L",)))
    assert statuses(obj)["F.6.6.2"] == "undetermined"


@pytest.mark.parametrize("lean,expected", [(100.0, "fail"), (-100.0, "pass"), (0.0, "pass")])
def test_brace_direction_against_lean(checker, lean, expected):  # noqa: F811
    """The braces run rearward to x = -650: allowed for a vertical or rearward-leaning hoop only."""
    _, obj, _ = checker(refframe.build(MH_LEAN_X=lean))
    assert statuses(obj)["F.5.9.3"] == expected
