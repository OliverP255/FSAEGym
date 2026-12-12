"""F.6.2.3.a-c (Front Bulkhead supports), F.6.3.5, F.6.5.2 and F.5.2.3 on the
reference frame and variants that move one support member or bend one tube."""

import pytest

import refframe
from test_rules import checker, rule, statuses  # noqa: F401  (fixture)

RULES = ("F.6.2.3.a", "F.6.2.3.b", "F.6.2.3.c", "F.6.3.5", "F.6.5.2", "F.5.2.3")
D = refframe.DEFAULTS


def hw(x):
    return D["MH_W"] + (D["FH_W"] - D["MH_W"]) * x / D["X_FH"]


def replace(name, role, front_z, rear_z):
    """Replace both sides' `name` with a member from the bulkhead side at `front_z` to the Front Hoop at `rear_z`."""
    extra = tuple((f"{name}2_{sfx}", role, "C",
                   [(D["X_FB"], sg * D["FB_W"], front_z), (D["X_FH"], sg * hw(D["X_FH"]), rear_z)])
                  for sfx, sg in (("R", -1), ("L", 1)))
    return dict(DROP=(f"{name}_R", f"{name}_L"), EXTRA=extra)


def test_reference_frame(checker):  # noqa: F811
    _, obj, _ = checker(refframe.build())
    assert {k: statuses(obj)[k] for k in RULES} == {k: "pass" for k in RULES}


def test_upper_support_70_mm_below_the_bulkhead_top(checker):  # noqa: F811
    _, obj, _ = checker(refframe.build(**replace("FBS_U", "frontBulkheadSupport", D["Z_FB_TOP"] - 70, D["Z_USIM"])))
    assert statuses(obj)["F.6.2.3.a"] == "fail"


def test_upper_support_130_mm_above_the_side_impact_top(checker):  # noqa: F811
    """Above the side impact member by more than 100 mm: the extra bracing branch applies, not formalised."""
    _, obj, _ = checker(refframe.build(**replace("FBS_U", "frontBulkheadSupport", D["Z_FB_TOP"], D["Z_USIM"] + 130)))
    s = statuses(obj)
    assert s["F.6.2.3.b"] == "undetermined" and s["F.6.2.3.a"] == "pass"


def test_lower_support_off_the_hoop_base(checker):  # noqa: F811
    _, obj, _ = checker(refframe.build(**replace("FBS_L", "frontBulkheadSupport", D["Z_BASE"], D["Z_BASE"] + 50)))
    assert statuses(obj)["F.6.2.3.c"] == "fail"


def test_a_bent_tube(checker):  # noqa: F811
    """A structural tube with a kink: its support tube (a to c) is not formalised, so undetermined."""
    bent = (("BENT", "structural", "C", [(-650.0, -210.0, 260.0), (-650.0, 0.0, 300.0), (-650.0, 210.0, 260.0)], 100.0),)
    _, obj, _ = checker(refframe.build(DROP=("REAR_X",), EXTRA=bent))
    s = statuses(obj)
    assert s["F.5.2.3"] == "undetermined"
    (f,) = [f for rr in rule(obj, "F.5.2.3")["readings"] for f in rr["findings"]]
    assert f["subject"] == "BENT"
