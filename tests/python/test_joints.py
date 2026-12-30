"""Tube-end-to-tube diagnostics (exporter policy; Lean does not run these)."""

import os
from decimal import Decimal as D

import pytest

from fsae_export.joints import joint_problems, joint_report
from fsae_export.validate import validate_text
from jsontext import dump
from test_lean_checker import A, L, mini

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))


def design(nodes, members, od="25.4"):
    d, problems = validate_text(dump(mini(nodes, members, od=od)))
    assert problems == []
    return d


def tee(dy):
    """M0 along x; M1 from (500, dy, 0) up to (500, 500, 0)."""
    return design([("A", 0, 0, 0), ("B", 1000, 0, 0), ("C", 500, dy, 0), ("E", 500, 500, 0)],
                  [[L("A", "B")], [L("C", "E")]])


@pytest.mark.parametrize("dy, kind", [
    (D(0), "on"), (D("0.001"), "on"), (D("0.0010001"), "near-miss"), (D("0.5"), "near-miss"), (D(1), "near-miss"),
    (D("1.0001"), "offset"), (D("25.4"), "offset"), (D("25.4001"), "free"), (D(-3), "offset"),
])
def test_end_near_a_line(dy, kind):
    r = [x for x in joint_report(tee(dy)) if x.member == "M1" and x.end == "start"]
    assert len(r) == 1 and r[0].kind == kind, r


def test_messages():
    errors, warnings = joint_problems(tee(D("0.3")))
    assert errors == ['member "M1" start (node C) is 0.3000 mm from the centreline of "M0": move it onto the '
                      'centreline (within 0.001 mm) or clear of it']
    errors, warnings = joint_problems(tee(D(3)))
    assert errors == [] and any('touches "M0" but is 3.0000 mm off its centreline' in w for w in warnings)


def test_shared_nodes_are_not_reported():
    d = design([("A", 0, 0, 0), ("B", 1000, 0, 0), ("C", 1000, 500, 0)], [[L("A", "B")], [L("B", "C")]])
    assert {(r.member, r.end) for r in joint_report(d)} == {("M0", "start"), ("M1", "end")}
    assert all(r.kind == "free" for r in joint_report(d))


def test_end_beyond_a_line_end_uses_the_endpoint():
    d = design([("A", 0, 0, 0), ("B", 1000, 0, 0), ("C", 1003, 0, 0), ("E", 1003, 500, 0)],
               [[L("A", "B")], [L("C", "E")]])
    r = [x for x in joint_report(d) if x.member == "M1" and x.end == "start"][0]
    assert r.kind == "offset" and abs(r.distance - 3) < 1e-9


def fillet_design(end):
    r = 100
    via = (D(1000) + D(r) * D(3) / D(5), D(r) - D(r) * D(4) / D(5), 0)
    nodes = [("A", 0, 0, 0), ("T1", 1000, 0, 0), ("T2", 1100, 100, 0), ("B", 1100, 1000, 0),
             ("C", *end), ("E", 1500, -500, 0)]
    return design(nodes, [[L("A", "T1"), A("T1", via, "T2"), L("T2", "B")], [L("C", "E")]])


@pytest.mark.parametrize("end, kind", [
    ((D(1000) + D(60), D(20), 0), "on"),          # on the fillet arc (3-4-5 point)
    ((D(1000) + D(60), D("20.5"), 0), "near-miss"),
    ((D(1000) + D(60), D(25), 0), "offset"),
    ((D(1000) + D(60), D(-30), 0), "free"),
])
def test_end_near_an_arc(end, kind):
    r = [x for x in joint_report(fillet_design(end)) if x.member == "M1" and x.end == "start"]
    assert r[0].kind == kind, r


def test_sample_frame_has_no_joint_warnings():
    d, _ = validate_text(open(os.path.join(ROOT, "reference_car", "sample-frame.json")).read())
    assert joint_problems(d) == ([], [])


def test_diagonals_off_the_lower_tubes(lean):
    """The mistake in an AI agent's first frame: valid for Lean, but the
    side-impact diagonals' lower ends are 2.5 mm (laterally) off the lower
    side-impact tubes. Reproduced on the reference frame."""
    import refframe
    text = refframe.build(SID_LOW_OFFSET=2.5)
    code, out, err = lean(text)
    assert code == 0, err
    d, _ = validate_text(text)
    errors, warnings = joint_problems(d)
    assert errors == []
    assert len(warnings) == 2
    assert all(("SID_L" in w and '"SIL_L"' in w) or ("SID_R" in w and '"SIL_R"' in w) for w in warnings)
    assert all("2.4969 mm off its centreline" in w for w in warnings)
