"""systems-check: V.1.4.3, nothing but the tyres touches the track. The expected heights are worked out here from the travel."""

import copy
import random

import pytest

from test_layout_frame import frame, layout, travel_suspension   # noqa: F401
from test_layout_frame import rule
from test_systems import check, status                          # noqa: F401

GOOD = {"tyreFlattenMm": 10, "flexMm": 5, "touchingDevices": False}


@pytest.fixture(scope="session")
def contact(check, layout, frame):
    def go(box=None, ground=GOOD, bump=25, droop=25, suspension=True, **change):
        lay = copy.deepcopy(layout)
        if box:
            lay["boxes"]["skid"] = {"min": list(box[0]), "max": list(box[1]), "role": "other"}
        g = {k: v for k, v in {**(ground or {}), **change}.items() if v is not None}
        code, obj, err = check([], lay, frame, {"groundClearance": g} if g else {}, travel_suspension(bump, droop) if suspension else None)
        assert obj is not None, err
        r = rule(obj, "V.1.4.3")
        found = [f for rr in r["readings"] for f in rr["findings"]]
        verdicts = {f["verdict"] for f in found}
        want = "no" if r["status"] == "fail" else "yes" if verdicts == {"yes"} else "unknown"
        return r["status"], want, " ".join(f["subject"] for f in found if f["verdict"] != "yes")
    return go


def pad(z):
    """A block under the middle of the car, where the body can come down by the bump travel at most."""
    return (800, -20, z), (840, 20, z + 5)


def test_the_reference_shape_is_clear(contact):
    assert contact()[1] == "yes"


def test_passes_fails_and_the_flex_between(contact):
    """35 mm of travel and tyre: past 40 is clear with the flex, up to 35 touches, and between only the flex reaches the ground."""
    for z, want in ((41, "yes"), (39.5, "unknown"), (35.5, "unknown"), (35, "no"), (20, "no"), (0, "no"), (-3, "no")):
        # the block is off the middle of the wheelbase, so pitch cannot lower it more than heave
        assert contact(pad(z))[1] == want, z


def test_a_skirt_fails(contact):
    assert contact(((400, 500, 1), (1200, 503, 100)))[1] == "no"
    assert contact(touchingDevices=True)[1] == "no"
    assert contact(touchingDevices=None)[1] == "unknown"


def test_missing_data(contact):
    for change in ({"tyreFlattenMm": None}, {"flexMm": None}, {"touchingDevices": None}):
        assert contact(pad(60), **change)[1] == "unknown", change
        assert contact(pad(20), **change)[1] == "no", change      # the bump travel alone brings it down
    assert contact(pad(60), suspension=False)[1] == "unknown"
    assert contact(pad(20), suspension=False)[1] == "unknown"
    assert contact(pad(0), suspension=False)[1] == "no"           # touches at rest
    assert contact(pad(30), tyreFlattenMm=None)[1] == "unknown"   # only a flatter tyre brings it down


def test_bad_values(check, layout, frame):
    for g in ({"flexMm": -1}, {"tyreFlattenMm": -0.1}, {"touchingDevices": "no"}):
        code, obj, err = check([], layout, frame, {"groundClearance": g})
        assert code == 3 and "groundClearance" in err


def test_pitch_and_roll_at_an_overhang(contact, layout):
    """At random corners of the car, the greatest drop over the poses, found by trying them, is where the verdict changes."""
    w = {p: layout["wheels"][p]["center"] for p in ("FL", "FR", "RL", "RR")}
    assert w["FL"][1] == -w["FR"][1] and w["RL"][1] == -w["RR"][1]
    rng = random.Random(3)
    for _ in range(8):
        x, y = rng.choice([w["FL"][0] + 250, w["RL"][0] - 250, 700]), rng.choice([-300, 0, 300])
        bump, droop, flat = rng.randint(5, 40), rng.randint(0, 40), rng.randint(0, 15)
        best = -1e9
        # drops at three wheels fix the pose; the fourth must be in its travel
        ends = (bump + flat, -droop)
        yf, yr = w["FL"][1], w["RL"][1]
        for hf in ends:
            for hg in ends:
                for k in range(201):
                    rl = -droop + k / 200 * (bump + flat + droop)
                    c = (hf - hg) / (2 * yf)
                    rr = rl - 2 * yr * c
                    if -droop - 1e-9 <= rr <= bump + flat + 1e-9:
                        mf, mr = (hf + hg) / 2, (rl + rr) / 2
                        best = max(best, mr + (mf - mr) * (x - w["RL"][0]) / (w["FL"][0] - w["RL"][0]) + c * y)
        # the checker takes the box's bottom down to a whole mm for a yes
        for dz, want in ((1.1, "yes"), (-0.6, "no")):
            z = best + dz
            got = contact(((x - 0.01, y - 0.01, z), (x + 0.01, y + 0.01, z + 5)), bump=bump, droop=droop, tyreFlattenMm=flat, flexMm=0)
            assert got[1] == want or (want == "yes" and "skid" not in got[2]), (x, y, z, bump, droop, flat, got)


def test_no_data(status):
    assert status("V.1.4.3") in ("undetermined", "needs_evidence")
