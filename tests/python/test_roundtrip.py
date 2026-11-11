"""Fusion model -> exporter -> design.json -> Lean. What Lean parses must be
exactly what the exporter meant, number for number."""

import json
import random

import pytest

import framegen
from fsae_export import fusion_adapter
from fsae_export.core import build_design
from fsae_export.validate import validate_text
from helpers import STAMP, expected_canonical, export, lean_canonical


def test_sample_frame_round_trip(lean):
    fb = framegen.sample_frame()
    text = export(fb)
    design, _ = build_design(fusion_adapter.collect(fb.design), exported_at=STAMP)
    assert lean_canonical(lean, text) == expected_canonical(design)
    code, out, err = lean(text)
    assert code == 0 and out.startswith("OK: 36 nodes, 27 members (46 segments, 8 arcs), 4 wheels"), (out, err)


def test_sample_frame_values():
    """Spot-check the sample against numbers worked out by hand."""
    fb = framegen.sample_frame()
    d, _ = build_design(fusion_adapter.collect(fb.design), exported_at=STAMP)
    by_id = {m.id: m for m in d.members}
    mh = by_id["MH"]
    kinds = [s.kind for s in mh.segments]
    # left vertical split twice, 4 bends, right vertical unsplit
    assert kinds == ["line", "line", "line", "arc", "line", "arc", "line", "arc", "line", "arc", "line"]
    pos = {n.id: tuple(str(c) for c in n.pos) for n in d.nodes}
    first, last = mh.segments[0].start, mh.segments[-1].stop
    assert {pos[d.nodes[first].id], pos[d.nodes[last].id]} == {("0", "-250", "50"), ("0", "250", "50")}
    assert str(mh.od) == "25.4" and str(mh.wall) == "2.4"
    assert d.wheels[0].position == "FL" and str(d.wheels[0].radius) == "228.6"
    assert str(d.steering_wheel.outer_radius) == "135"
    assert d.powertrain == "IC" and d.construction == "tubeFrame"


@pytest.mark.parametrize("seed", range(150))
def test_random_frames_round_trip(lean, seed):
    fb = framegen.random_frame(seed)
    raw = fusion_adapter.collect(fb.design)
    design, _ = build_design(raw, exported_at=STAMP)
    text = export(fb)
    assert validate_text(text)[1] == []
    assert lean_canonical(lean, text) == expected_canonical(design)


@pytest.mark.parametrize("seed", range(40))
def test_export_is_deterministic(seed):
    """Same model, different entity order and sketch-curve directions: same text."""
    fb = framegen.random_frame(seed)
    raw = fusion_adapter.collect(fb.design)
    rng = random.Random(seed)
    texts = set()
    for _ in range(5):
        rng.shuffle(raw.entities)
        from fsae_export.core import export_text
        texts.add(export_text(raw, exported_at=STAMP)[0])
    assert len(texts) == 1


def _build(seed, reverse_all):
    if not reverse_all:
        return framegen.random_frame(seed)
    orig = framegen.FrameBuilder.tube

    def tube_all_reversed(self, *args, **kw):
        kw["reverse"] = [True] * 64
        return orig(self, *args, **kw)
    framegen.FrameBuilder.tube = tube_all_reversed
    try:
        return framegen.random_frame(seed)
    finally:
        framegen.FrameBuilder.tube = orig


@pytest.mark.parametrize("seed", range(30))
def test_reversed_curves_give_the_same_design(seed):
    """Drawing every curve the other way round must give the same nodes, members
    and segment order. Only arc `via` points may move, and only by float noise
    (Fusion evaluates the reversed arc's midpoint from the other end)."""
    from decimal import Decimal
    a, b = (json.loads(export(_build(seed, r)), parse_float=Decimal) for r in (False, True))
    assert a["nodes"] == b["nodes"]
    assert len(a["members"]) == len(b["members"])
    for ma, mb in zip(a["members"], b["members"]):
        ma, mb = dict(ma), dict(mb)
        ma.pop("sourceIds", None), mb.pop("sourceIds", None)
        sa, sb = ma.pop("segments"), mb.pop("segments")
        assert ma == mb
        assert len(sa) == len(sb)
        for x, y in zip(sa, sb):
            x, y = dict(x), dict(y)
            vx, vy = x.pop("via", None), y.pop("via", None)
            assert x == y
            if vx is not None:
                assert max(abs(vx[k] - vy[k]) for k in "xyz") < Decimal("1e-9")
