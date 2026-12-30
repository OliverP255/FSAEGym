"""Oblique sight lines from the driver to fuel, oil and coolant parts, past the firewalls (T.1.8.1, T.1.8.2).

    python3 reference_car/car-layout/sight_lines.py

layout-check follows fore-aft lines only. Here random straight lines join points on the driver (below 100 mm above the
helmet's bottom, T.1.8.2) to points on the surface of each
listed part, and on the fuel, coolant and vent lines of car-systems/systems.json; a line is blocked by a firewall or floor box.
It is a sampling check, not a proof. The driver is drawn round the 95th percentile template: trunk and legs 400 mm wide,
shoulders and arms 520 mm, helmet 300 mm (ESTIMATE).
"""
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROLES = {"engine", "fuelSystem", "coolant", "catchCan"}
SYSTEMS = {"fuelSupply", "fuelReturn", "fuelVent", "coolant", "coolantVent", "oilVent"}
N = 60000


def hits(lo, hi, P, Q):
    """Whether each segment P-Q meets the box."""
    d = Q - P
    with np.errstate(divide="ignore", invalid="ignore"):
        a, b = (lo - P) / d, (hi - P) / d
    t0, t1 = np.nanmax(np.minimum(a, b), axis=1), np.nanmin(np.maximum(a, b), axis=1)
    return (t0 <= t1) & (t1 >= 0) & (t0 <= 1)


def main():
    lay = json.load(open(os.path.join(HERE, "layout.json")))
    (hx, hz), (sx, sz), (dx, dz) = (lay["driver95"][k] for k in ("hips", "shoulder", "head"))
    top = dz - 150 + 100                                   # helmet circle radius 150: its bottom, plus 100 mm
    rng = np.random.default_rng(1)
    t = rng.random((N, 1))
    torso = np.c_[hx + t * (sx - hx), t * 0, hz + t * (sz - hz)] + rng.uniform((-100, -200, -100), (100, 200, 100), (N, 3))
    neck = np.c_[sx + t * (dx - sx), t * 0, sz + t * (top - sz)] + rng.uniform((-100, -150, 0), (100, 150, 0), (N, 3))
    legs = np.c_[hx + t * 915, t * 0, hz + t * 40] + rng.uniform((-50, -200, -60), (0, 200, 200), (N, 3))
    (wx, _, wz) = lay["points"]["steering wheel centre"]["at"]
    arms = np.c_[sx + t * (wx - sx), t * 0, sz + t * (wz - sz)] + rng.uniform((-60, -260, -130), (60, 260, 80), (N, 3))
    helmet = np.array([dx, 0.0, dz]) + rng.uniform((-150, -150, -150), (150, 150, 150), (N, 3))
    helmet = helmet[(helmet[:, 0] - dx) ** 2 + (helmet[:, 2] - dz) ** 2 <= 150 ** 2]
    driver = np.vstack([torso, neck, legs, arms, helmet])
    # in the compartment: ahead of the seat back firewall, or above the shelf behind it; inside the frame's width
    driver = driver[(driver[:, 2] <= top) & (driver[:, 2] >= 50) & ((driver[:, 0] > 177) | (driver[:, 2] > 412))]
    walls = [(np.array(b["min"], float), np.array(b["max"], float)) for b in lay["boxes"].values() if b["role"] in ("firewall", "floorCloseout")]
    parts = {}
    for name, b in lay["boxes"].items():
        if b["role"] in ROLES:
            lo, hi = np.array(b["min"], float), np.array(b["max"], float)
            Q = rng.uniform(lo, hi, (len(driver), 3))
            face = rng.integers(0, 3, len(Q))
            Q[np.arange(len(Q)), face] = np.where(rng.random(len(Q)) < 0.5, lo[face], hi[face])
            parts[name] = Q
    for k in json.load(open(os.path.join(HERE, "..", "car-systems", "systems.json")))["lines"]:
        if k["system"] in SYSTEMS:
            p = np.array(k["path"], float)
            i, u = rng.integers(0, len(p) - 1, len(driver)), rng.random((len(driver), 1))
            off = rng.normal(size=(len(driver), 3))
            parts["line: " + k["id"]] = p[i] + u * (p[i + 1] - p[i]) + off / np.linalg.norm(off, axis=1)[:, None] * k["odMm"] / 2
    bad = 0
    for name, Q in parts.items():
        seen = ~np.any([hits(a, c, driver, Q) for a, c in walls], axis=0)
        bad += seen.any()
        print(f"{name:32s} {'visible on %.2f%% of lines, e.g. %s -> %s' % (100 * seen.mean(), driver[seen][0].round(), Q[seen][0].round()) if seen.any() else 'hidden'}")
        if seen.any():
            print("     from x %s y %s z %s; to y %s z %s" % tuple(f"{v.min():.0f}..{v.max():.0f}" for v in (*driver[seen].T, *Q[seen].T[1:])))
    print(f"{bad} of the parts can be seen past the firewalls")


if __name__ == "__main__":
    main()
