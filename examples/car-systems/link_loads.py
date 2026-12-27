"""Axial loads in the wishbones, pushrods, tie rods and rear toe links, and the strength of the links.

    python3 examples/car-systems/link_loads.py

Each upright is held by six two-force links, so the six loads follow from the six equations of equilibrium for a
force at the tyre contact patch. Load cases per axle, from the mass and CG of ../car-frame/brakes.py: 1.4 g cornering
(outer wheel), 1.4 g braking, 1.4 g drive (rear only), a 3 g vertical bump, and braking with cornering at the friction
limit. DYNAMIC (ESTIMATE 1.3) covers kerbs and rough ground. Aero is zero (no wings). + tension, - compression, N.
"""
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "car-frame"))
import brakes as B       # noqa: E402
import steering as St    # noqa: E402
import suspension as S   # noqa: E402

G, MU, DYNAMIC = 9.81, B.MU_TYRE, 1.3
TRACK = {k: 2 * a["half_track"] for k, a in S.AXLES.items()}
TOE_IN, TOE_OUT = (-790.0, 282.0, 231.0), (-770.0, 570.0, 196.0)   # rear toe link: 0.1 deg toe change over +-28 mm
E_STEEL, SY = 200000.0, 305.0           # F.3.4.2 steel properties, non-welded
OD, WALL = 15.875, 1.245                # 5/8 x 0.049 in tube
NAMES = ("lower fore", "lower aft", "upper fore", "upper aft", "toe", "pushrod")


def links(axle):
    """(outer point, inner point) of the six links of the left upright, in the order of NAMES."""
    h = S.hard_points(axle)
    lo, up = sorted(h["lower_in"], reverse=True), sorted(h["upper_in"], reverse=True)
    toe = (St.arm_point(), St.R_IN) if axle == "front" else (TOE_OUT, TOE_IN)
    # the pushrod bracket is on the lower wishbone close to its ball joint: taken as acting at the ball joint
    rocker = S.damper_geometry(axle, S.dampers()[axle]["rd"])[3]
    return [(h["lower_bj"], lo[0]), (h["lower_bj"], lo[1]), (h["upper_bj"], up[0]), (h["upper_bj"], up[1]), toe,
            (h["lower_bj"], rocker)]


def cases(axle):
    """Contact patch forces (Fx, Fy, Fz) on the left wheel."""
    c = B.lock()
    m, h, wb, rear = c["mass"], c["cg_h"], c["wb"], c["rear"]
    share = rear if axle == "rear" else 1 - rear
    static = m * G * share / 2
    long = m * G * MU * h / wb / 2                       # per wheel, 1.4 g fore-aft
    lat = m * G * MU * h * share / TRACK[axle]           # each axle carries its own share of the roll moment
    fore = -1 if axle == "rear" else 1
    out = {"cornering, outer": (0.0, -MU * (static + lat), static + lat), "braking": (-MU * (static + fore * long), 0.0, static + fore * long),
           "3 g bump": (0.0, 0.0, 3 * static)}
    if axle == "rear":
        out["drive"] = (MU * (static + long), 0.0, static + long)
    n = static + 0.7 * lat + 0.7 * fore * long
    out["braking and cornering"] = (-0.707 * MU * n, -0.707 * MU * n, n)
    return {k: tuple(DYNAMIC * f for f in v) for k, v in out.items()}


def load_point(axle, case):
    """Where the tyre force acts on the upright. Braking torque passes through the caliper into the upright, so the force
    acts at the contact patch; driving torque passes through the half shaft, so the force acts at the wheel's axis."""
    w = S.hard_points(axle)["wheel"]
    return np.array([w[0], w[1], w[2] if case == "drive" else 0.0])


def solve(axle):
    """name -> (most compressive, most tensile) load."""
    L = links(axle)
    A = []
    for p, q in L:
        u = np.subtract(q, p) / math.dist(p, q)
        A.append(np.r_[u, np.cross(p, u)])
    A = np.array(A).T
    f = np.array([np.linalg.solve(A, -np.r_[F, np.cross(load_point(axle, n), F)]) for n, F in cases(axle).items()])
    return {n: (min(0.0, f[:, i].min()), max(0.0, f[:, i].max())) for i, n in enumerate(NAMES)}


def strength(length):
    """Euler buckling load (pinned ends) and yield load of one link, N."""
    d = OD - 2 * WALL
    return math.pi ** 2 * E_STEEL * math.pi / 64 * (OD ** 4 - d ** 4) / length ** 2, SY * math.pi / 4 * (OD ** 2 - d ** 2)


if __name__ == "__main__":
    for axle in ("front", "rear"):
        for (n, (c, t)), (p, q) in zip(solve(axle).items(), links(axle)):
            pcr, py = strength(math.dist(p, q))
            print(f"{axle:5s} {n:10s} length {math.dist(p, q):5.0f}  compression {c:7.0f}  tension {t:6.0f}  "
                  f"safety: buckling {pcr / max(1, -c):5.1f}, yield {py / max(-c, t, 1):5.1f}")
