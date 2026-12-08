"""Suspension hard points for the USD 20,000 car, on the frame of frame.py.

    python3 examples/car-frame/suspension.py      # hard points, static geometry, camber in bump

Double wishbones front and rear. Each inboard pick-up is on a frame tube, at a chosen x and a tab
height above its centreline, so a frame change moves it. Ball
joints sit inside the 10 in rim. mm; x forward, y left, z up; left side shown (right mirrors).

The targets are inputs/estimates_design.csv: E-RCF 35, E-RCR 55 (roll centre heights), E-KPI 5,
E-CASTER 5, E-TRAVEL 28 (bump and rebound each). Static camber (E-CAMBF, E-CAMBR) is set by the
upright, not the pick-ups. The kinematics are a front-view (2D) estimate: each arm swings in the
plane of its axis' projection; good to about a degree, not a substitute for a 3D solver. Dampers,
pushrods, rockers and toe links are not placed yet.

No rule here is checked: V.3.1.1 (50 mm usable travel) and V.3.2 are not formalised.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import frame  # noqa: E402

LAY = frame.layout()
R_TYRE = LAY["wheels"]["FL"]["radius"]

# Ball joints: (x offset from the axle, y inboard of the wheel centre plane, z). Layout choices, inside
# the 10 in rim (ESTIMATE 115 mm usable radius from the wheel centre). Pick-ups: (member, x offset from
# the axle, tab height above the tube centreline; tabs are ESTIMATE welded clevis brackets).
T5 = math.tan(math.radians(5.0))       # E-KPI and E-CASTER: the upper ball joint inboard of and behind the lower
AXLES = {
    "front": dict(x=LAY["wheels"]["FL"]["center"][0], half_track=LAY["wheels"]["FL"]["center"][1],
                  lower_bj=(0.0, 45.0, 100.0), upper_bj=(-193 * T5, 45.0 + 193 * T5, 293.0),
                  lower=(("FBS_L_L", -150.0, 25.0), ("FBS_L_L", 150.0, 25.0)),
                  upper=(("FSU_L", -150.0, 0.0), ("FSU_L", 70.0, 0.0)),        # FSU ends at x 1240.6
                  target=dict(rc=35.0, kpi=5.0, caster=5.0)),
    "rear": dict(x=LAY["wheels"]["RL"]["center"][0], half_track=LAY["wheels"]["RL"]["center"][1],
                 lower_bj=(0.0, 45.0, 105.0), upper_bj=(0.0, 55.0, 302.0),
                 lower=(("RL_L", 120.0, 35.0), ("RL_L", -120.0, 35.0)),
                 upper=(("MHBS_U_L", 120.0, 0.0), ("MHBS_U_L", -120.0, 0.0)),
                 target=dict(rc=55.0, kpi=None, caster=None)),
}
TRAVEL = 28.0       # E-TRAVEL


def member_line(mid):
    m = next(m for m in frame.members() if m[0] == mid)
    pts = m[3]
    if len(pts) != 2:
        raise ValueError(f"{mid} is not one straight tube")
    return pts


def on_member(mid, x, tab=0.0):
    """The pick-up at fore-aft position x on straight member `mid`, `tab` mm above its centreline."""
    a, b = member_line(mid)
    t = (x - a[0]) / (b[0] - a[0])
    if not 0 < t < 1:
        raise ValueError(f"x {x} is off member {mid}")
    p = [a[k] + t * (b[k] - a[k]) for k in range(3)]
    p[2] += tab
    return tuple(p)


def hard_points(name):
    ax = AXLES[name]
    x0, yw = ax["x"], ax["half_track"]

    def bj(o):
        return (x0 + o[0], yw - o[1], o[2])
    return {
        "lower_in": [on_member(m, x0 + dx, tab) for m, dx, tab in ax["lower"]],
        "upper_in": [on_member(m, x0 + dx, tab) for m, dx, tab in ax["upper"]],
        "lower_bj": bj(ax["lower_bj"]), "upper_bj": bj(ax["upper_bj"]),
        "wheel": (x0, yw, R_TYRE),
    }


def axis_at(p, q, x):
    """(y, z) of the pivot axis p-q at fore-aft position x."""
    t = (x - p[0]) / (q[0] - p[0])
    return (p[1] + t * (q[1] - p[1]), p[2] + t * (q[2] - p[2]))


def intersect(a1, a2, b1, b2):
    (x1, y1), (x2, y2), (x3, y3), (x4, y4) = a1, a2, b1, b2
    d = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
    if abs(d) < 1e-12:
        return None
    t = ((x1 - x3) * (y3 - y4) - (y1 - y3) * (x3 - x4)) / d
    return (x1 + t * (x2 - x1), y1 + t * (y2 - y1))


def front_view(h):
    """Front-view (y, z) points: inboard pivots projected at the ball joints' x."""
    lb, ub = h["lower_bj"], h["upper_bj"]
    return dict(L=axis_at(*h["lower_in"], lb[0]), U=axis_at(*h["upper_in"], ub[0]),
                lb=(lb[1], lb[2]), ub=(ub[1], ub[2]))


def roll_centre(fv, half_track):
    ic = intersect(fv["L"], fv["lb"], fv["U"], fv["ub"])
    rc = intersect((half_track, 0.0), ic, (0.0, 0.0), (0.0, 1.0))
    return ic, rc[1]


def rotate(c, p, ang):
    s, k = math.sin(ang), math.cos(ang)
    dy, dz = p[0] - c[0], p[1] - c[1]
    return (c[0] + k * dy - s * dz, c[1] + s * dy + k * dz)


def camber_in_bump(fv, wheel_yz):
    """Upright angle change (deg, negative = top in) for wheel centre travel -28..+28 mm."""
    up_len = math.dist(fv["lb"], fv["ub"])
    r_up = math.dist(fv["U"], fv["ub"])
    base = math.atan2(fv["ub"][0] - fv["lb"][0], fv["ub"][1] - fv["lb"][1])
    out = {}
    for dz in (-TRAVEL, 0.0, TRAVEL):
        lo, hi = -0.5, 0.5
        for _ in range(80):     # lower arm angle giving the wheel centre height (wheel moves with the lower bj)
            a = (lo + hi) / 2
            lb = rotate(fv["L"], fv["lb"], a)
            if lb[1] - fv["lb"][1] < dz:
                lo = a
            else:
                hi = a
        # upper bj: circle about U (r_up) meets circle about lb (up_len); take the one near the static point
        d = math.dist(fv["U"], lb)
        aa = (r_up ** 2 - up_len ** 2 + d ** 2) / (2 * d)
        hh = math.sqrt(max(0.0, r_up ** 2 - aa ** 2))
        ex = ((lb[0] - fv["U"][0]) / d, (lb[1] - fv["U"][1]) / d)
        m = (fv["U"][0] + aa * ex[0], fv["U"][1] + aa * ex[1])
        cands = [(m[0] + hh * ex[1], m[1] - hh * ex[0]), (m[0] - hh * ex[1], m[1] + hh * ex[0])]
        ub = min(cands, key=lambda c: math.dist(c, fv["ub"]))
        ang = math.atan2(ub[0] - lb[0], ub[1] - lb[1])
        out[dz] = math.degrees(ang - base)
    return out


def report():
    rows = {}
    for name, ax in AXLES.items():
        h = hard_points(name)
        fv = front_view(h)
        ic, rc = roll_centre(fv, ax["half_track"])
        lb, ub = h["lower_bj"], h["upper_bj"]
        kpi = math.degrees(math.atan2(lb[1] - ub[1], ub[2] - lb[2]))
        caster = math.degrees(math.atan2(lb[0] - ub[0], ub[2] - lb[2]))
        y_ground = lb[1] + (ub[1] - lb[1]) * (0 - lb[2]) / (ub[2] - lb[2])
        scrub = ax["half_track"] - y_ground
        cam = camber_in_bump(fv, (ax["half_track"], R_TYRE))
        rim_r = max(math.dist((p[1], p[2]), (ax["half_track"], R_TYRE)) for p in (lb, ub))
        rows[name] = dict(points=h, ic=ic, rc=rc, kpi=kpi, caster=caster, scrub=scrub, camber=cam,
                          bj_from_wheel_centre=rim_r, target=ax["target"])
    return rows


if __name__ == "__main__":
    for name, r in report().items():
        t = r["target"]
        print(f"== {name}")
        for k, v in r["points"].items():
            v = v if isinstance(v, list) else [v]
            print(f"  {k:9s}", "  ".join("(%.1f, %.1f, %.1f)" % p for p in v))
        print(f"  roll centre {r['rc']:.1f} mm (target {t['rc']}); front-view instant centre y {r['ic'][0]:.0f} z {r['ic'][1]:.0f}")
        if t["kpi"] is not None:
            print(f"  KPI {r['kpi']:.2f} deg (target {t['kpi']}), caster {r['caster']:.2f} deg (target {t['caster']}), "
                  f"scrub radius {r['scrub']:.1f} mm")
        c = r["camber"]
        print(f"  camber change: bump +{TRAVEL:.0f} mm {c[TRAVEL]:+.2f} deg, rebound -{TRAVEL:.0f} mm {c[-TRAVEL]:+.2f} deg")
        print(f"  ball joints at most {r['bj_from_wheel_centre']:.1f} mm from the wheel centre (10 in rim: ESTIMATE 115 usable)")
