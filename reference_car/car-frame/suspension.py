"""Suspension hard points for the USD 20,000 car, on the frame of frame.py.

    python3 reference_car/car-frame/suspension.py      # hard points, static geometry, camber in bump

Double wishbones front and rear. Each inboard pick-up is on a frame tube, at a chosen x and a tab
height above its centreline, so a frame change moves it. Ball
joints sit inside the 10 in rim. mm; x forward, y left, z up; left side shown (right mirrors).

The targets are inputs/estimates_design.csv: E-RCF 35, E-RCR 55 (roll centre heights), E-KPI 5,
E-CASTER 5, E-TRAVEL 28 (bump and rebound each). Static camber (E-CAMBF, E-CAMBR) is set by the
upright, not the pick-ups. The kinematics are a front-view (2D) estimate: each arm swings in the
plane of its axis' projection; good to about a degree, not a substitute for a 3D solver. Dampers,
pushrods and rockers are placed below, with the spring's sag; steering.py has the toe links.

layout-check reads the travel (V.3.1.1) from suspension.json, written by suspension_json.py. The droop
also needs the spring to sag that far with the driver seated, which that check does not see yet.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import frame  # noqa: E402

LAY = frame.layout()
R_TYRE = LAY["wheels"]["FL"]["radius"]

# Ball joints: (x offset from the axle, y inboard of the wheel centre plane, z). Layout choices, inside the 10 in rim,
# which is clear to 122.2 mm from the wheel centre (Keizer drawing: 9.625 in brake clearance). The front lower joint is
# as low as the lower wishbone can go without touching the rim at full steer (../car-corners/front_corner.py --check). Pick-ups: (member, x offset from
# the axle, tab height above the tube centreline; tabs are ESTIMATE welded clevis brackets).
T5 = math.tan(math.radians(5.0))       # E-KPI and E-CASTER: the upper ball joint inboard of and behind the lower
AXLES = {
    "front": dict(x=LAY["wheels"]["FL"]["center"][0], half_track=LAY["wheels"]["FL"]["center"][1],
                  lower_bj=(0.0, 53.0, R_TYRE - 87.5), upper_bj=(-175 * T5, 53.0 + 175 * T5, R_TYRE + 87.5),
                  # tabs bring both pivots to z 111.5 on the raked support (FBS_L rises 20 mm to the bulkhead);
                  # the rear clevis stands outboard of the tube
                  lower=(("FBS_L_L", -100.0, 48.8 - 20 * 160 / 737.3, 24.0), ("FBS_L_L", 150.0, 48.8 - 20 * 410 / 737.3, 24.0)),
                  upper=(("FSU_L", -150.0, 8.4, 28.0), ("FSU_L", 70.0, 8.4, 28.0)),        # FSU ends at x 1240.6
                  target=dict(rc=35.0, kpi=5.0, caster=5.0)),
    "rear": dict(x=LAY["wheels"]["RL"]["center"][0], half_track=LAY["wheels"]["RL"]["center"][1],
                 # the joints stand ahead of the axle: the pushrod then passes ahead of the half shaft's outer joint
                 # (../car-corners/rear_corner.py --check)
                 lower_bj=(30.0, 53.0, R_TYRE - 87.5), upper_bj=(20.0, 63.0, R_TYRE + 84.5),
                 lower=(("RL_L", 120.0, 61.8, 0.0), ("RL_L", -110.0, 61.8, 0.0)),
                 # the front pick-up is 150 mm ahead of the axle so the pushrod passes behind that leg over the full travel
                 upper=(("MHBS_U_L", 150.0, -11.7, 28.0), ("MHBS_U_L", -120.0, -11.7, 28.0)),
                 target=dict(rc=55.0, kpi=None, caster=None)),
}
ROD_END_ROOM = 27.0   # tube radius 12.7 + rod end eye radius 12.7 (3/8 in, 1 in head) + 1.6 gap; ESTIMATE until bought
TRAVEL = 28.0       # E-TRAVEL


def member_line(mid):
    m = next(m for m in frame.members() if m[0] == mid)
    pts = m[3]
    if len(pts) != 2:
        raise ValueError(f"{mid} is not one straight tube")
    return pts


def on_member(mid, x, tab=0.0, out=0.0):
    """The pick-up at fore-aft position x on straight member `mid`, `tab` mm above and `out` mm outboard of its
    centreline. A 3/8 in rod end in a clevis needs ROD_END_ROOM from the tube axis."""
    a, b = member_line(mid)
    t = (x - a[0]) / (b[0] - a[0])
    if not 0 < t < 1:
        raise ValueError(f"x {x} is off member {mid}")
    p = [a[k] + t * (b[k] - a[k]) for k in range(3)]
    p[1] += out
    p[2] += tab
    return tuple(p)


def hard_points(name):
    ax = AXLES[name]
    x0, yw = ax["x"], ax["half_track"]

    def bj(o):
        return (x0 + o[0], yw - o[1], o[2])
    return {
        "lower_in": [on_member(m, x0 + dx, tab, out) for m, dx, tab, out in ax["lower"]],
        "upper_in": [on_member(m, x0 + dx, tab, out) for m, dx, tab, out in ax["upper"]],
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


UNSPRUNG = 13.5      # kg per corner: tyre, rim, hub, upright, brake and half the links (parts list, ESTIMATE)


def ride(axle_kg):
    """Per axle: wheel rate N/mm, sag mm with the driver seated, ride frequency Hz, roll stiffness N m/deg."""
    out = {}
    for name, m in axle_kg.items():
        k, sprung = SPRING * MR_TARGET[name] ** 2, m / 2 - UNSPRUNG
        track = 2 * AXLES[name]["half_track"]
        out[name] = dict(rate=k, sag=sprung * 9.81 / k, hz=math.sqrt(k * 1000 / sprung) / (2 * math.pi),
                         roll=k * track ** 2 / 2 / 1000 * math.pi / 180)
    return out


# ------------------------------------------------------------------ pushrods, rockers, dampers
# Pushrod from a bracket on the lower wishbone up to a rocker on the frame. Front: the damper lies
# fore-aft along the bulkhead upper support, outside the T.1.2 template (|y| > 175); rear: it runs
# across the car to a centre bracket on RDX. The rocker axis is square to both the pushrod and the
# damper. Damper: DNM 200 mm eye to eye, stroke 57 mm (components.csv, estimate there) with its 550 lb/in
# spring. The motion ratio follows from the spring: the wheel can only droop as far as the spring sags with the
# driver seated, so 28 mm of droop needs a wheel rate of about 24 N/mm. All bracket offsets are ESTIMATE.
DAMPER_LONG, DAMPER_STROKE = 200.0, 57.0
SPRING = 550 * 4.44822 / 25.4                    # N/mm
MR_TARGET = {"front": 0.49, "rear": 0.50}        # damper / wheel
SAG_TARGET = 28.5                                # mm of wheel travel from full droop to static, driver seated
DAMPER_STATIC = {k: DAMPER_LONG - SAG_TARGET * v for k, v in MR_TARGET.items()}
ROCKERS = {   # A: pushrod bracket on the lower arm; P: rocker pivot; rp: pushrod arm; ddir: damper from rocker to its mount
    "front": dict(A=(1160.0, 555.0, R_TYRE - 75.5), P=(1185.0, 268.0, 447.0), rp=-55.0, ddir=(1.0, 0.0, 0.0)),    # the damper runs forward, away from the pushrod's eye, which would swing into its spring in droop
    "rear": dict(A=(-636.0, 540.0, R_TYRE - 74.5), P=(-580.0, 225.0, 395.0), rp=-85.0, ddir=(0.0, -1.0, 0.0),
                 axis=(1.0, 0.0, 0.0)),    # A ahead of the half shaft; damper arm up, over the upper rear engine mount
}


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def rodrigues(p, c, axis, ang):
    """Rotate point p about the line through c along unit `axis` by `ang` radians."""
    v = [p[k] - c[k] for k in range(3)]
    k_ = axis
    cs, sn = math.cos(ang), math.sin(ang)
    dot = sum(v[i] * k_[i] for i in range(3))
    cr = (k_[1] * v[2] - k_[2] * v[1], k_[2] * v[0] - k_[0] * v[2], k_[0] * v[1] - k_[1] * v[0])
    return tuple(c[i] + v[i] * cs + cr[i] * sn + k_[i] * dot * (1 - cs) for i in range(3))


def unit(v):
    n = math.sqrt(sum(c * c for c in v))
    return tuple(c / n for c in v)


def solve(f, lo, hi):
    flo = f(lo)
    for _ in range(100):
        mid = (lo + hi) / 2
        if (f(mid) > 0) == (flo > 0):
            lo, flo = mid, f(mid)
        else:
            hi = mid
    return (lo + hi) / 2


def damper_geometry(name, rd):
    """Rocker axis, points and damper mount for damper arm `rd` (signed)."""
    h, r = hard_points(name), ROCKERS[name]
    A, P = r["A"], r["P"]
    pd = unit(tuple(P[k] - A[k] for k in range(3)))
    dd = unit(r["ddir"])
    ax = unit(r.get("axis") or cross(pd, dd))                  # rocker axis
    Rp = tuple(P[k] + r["rp"] * unit(cross(ax, pd))[k] for k in range(3))
    Rd = tuple(P[k] + rd * unit(cross(ax, dd))[k] for k in range(3))
    D = tuple(Rd[k] + DAMPER_STATIC[name] * dd[k] for k in range(3))
    return h, A, P, Rp, Rd, D, ax


def damper_lengths(name, rd, travels=(-TRAVEL, -1.0, 0.0, 1.0, TRAVEL)):
    h, A, P, Rp, Rd, D, rax = damper_geometry(name, rd)
    L1, L2 = h["lower_in"]
    ax = unit(tuple(L2[k] - L1[k] for k in range(3)))
    bj0 = h["lower_bj"]
    rod = math.dist(A, Rp)
    out = {}
    for dz in travels:
        phi = solve(lambda a: rodrigues(bj0, L1, ax, a)[2] - bj0[2] - dz, -0.6, 0.6) if dz else 0.0
        A2 = rodrigues(A, L1, ax, phi)
        th = solve(lambda t: math.dist(A2, rodrigues(Rp, P, rax, t)) - rod, -0.8, 0.8) if dz else 0.0
        out[dz] = math.dist(rodrigues(Rd, P, rax, th), D)
    return out


def dampers():
    rows = {}
    for name in ROCKERS:
        rd = 50.0
        for _ in range(30):      # scale the damper arm to the target motion ratio
            L = damper_lengths(name, rd)
            mr = (L[-1.0] - L[1.0]) / 2
            if mr < 0:
                rd = -rd
                continue
            if abs(mr - MR_TARGET[name]) < 1e-4:
                break
            rd *= MR_TARGET[name] / mr
        L = damper_lengths(name, rd)
        h, A, P, Rp, Rd, D, rax = damper_geometry(name, rd)
        rows[name] = dict(A=A, P=P, Rp=Rp, Rd=Rd, D=D, rd=rd, lengths=L,
                          mr_bump=(L[0.0] - L[TRAVEL]) / TRAVEL, mr_rebound=(L[-TRAVEL] - L[0.0]) / TRAVEL)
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
        print(f"  ball joints at most {r['bj_from_wheel_centre']:.1f} mm from the wheel centre (10 in rim: clear to 122.2)")
    for name, r in dampers().items():
        L = r["lengths"]
        print(f"== {name} damper: pushrod bracket {tuple(round(c, 1) for c in r['A'])}, rocker pivot "
              f"{tuple(round(c, 1) for c in r['P'])}, centre bracket {tuple(round(c, 1) for c in r['D'])}")
        print(f"  motion ratio (damper/wheel) bump {r['mr_bump']:.3f}, rebound {r['mr_rebound']:.3f}; damper "
              f"{L[TRAVEL]:.1f}..{L[-TRAVEL]:.1f} mm over +-{TRAVEL:.0f} mm "
              f"(stroke {DAMPER_LONG - DAMPER_STROKE:.0f}..{DAMPER_LONG:.0f}); wheel travel {2 * TRAVEL:.0f} mm (V.3.1.1: 50 min)")
    import mass
    total, _, rear = mass.summary(mass.items() + [("driver", *mass.DRIVER)])
    for name, r in ride({"front": total * (1 - rear), "rear": total * rear}).items():
        print(f"== {name} spring: wheel rate {r['rate']:.1f} N/mm, sag {r['sag']:.1f} mm with the driver "
              f"({'gives' if r['sag'] >= TRAVEL else 'LESS THAN'} the {TRAVEL:.0f} mm droop), {r['hz']:.2f} Hz, roll {r['roll']:.0f} N m/deg")
