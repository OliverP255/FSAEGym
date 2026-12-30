"""Steering geometry for the USD 20,000 car: tie rods, Ackermann, bump steer, full lock.

    python3 reference_car/car-frame/steering.py

Rack: layout.json 'steering rack' (go-kart rack and pinion, parts list); its ends are the inner tie
rod points. Steering arm: a point on the upright behind the axle (rear steer), placed so the arm
points toward the rear axle centre (Ackermann). Kingpin: the ball joints of suspension.py.
E-STEER 28 deg: maximum road wheel steer. Full lock is checked for the tyre's plan-view sweep
against the frame tubes and the layout's parts (V.3.2.4.a; the stops are on the rack, V.3.2.4.b).
Left side shown; the right mirrors. Every offset is ESTIMATE (no rack or upright CAD in inputs/).
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import suspension as S  # noqa: E402

LAY = S.LAY
RACK = LAY["boxes"]["steering rack"]
R_IN = ((RACK["min"][0] + RACK["max"][0]) / 2, RACK["max"][1], (RACK["min"][2] + RACK["max"][2]) / 2)
ARM_BACK = 70.0          # steering arm: tie rod outer point this far behind the axle
ARM_Z = S.R_TYRE + 36.5   # its height: fixed to the upright; the wishbones are aimed so that the rack at z 180 gives little bump steer
STEER_MAX = 28.0         # E-STEER
TYRE = LAY["wheels"]["FL"]


def kingpin():
    h = S.hard_points("front")
    return h["lower_bj"], h["upper_bj"], h


def arm_point():
    """Tie rod outer point: ARM_BACK behind the axle, on the line from the kingpin toward the rear axle centre."""
    lb, ub, h = kingpin()
    xr = LAY["wheels"]["RL"]["center"][0]
    x = S.AXLES["front"]["x"] - ARM_BACK
    t = (S.AXLES["front"]["x"] - x) / (S.AXLES["front"]["x"] - xr)
    y = lb[1] - t * lb[1]                     # toward y = 0 at the rear axle
    return (x, y, ARM_Z)


def axis_unit(a, b):
    return S.unit(tuple(b[k] - a[k] for k in range(3)))


def steer_angle(rack_dy, R=None, A=None):
    """Road wheel steer (deg, + = toe out of this left wheel = turning right) for rack travel rack_dy (+y)."""
    lb, ub, _ = kingpin()
    A = A or arm_point()
    R = R or R_IN
    L = math.dist(A, R)
    k = axis_unit(lb, ub)
    R2 = (R[0], R[1] + rack_dy, R[2])
    psi = S.solve(lambda p: math.dist(S.rodrigues(A, lb, k, p), R2) - L, -1.0, 1.0)
    return math.degrees(psi)


def bump_steer(dz):
    """Toe change (deg) of the left wheel for wheel travel dz, rack centred."""
    h = S.hard_points("front")
    L1, L2 = h["lower_in"]
    U1, U2 = h["upper_in"]
    lb, ub = h["lower_bj"], h["upper_bj"]
    A = arm_point()
    tie = math.dist(A, R_IN)
    al, au = axis_unit(L1, L2), axis_unit(U1, U2)
    phi = S.solve(lambda a: S.rodrigues(lb, L1, al, a)[2] - lb[2] - dz, -0.6, 0.6)
    lb2 = S.rodrigues(lb, L1, al, phi)
    up = math.dist(lb, ub)
    th = S.solve(lambda a: math.dist(S.rodrigues(ub, U1, au, a), lb2) - up, -0.8, 0.8)
    ub2 = S.rodrigues(ub, U1, au, th)
    # carry A with the upright: translate with lb, rotate kingpin direction onto the new one
    k0, k1 = axis_unit(lb, ub), axis_unit(lb2, ub2)
    ax = (k0[1] * k1[2] - k0[2] * k1[1], k0[2] * k1[0] - k0[0] * k1[2], k0[0] * k1[1] - k0[1] * k1[0])
    s = math.sqrt(sum(c * c for c in ax))
    ang = math.asin(min(1.0, s))
    A1 = tuple(A[k] - lb[k] for k in range(3))
    if s > 1e-12:
        A1 = S.rodrigues(A1, (0, 0, 0), tuple(c / s for c in ax), ang)
    A2 = tuple(A1[k] + lb2[k] for k in range(3))
    psi = S.solve(lambda p: math.dist(S.rodrigues(A2, lb2, k1, p), R_IN) - tie, -0.5, 0.5)
    return math.degrees(psi)


def rack_for(angle):
    """Rack travel giving a left-wheel steer of `angle` deg."""
    return S.solve(lambda d: steer_angle(d) - angle, -80.0, 80.0)


def tyre_corners(steer_deg, left=True):
    """Plan-view corners of the tyre (width x diameter), steered about the kingpin's ground point."""
    lb, ub, _ = kingpin()
    t = (0 - lb[2]) / (ub[2] - lb[2])
    kp = (lb[0] + t * (ub[0] - lb[0]), lb[1] + t * (ub[1] - lb[1]))
    c = TYRE["center"]
    r, w = TYRE["radius"], TYRE["width"]
    a = math.radians(steer_deg)
    out = []
    for dx, dy in ((r, w / 2), (r, -w / 2), (-r, w / 2), (-r, -w / 2)):
        px, py = c[0] + dx - kp[0], c[1] + dy - kp[1]
        out.append((kp[0] + px * math.cos(a) - py * math.sin(a), kp[1] + px * math.sin(a) + py * math.cos(a)))
    return out


def sweep_min_y():
    """Lowest y (most inboard) the left tyre reaches over the steer range, in plan view."""
    lo = 1e9
    for i in range(-56, 57):
        lo = min(lo, min(p[1] for p in tyre_corners(i * 0.5)))
    return lo


def lock():
    """Rack travel at full lock and both wheels' steer, turning left (left wheel inner)."""
    d = S.solve(lambda d: max(steer_angle(d), -steer_angle(-d)) - STEER_MAX, -100.0, 0.0)
    a, b = steer_angle(d), -steer_angle(-d)
    return abs(d), max(a, b), min(a, b)


def report():
    travel, inner, outer = lock()
    wb = TYRE["center"][0] - LAY["wheels"]["RL"]["center"][0]
    tr = 2 * TYRE["center"][1]
    ideal = math.degrees(math.atan(1 / (1 / math.tan(math.radians(inner)) + tr / wb)))
    return dict(arm=arm_point(), rack_in=R_IN, tie_rod=math.dist(arm_point(), R_IN), rack_travel=travel,
                inner=inner, outer=outer, ideal_outer=ideal, ackermann=(inner - outer) / (inner - ideal) * 100,
                bump={dz: bump_steer(dz) for dz in (-S.TRAVEL, S.TRAVEL)}, sweep_min_y=sweep_min_y())


if __name__ == "__main__":
    r = report()
    print(f"inner tie rod {tuple(round(c, 1) for c in r['rack_in'])}, outer {tuple(round(c, 1) for c in r['arm'])}, "
          f"tie rod {r['tie_rod']:.1f} mm")
    print(f"full lock: rack travel {r['rack_travel']:.1f} mm each way; inner wheel {r['inner']:.1f} deg, "
          f"outer {r['outer']:.1f} deg (ideal {r['ideal_outer']:.1f}); Ackermann {r['ackermann']:.0f}%")
    print(f"bump steer (toe change, deg): bump {r['bump'][S.TRAVEL]:+.3f}, rebound {r['bump'][-S.TRAVEL]:+.3f}")
    print(f"tyre sweep reaches y {r['sweep_min_y']:.1f} (left side) over +-{STEER_MAX:.0f} deg")
