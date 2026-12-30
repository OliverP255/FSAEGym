"""Intake, exhaust, fuel tank, filler neck and catch cans as solids, in car axes (mm; x forward, y left, z up, Main Hoop x 0).

    python3 engine_systems.py             # volumes, lengths, restrictor
    python3 engine_systems.py --export    # also writes the parts as STEP files

../car-assembly/parts.py takes the parts from made(). Port, stud and bolt positions are measured on the engine model
(inputs/cad/engine_cbr600rr). Wall thicknesses and lengths are ESTIMATE unless a rule sets them.
"""
import json
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CAR = os.path.dirname(HERE)
sys.path[:0] = [os.path.join(CAR, "car-drivetrain")]
from build123d import (Align, Axis, Box, Circle, Compound, Cylinder, Edge, Face, Line, Plane, Polyline, Pos, Rectangle, RegularPolygon,   # noqa: E402
                       Rot, Solid, ThreePointArc, Vector, Wire, export_step, extrude, fillet, loft, make_face, make_hull, revolve)
import drivetrain as D      # noqa: E402

PUMP = (lambda b: (b["min"], b["max"]))(json.load(open(os.path.join(CAR, "car-layout", "layout.json")))["boxes"]["fuel pump"])
MIN = (Align.CENTER, Align.CENTER, Align.MIN)
PORT_Y = (111.0, 37.0, -37.0, -111.0)                   # cylinders 1 to 4 from the left


def path(points, bend):
    """A line through points with bends of radius `bend` (one number, or one for each corner)."""
    p = [Vector(*q) for q in points]
    out, at = [], p[0]
    for i in range(1, len(p) - 1):
        a, b = (p[i - 1] - p[i]).normalized(), (p[i + 1] - p[i]).normalized()
        r = bend if isinstance(bend, (int, float)) else bend[i - 1]
        half = (math.pi - math.acos(max(-1, min(1, a.dot(b))))) / 2
        t = r * math.tan(half)
        s, e, n = p[i] + a * t, p[i] + b * t, (a + b).normalized()
        assert (s - p[i]).length <= (at - p[i]).length + 1e-6, (i, t)
        if (s - at).length > 1e-3:
            out.append(Edge.make_line(at, s))
        out.append(Edge.make_three_point_arc(s, p[i] + n * (r / math.cos(half) - r), e))
        at = e
    out.append(Edge.make_line(at, p[-1]))
    return Wire(out)


def ring_face(at, along, ro, ri):
    return (Plane(at, z_dir=along) * (Circle(ro) - Circle(ri) if ri else Circle(ro))).face()


def pipe(points, bend, ro, ri=0):
    w = path(points, bend)
    return Solid.sweep(ring_face(w @ 0, w % 0, ro, ri), path=w)


def tube(a, b, ro, ri=0):
    a, b = Vector(*a), Vector(*b)
    s = D.bar(a, b, ro)
    return s - D.bar(a - (b - a) * 0.01, b + (b - a) * 0.01, ri) if ri else s


def turned(plane, profile):
    """A body turned about the plane's z axis; profile is [(z, r), ...] closed."""
    return plane * revolve(make_face(Polyline(*[(r, 0, z) for z, r in profile], close=True)), Axis.Z)


def screw(at, along, d, length, grip):
    """A screw with its head's seat `at`, going `along`, and its nut after `grip`."""
    at, along = Vector(*at), Vector(*along).normalized()
    return D.bolt(d, at, at + along * length, at + along * grip)


# ------------------------------------------------------------------ intake
# The engine keeps its own throttle bodies, without butterflies and shafts, because they carry the injectors and rail.
MOUTH = Vector(-265.4, 0, 518.7)                         # their mouths, on the line of the ports
UP = Vector(-0.16, 0, 0.987).normalized()
PLENUM = Vector(-428.0, 0, 628.0)                        # middle of the plenum
PLENUM_R, PLENUM_L, WALL = 60.0, 294.0, 2.0
TILT = 20.0                                              # the inlet slopes down to the plenum by this many degrees
IN = Vector(math.cos(math.radians(TILT)), 0, math.sin(math.radians(TILT)))     # from the plenum to the air filter
RUNNER_R, RUNNER_T = 25.0, 2.0
KNEE = MOUTH + UP * 62
GASKET, PLATE = 3.5, 6.0
THROAT = 20.0                                            # IC.2.4.3: 20 mm for gasoline
AT = {"restrictor": 56.0, "throttle": 188.0, "filter": 246.0}          # distance of each part's plenum side from the plenum's middle
HALF_ANGLE = 6.5                                         # diffuser
COVER_BOLT = {"right": (Vector(-190.0, -158.0, 487.5), 0.0), "centre": (Vector(-122.1, -37.0, 482.0), 33.0)}     # cam cover bolts, and the depth of their pits
COVER_N = Vector(0.667, 0, 0.745).normalized()


def mouth_plane(s):
    return Plane(MOUTH + UP * s, x_dir=(0, 1, 0), z_dir=UP)


def runner_path(y):
    o = Vector(0, y, 0)
    return [MOUTH + UP * GASKET + o, KNEE + o, PLENUM + o + (KNEE - PLENUM).normalized() * (PLENUM_R - 24)]


def runners():
    """Four 50 x 2 mm aluminium runners on one flange plate, with bell mouths inside the plenum, and the plate's brackets."""
    pl = mouth_plane(GASKET)
    spots = [(y, 0) for y in PORT_Y]
    outline = make_hull([e for x, y in spots for e in (Pos(x, y) * Circle(33)).edges()])
    lug = [Pos(x, y) * Circle(8) for x in (-74, 0, 74) for y in (-33, 33)] + [Pos(x, 0) * Circle(9) for x in (-147, 147)]
    s = extrude(outline, PLATE)
    for q in lug:
        s += extrude(q, PLATE)
    for q in lug:
        s -= extrude(Pos(q.center().X, q.center().Y) * Circle(3.3), PLATE)
    s = pl * s
    toward = (KNEE - PLENUM).normalized()
    for y in PORT_Y:
        s += pipe(runner_path(y), 70, RUNNER_R, 0)
    for y in PORT_Y:
        s -= pipe([MOUTH + UP * (GASKET - 1) + Vector(0, y, 0)] + runner_path(y)[1:], 70, RUNNER_R - RUNNER_T)
        end = Plane(PLENUM + Vector(0, y, 0) + toward * (PLENUM_R - 24), z_dir=-toward)
        bell = [(RUNNER_R - 2 + 9 * (1 - math.cos(a)), 9 * math.sin(a)) for a in [k * math.pi / 16 for k in range(9)]]      # a quarter circle, 9 mm
        s += turned(end, [(z, r) for r, z in bell] + [(z, r + 2) for r, z in reversed(bell)])
    return s


def gaskets():
    return Compound(children=[mouth_plane(0) * (Pos(y, 0, 0) * (Cylinder(30, GASKET, align=MIN) - Cylinder(24, GASKET, align=MIN))) for y in PORT_Y])


def manifold_brackets():
    """3 mm steel straps from the flange plate to two cam cover bolts: the bolted bracket to the head (IC.2.2.1)."""
    out = []
    top = GASKET + PLATE
    for name, (bolt_, deep) in COVER_BOLT.items():
        y = -147.0 if name == "right" else 0.0
        a = mouth_plane(top).from_local_coords(Vector(y, 0 if name == "right" else -33, 0))
        b = bolt_ + COVER_N * 2.0
        n1, n2 = UP, COVER_N
        flat = lambda c, n, r: Plane(c, z_dir=n) * Cylinder(r, 3, align=MIN)       # noqa: E731
        side = (b - a).cross(UP).normalized()
        mid = lambda c, n, s: [c + side * s, c + side * s + n * 3]                   # noqa: E731
        quads = [Wire([Line(p[0], p[1]), Line(p[1], p[2]), Line(p[2], p[3]), Line(p[3], p[0])]) for p in
                 ([*mid(a, n1, 8), *reversed(mid(a, n1, -8))], [*mid(b, n2, 8), *reversed(mid(b, n2, -8))])]
        s = Solid.make_loft(quads, True) + flat(a, n1, 9) + flat(b, n2, 11)
        s -= Plane(a - n1 * 5, z_dir=n1) * Cylinder(3.3, 15, align=MIN) + Plane(b - n2 * 5, z_dir=n2) * Cylinder(3.3, 15, align=MIN)
        if deep:                                                                      # spacer down to the bolt's seat
            s += Plane(b - n2 * deep, z_dir=n2) * (Cylinder(9, deep, align=MIN) - Cylinder(3.3, deep, align=MIN))
        out.append(s)
    return Compound(children=out)


def plenum():
    """A 120 x 2 mm aluminium tube with dished ends, holes for the runners and the inlet, and a boss for the pressure hose."""
    def body(r, dish):
        big, h = (r * r + dish * dish) / (2 * dish), PLENUM_L / 2
        cap = [(h - (big - dish) + math.sqrt(big * big - q * q), q) for q in [r * k / 10 for k in range(11)]]
        return turned(Plane(PLENUM, z_dir=(0, 1, 0)), [(-z, q) for z, q in cap] + cap[::-1])
    outer, inner = body(PLENUM_R, 10.0), body(PLENUM_R - WALL, 9.0)
    boss = tube(PLENUM + IN * 40, PLENUM + IN * (AT["restrictor"] + 6), 36.0)
    port = PLENUM + Vector(-70 * 0.7071, 90, 70 * 0.7071)
    nipple = tube(PLENUM + Vector(-40, 90, 40), port, 5.0)
    s = outer + boss + nipple - inner
    s -= D.bar(PLENUM + IN * 30, PLENUM + IN * 90, diffuser_r(8.0) + 2.5 + 0.05)
    s -= D.bar(PLENUM + Vector(-38, 90, 38), port + Vector(-2, 0, 2), 3.0)
    toward = (KNEE - PLENUM).normalized()
    for y in PORT_Y:
        s -= D.bar(PLENUM + Vector(0, y, 0) + toward * 40, PLENUM + Vector(0, y, 0) + toward * 80, RUNNER_R + 0.05)
    for q in ring_holes(31.0, 4):
        s -= Plane(PLENUM + IN * 45, x_dir=(0, 1, 0), z_dir=IN) * (Pos(*q) * Cylinder(2.1, 40, align=MIN))
    return s


def ring_holes(r, n, start=0.0):
    return [(r * math.cos(math.radians(start + 360 * k / n)), r * math.sin(math.radians(start + 360 * k / n))) for k in range(n)]


def diffuser_r(z):
    """Inside radius of the diffuser, z mm from the restrictor's plenum side."""
    return THROAT / 2 + (THROAT_AT - z) * math.tan(math.radians(HALF_ANGLE))


THROAT_AT = 100.0                                        # throat's distance from the restrictor's plenum side


def restrictor():
    """Turned 6061: from the throttle's 32 mm bore to the 20 mm throat in 28 mm, then a 13 degree cone; bolted flanges at both ends."""
    n = AT["throttle"] - AT["restrictor"]
    pl = Plane(PLENUM + IN * AT["restrictor"], x_dir=(0, 1, 0), z_dir=IN)
    inlet = [(THROAT_AT + 3 + (n - THROAT_AT - 3) * k / 10, THROAT / 2 + 6.0 * (3 * (k / 10) ** 2 - 2 * (k / 10) ** 3)) for k in range(11)]
    inner = [(-1.0, diffuser_r(0)), (0.0, diffuser_r(0)), (THROAT_AT, THROAT / 2)] + inlet
    outer = [(n, 30.0), (n - 7, 30.0), (n - 7, 19.5), (THROAT_AT + 12, 14.5), (THROAT_AT, 14.0), (12.0, diffuser_r(12) + 2.5), (12.0, 36.0), (6.0, 36.0),
             (6.0, diffuser_r(8) + 2.5), (-1.0, diffuser_r(8) + 2.5)]
    s = turned(pl, inner + outer)
    for q in ring_holes(31.0, 4):
        s -= pl * (Pos(*q, 0) * Cylinder(2.6, 20, align=MIN))
    for y in (-37.0, 37.0):                                # its flange is cut away beside the two middle runners
        s -= pipe(runner_path(y), 70, RUNNER_R + 1.5, 0)
    for q in ring_holes(25.0, 4, 45):
        s -= pl * (Pos(*q, n - 10) * Cylinder(2.6, 20, align=MIN))
    return s


# ------------------------------------------------------------------ exhaust
PORT = Vector(-167.3, 0, 317.5)                          # middle of each exhaust port on the head's face
OUT = Vector(0.557, 0, -0.83).normalized()               # the ports point down and forward
STUDS = ((-23.7, 16.6), (23.7, -16.6))                   # (y, along ACROSS) from each port's middle
ACROSS = Vector(0.83, 0, 0.557).normalized()
HEAD_R, HEAD_T = 17.5, 1.2                               # primaries 35 x 1.2 mm 304 stainless
LEGS = {111.0: (-86.0, 94.5, -236.0), 37.0: (-86.0, 130.5, -236.0), -37.0: (-124.0, 94.5, -200.0), -111.0: (-124.0, 130.5, -200.0)}   # x of the down leg, z of the cross leg, y in the collector
COLLECT = (-190.0, -218.0, 112.5)                        # where the four meet, side by side
LINK_R, LINK_T = 22.25, 1.2
SIL_Y, SIL_Z, SIL_X = -385.0, 500.0, (-745.0, -455.0)
LINK = [(-280.0, -218.0, 112.5), (-318.0, -218.0, 113.5), (-369.5, -218.0, 134.0), (-369.5, SIL_Y, 134.0), (-369.5, SIL_Y, SIL_Z), (-452.0, SIL_Y, SIL_Z)]
LINK_BEND = [60, 44, 60, 60]


def primary_path(y):
    x, z, yc = LEGS[y]
    p = PORT + Vector(0, y, 0)
    knee = p + OUT * ((x - p.X) / OUT.X)
    return [p, knee, Vector(x, y, z), Vector(x, yc, z), Vector(COLLECT[0], yc, z)]


PRIMARY_BEND = [60, 46, 42]


def headers():
    """Four mandrel bent primaries, each with a welded collar and a loose 6 mm flange on the port's two studs."""
    out = []
    for y in PORT_Y:
        s = pipe(primary_path(y), PRIMARY_BEND, HEAD_R, HEAD_R - HEAD_T)
        o = PORT + Vector(0, y, 0)
        s += tube(o + OUT * 11.9, o + OUT * 17.9, 21.0, HEAD_R - 0.3)
        pl = Plane(o + OUT * 18.0, x_dir=(0, 1, 0), z_dir=OUT)
        flip = 1 if pl.y_dir.dot(ACROSS) > 0 else -1
        ears = [(a, flip * b) for a, b in STUDS]
        f = make_hull([e for c, r in (((0, 0), 23.0), *((q, 9.0) for q in ears)) for e in (Pos(*c) * Circle(r)).edges()])
        plate = extrude(f, 6.0) - Cylinder(HEAD_R + 0.4, 20)
        for q in ears:
            plate -= Pos(*q) * Cylinder(3.5, 20)
        nuts = [Pos(*q, 6.0) * (extrude(RegularPolygon(5.8, 6), 6.0) + Cylinder(7.0, 1.0, align=MIN)) for q in ears]
        out += [s, pl * plate] + [pl * q for q in nuts]
    return Compound(children=out)


def collector():
    """4 into 1: a sleeve round the four pipes that narrows to the 44.5 mm link pipe, with a boss for the oxygen sensor."""
    x, y, z = COLLECT

    def skin(t):
        a = make_hull([e for i in (-18, 18) for j in (-18, 18) for e in (Pos(i, j) * Circle(HEAD_R + 0.3 + t)).edges()])
        first = [Plane((x + 14 - k, y, z), x_dir=(0, 1, 0), z_dir=(-1, 0, 0)) * a for k in (0, 16)]
        sleeve = extrude(first[0], 16.0)
        cone = Solid.make_loft([first[1].wire() if hasattr(first[1], "wire") else first[1].wires()[0], Wire(Edge.make_circle(LINK_R + 0.3 + t, Plane((x - 78, y, z), x_dir=(0, 1, 0), z_dir=(-1, 0, 0))))])
        return sleeve + cone + tube((x - 78, y, z), (x - 92, y, z), LINK_R + 0.3 + t)
    s = skin(1.5) - skin(0.0)
    return s


def link_pipe():
    s = pipe(LINK, LINK_BEND, LINK_R, LINK_R - LINK_T)
    a = Vector(-369.5, SIL_Y, 250.0)
    s += tube(a - Vector(0, 0, 25), a + Vector(0, 0, 25), LINK_R + 1.6, LINK_R - 0.3)       # slip joint
    b = Vector(-369.5, SIL_Y, 330.0)                                                        # oxygen sensor boss, M18 x 1.5
    s += tube(b + Vector(-19, 0, 0), b + Vector(-33, 0, 0), 14.0)
    return s - tube(b + Vector(-10, 0, 0), b + Vector(-40, 0, 0), 9.0)


def silencer():
    """A 100 mm straight-through silencer with a perforated core; 1.2 mm stainless."""
    (x0, x1), c = SIL_X, lambda x: (x, SIL_Y, SIL_Z)
    front = Plane(c(x1), z_dir=(1, 0, 0))
    skin = [(x0 - x1, 50.0), (-30.0, 50.0), (0.0, LINK_R + 3.0), (12.0, LINK_R + 1.5), (12.0, LINK_R + 0.3), (0.0, LINK_R + 0.3), (-30.0, 48.8), (x0 - x1, 48.8)]
    s = turned(front, skin)
    end = tube(c(x0), c(x0 - 1.5), 50.0, LINK_R)
    core = tube(c(x1 - 32), c(x0 - 20), LINK_R, LINK_R - 1.0)
    holes = [Pos(x1 - 50 - 20 * i, SIL_Y, SIL_Z) * Rot(k * 45 + 22.5 * (i % 2), 0, 0) * Cylinder(4, 120) for i in range(12) for k in range(4)]
    core -= Compound(children=holes)
    return Compound(children=[s + end + core])


def silencer_packing():
    (x0, x1) = SIL_X
    return tube((x0 + 0.5, SIL_Y, SIL_Z), (x1 - 34, SIL_Y, SIL_Z), 48.5, LINK_R + 0.3)


HANGERS = (-490.0, -700.0)                               # x of the two silencer clamps


def silencer_hangers():
    """Two band clamps, each on a rubber mount and a 3 mm bracket welded to the right Main Hoop Brace."""
    out = []
    p, q = D.frame_line("MHB_R")
    for x in HANGERS:
        t = p + (q - p) * ((x - p.X) / (q.X - p.X))
        c = Vector(x, SIL_Y, SIL_Z)
        a = Vector(0, t.Y - c.Y, t.Z - c.Z).normalized()
        out.append(tube((x - 10, SIL_Y, SIL_Z), (x + 10, SIL_Y, SIL_Z), 51.7, 50.05))
        foot, top = c + a * 51.6, t - a * D.TUBE_R
        gap = (top - foot).length
        out[-1] += tube(foot - a * 0.5, foot + a * 8, 9.0)
        out.append(tube(foot + a * 8, foot + a * 23, 12.0))                 # rubber mount, 24 x 15
        side = a.cross(Vector(1, 0, 0)).normalized()
        n = (gap - 23) + 9
        w = Plane(foot + a * 23, x_dir=(1, 0, 0), z_dir=a)
        s = w * Box(24, 24, 3, align=MIN) + w * (Pos(0, 0, 0) * Box(24, 3, n, align=MIN))
        out.append(s - D.bar(p, q, D.TUBE_R + 0.02))
    return out


# ------------------------------------------------------------------ fuel tank and filler neck
TANK = ((20.0, -150.0, 120.0), (145.0, 150.0, 342.0))    # welded 5052 aluminium
TANK_T, TANK_R = 2.0, 12.0
FILLER = (95.0, 100.0)                                   # x, y of the filler on the tank's top
NECK_Y, RUN_Z, NECK_TOP = 333.0, 389.0, 600.0            # the clear neck stands outside the side impact tubes
NECK_R, NECK_RI = 19.0, 17.5                             # metal pipe, 35 mm inside (IC.5.4.1)
CLEAR_R, CLEAR_RI = 20.0, 19.0                           # clear fuel tube over the metal ends
CLEAR_Z = (431.0, 586.0)
SADDLES = (-100.0, 40.0)                                 # y of the two supports


def box(lo, hi, r=0.0, edges="z"):
    """A box between two corners, its edges along the named axes rounded."""
    b = Pos(*[(a + c) / 2 for a, c in zip(lo, hi)]) * Box(*[c - a for a, c in zip(lo, hi)])
    if r:
        for ax in edges:
            b = fillet(b.edges().filter_by({"x": Axis.X, "y": Axis.Y, "z": Axis.Z}[ax]), r)
    return b


def fitting(at, along, size=(8.0, 14.3, 5.5)):
    """A welded bung with a male AN-6 end: thread radius from its 9/16 in size, hexagon, bore."""
    pl = Plane(Vector(*at), z_dir=along)
    r, hexagon, bore = size[0] - 0.9, size[1] / 2, size[2] / 2
    s = pl * (Cylinder(hexagon + 2, 4, align=MIN) + Pos(0, 0, 4) * extrude(RegularPolygon(hexagon / math.cos(math.pi / 6), 6), 6) + Pos(0, 0, 10) * Cylinder(r, 12, align=MIN))
    return s - pl * (Pos(0, 0, -5) * Cylinder(bore, 40, align=MIN))


def barb(at, along, bore, od):
    """A welded hose tail with three barbs."""
    pl = Plane(Vector(*at), z_dir=along)
    r = bore / 2 + 1.0
    prof = [(-1.5, bore / 2), (-1.5, od / 2 + 1), (2.0, od / 2 + 1), (2.0, r)]
    for k in range(3):
        prof += [(5 + 6 * k, r + 0.9), (10.9 + 6 * k, r)]
    return turned(pl, prof + [(23.0, r), (23.0, bore / 2)])


def fuel_tank():
    """About 7.7 L; two baffles against surge, a ring for the filler flange, fittings for supply, return and vent, and a drain plug."""
    lo, hi = TANK
    t = TANK_T
    outer = box(lo, hi, TANK_R)
    inner = box([a + t for a in lo], [b - t for b in hi], TANK_R - t)
    s = outer - inner
    for y in (-50.0, 50.0):
        w = box((lo[0] + t / 2, y - 1, lo[2] + t / 2), (hi[0] - t / 2, y + 1, hi[2] - t / 2))
        for x, z, r in ((55, 180, 14), (110, 180, 14), (55, 285, 14), (110, 285, 14), (82, 232, 14)):
            w -= Pos(x, y, z) * Rot(90, 0, 0) * Cylinder(r, 10)
        for x in (lo[0], hi[0]):
            for z in (lo[2], hi[2]):
                w -= Pos(x, y, z) * Rot(90, 0, 0) * Cylinder(16, 10)         # fuel and air pass at the corners
        s += w
    x, y = FILLER
    ring = Pos(x, y, hi[2] - t) * Cylinder(33, t + 4, align=MIN)
    s += ring
    s -= Pos(x, y, hi[2] - 10) * Cylinder(NECK_RI, 30, align=MIN)
    for q in ring_holes(26.5, 6, 30):
        s -= Pos(x + q[0], y + q[1], hi[2] - t - 1) * Cylinder(2.1, 20, align=MIN)
    a, d = Vector(90, hi[1], 300), Vector(0, 1, 0)                                # the return
    s = s - D.bar(a - d * 5, a + d * 5, 2.75) + fitting(a, d)
    a = Vector(80, hi[1], 140)                                                   # boss for the pump canister's spigot
    s = s - D.bar(a - d * 5, a + d * 5, 6.0) + D.bar(a - d * 0.5, a + d * 12, 13.5) - D.bar(a + d * 0.5, a + d * 13, 9.62) - D.bar(a - d * 5, a + d * 5, 6.0)
    a, d = Vector(40, 75, hi[2]), Vector(0, 0, 1)                                 # the vent's roll-over valve, its outlet to the left
    s = s - D.bar(a - d * 5, a + d * 5, 4.0) + D.bar(a - d * 0.5, a + d * 24.5, 14.0) - D.bar(a - d * 5, a + d * 21, 9.0)
    q = Vector(40, 88, 356)
    s = s - D.bar(q - Vector(0, 6, 0), q + Vector(0, 2, 0), 3.0) + fitting(q, (0, 1, 0), size=(6.3, 11.1, 4.2))
    s -= Pos(120, -120, lo[2] - 5) * Cylinder(6.5, 12, align=MIN)
    s += Pos(120, -120, lo[2] - 4) * (Cylinder(12, 5, align=MIN) - Cylinder(6.5, 20))
    return s


def drain_plug():
    z = TANK[0][2] - 4
    s = Pos(120, -120, z - 6) * extrude(RegularPolygon(9.8, 6), 6) + Pos(120, -120, z) * Cylinder(6.4, 8, align=MIN)
    return s


def tank_volume():
    lo, hi = TANK
    a = [b - c - 2 * TANK_T for b, c in zip(hi, lo)]
    r = TANK_R - TANK_T
    return (a[0] * a[1] - (4 - math.pi) * r * r) * a[2] / 1e6


def filler_neck():
    """{name: solid}: the metal pipe with its flange, the clear sight neck, its top collar and cap, and the hose clamps."""
    x, y = FILLER
    top = TANK[1][2] + 4
    metal = pipe([(x, y, top), (x, y, RUN_Z), (x, NECK_Y, RUN_Z), (x, NECK_Y, CLEAR_Z[0] + 18)], 40, NECK_R)
    metal += Pos(x, y, top) * Cylinder(33, 4, align=MIN)
    metal += tube((x, NECK_Y, CLEAR_Z[0] - 2), (x, NECK_Y, CLEAR_Z[0]), CLEAR_R)
    metal -= pipe([(x, y, top - 1), (x, y, RUN_Z), (x, NECK_Y, RUN_Z), (x, NECK_Y, CLEAR_Z[0] + 19)], 40, NECK_RI)
    for q in ring_holes(26.5, 6, 30):
        metal -= Pos(x + q[0], y + q[1], top - 1) * Cylinder(2.7, 6, align=MIN)
    screws = [Pos(x + q[0], y + q[1], top + 4) * (Cylinder(4.25, 5, align=MIN) - Pos(0, 0, 2.5) * extrude(RegularPolygon(2.3, 6), 5)) + Pos(x + q[0], y + q[1], top - 4) * Cylinder(2.0, 8.1, align=MIN)
              for q in ring_holes(26.5, 6, 30)]
    axis = Plane((x, NECK_Y, 0))
    clear = tube((x, NECK_Y, CLEAR_Z[0] + 0.05), (x, NECK_Y, CLEAR_Z[1]), CLEAR_R, CLEAR_RI + 0.02)
    z1 = CLEAR_Z[1]
    collar = turned(axis, [(z1 - 18, 17.5), (z1 - 18, 19.0), (z1 + 0.05, 19.0), (z1 + 0.05, 21.0), (z1 + 2, 21.0), (z1 + 2, 19.6), (z1 + 12, 19.6), (z1 + 12, 17.5)])
    cap = turned(axis, [(z1 + 3, 19.7), (z1 + 3, 22.4), (NECK_TOP, 22.4), (NECK_TOP, 0.0), (z1 + 12.5, 0.0), (z1 + 12.5, 19.7)])
    for k in range(24):
        cap -= axis * (Rot(0, 0, 15 * k) * Pos(22.9, 0, z1 + 3) * Cylinder(1.0, 20, align=MIN))
    clamps = []
    for z in (CLEAR_Z[0] + 4, z1 - 13):
        c = tube((x, NECK_Y, z), (x, NECK_Y, z + 9), 20.8, CLEAR_R + 0.02)
        clamps.append(c + Pos(x, NECK_Y + 23, z + 4.5) * Box(14, 6, 9))
    return {"fuel filler pipe": Compound(children=[metal, *screws]), "fuel filler sight neck": clear, "fuel filler cap": Compound(children=[collar, cap]),
            "fuel filler clamps": Compound(children=clamps)}


def tank_supports():
    """{name: solid}: two welded saddles on the Main Hoop's base tube, rubber strips, and two straps."""
    lo, hi = TANK
    steel, rubber, straps = [], [], []
    for y in SADDLES:
        zt = lo[2] - 5.0
        web = make_face(Polyline((0, 63), (0, zt - 3), (hi[0], zt - 3), (hi[0], zt - 12), (12, 56), close=True))
        s = D.plate(web, y - 1.5, y + 1.5) + box((-4, y - 15, zt - 3), (hi[0], y + 15, zt), 0)
        steel.append(s - D.bar((0, -200, 63), (0, 200, 63), D.TUBE_R + 0.02))
        rubber.append(box((lo[0], y - 12, zt), (hi[0], y + 12, lo[2])))
        t = 1.0
        o = box((lo[0] - 1 - t, y - 11, zt), (hi[0] + 1 + t, y + 11, hi[2] + 1 + t)) - box((lo[0] - 1, y - 12, zt - 1), (hi[0] + 1, y + 12, hi[2] + 1))
        foot = box((lo[0] - 14, y - 11, zt), (lo[0] - 1, y + 11, zt + t)) + box((hi[0] + 1, y - 11, zt - 18), (hi[0] + 1 + t, y + 11, zt + 1))
        straps.append(o + foot)
        rubber.append(box((lo[0] - 1, y - 11, lo[2] + 30), (hi[0] + 1, y + 11, hi[2] + 1)) - box((lo[0], y - 12, lo[2]), (hi[0], y + 12, hi[2])))
    return {"fuel tank saddles": Compound(children=steel), "fuel tank rubber": Compound(children=rubber), "fuel tank straps": Compound(children=straps)}


# ------------------------------------------------------------------ catch cans
CAN = {"coolant": ((-150.0, 225.0, 380.0), (-70.0, 285.0, 600.0)), "engine oil": ((-150.0, -285.0, 380.0), (-70.0, -225.0, 600.0))}
CAN_T = 1.5


def block(lo, hi):
    return Pos(*[(a + b) / 2 for a, b in zip(lo, hi)]) * Box(*[b - a for a, b in zip(lo, hi)])


def fuel_pump(pump=None):
    """(canister, bracket). A Walbro GSS340 in-tank pump, 39.5 x 127 mm, in a turned aluminium canister, 66 mm outside, with the pressure
    regulator bolted to its rear end, on a bracket welded to the lower side impact tube. A spigot with two O-rings joins the canister to
    the tank; both hoses leave the regulator upwards. `pump`: the pump's model with its axis on +x from x 0, inlet first; else a bar."""
    (x0, y0, z0), (x1, y1, z1) = PUMP
    x0 += 2.0                                                # the ports' bases overhang the regulator
    c = Vector(0, y1 - 34.0, (z0 + z1) / 2)
    bar = lambda a, b, r: D.bar((a, c.Y, c.Z), (b, c.Y, c.Z), r)      # noqa: E731
    can = bar(x0 + 14, x1 - 6.05, 33.0) - bar(x0 + 13, x1, 29.0)
    cap = bar(x1 - 6, x1, 33.0) + bar(x1 - 12, x1 - 6, 28.8) - bar(x1 - 13, x1 - 6, 24.0)
    pump = Pos(x1 - 7, c.Y, c.Z) * Rot(0, 0, 180) * pump if pump else bar(x0 + 20, x1 - 8, 19.75)      # its outlet in the regulator's pocket
    out = [*pump.solids()]
    for y, z in ring_holes(29.9, 6):
        hole = D.bar((0, c.Y + y, c.Z + z), (200, c.Y + y, c.Z + z), 1.7)
        cap -= hole
    out.append(cap)
    supply, back = Vector(x0 + 7, 209, 160), Vector(x0 + 7, 188, 160)
    regulator = block((x0 + 0.05, 178.95, 122), (x0 + 13.95, 238, 160)) + bar(x0 + 9, x0 + 13.95, 33.0)
    for q in (supply, back):
        regulator += fitting(q, (0, 0, 1), size=(8.0, 13.8, 5.5))
        regulator -= D.bar(q - Vector(0, 0, 10), q + Vector(0, 0, 1), 2.75)
    regulator -= bar(x0 + 3, x0 + 15, 17.0)
    a, b = Vector(80, TANK[1][1] + 1.0, c.Z), Vector(80, 201, c.Z)                # the spigot into the tank's boss
    can += D.bar(a, b, 9.5) - bar(x0 + 13, x1, 29.0)
    for y in (3.0, 7.0):
        can -= D.bar(a + Vector(0, y, 0), a + Vector(0, y + 2.4, 0), 10.0) - D.bar(a, b, 7.8)
        out.append(D.bar(a + Vector(0, y + 0.1, 0), a + Vector(0, y + 2.2, 0), 9.6) - D.bar(a, b, 7.85))
    can -= D.bar(a - Vector(0, 1, 0), b, 5.5)
    out += [can, regulator]
    plate_ = block((x0 + 16, c.Y - 26, 80), (x1 - 14, 303, 83))
    steel = plate_ + block((x0 + 16, 298, 70), (x1 - 14, 301, 83))
    for x in (x0 + 18, x1 - 24):
        steel += block((x, c.Y - 22, 82), (x + 6, c.Y + 22, 125))
    steel -= bar(0, 200, 33.05)
    a, b = D.frame_line("SIL_L")
    steel -= D.bar(a, b, 12.72)
    return Compound(children=[q for s in out for q in s.solids()]), max(steel.solids(), key=lambda q: q.volume)


def catch_can(kind):
    """A welded 1.5 mm aluminium can with its hose tails, drain plug and mounting nuts."""
    lo, hi = CAN[kind]
    t = CAN_T
    s = box(lo, hi, 10.0) - box([a + t for a in lo], [b - t for b in hi], 10.0 - t)
    s = tuple_solid(s)
    ports = ([((-100, hi[1], 560), (0, 1, 0), 6.0, 9.0), ((-90, 255, hi[2]), (0, 0, 1), 6.0, 9.0)] if kind == "coolant" else
             [((lo[0], -250, 570), (-1, 0, 0), 12.0, 16.0)])
    for at, along, bore, od in ports:
        a, d = Vector(*at), Vector(*along)
        s = s - D.bar(a - d * 5, a + d * 5, bore / 2) + barb(at, along, bore, od)
    cx, cy = (lo[0] + hi[0]) / 2, (lo[1] + hi[1]) / 2
    s -= Pos(cx, cy, lo[2] - 2) * Cylinder(4.0, 6, align=MIN)
    s += Pos(cx, cy, lo[2] - 5) * (Cylinder(8, 5, align=MIN) - Cylinder(4.0, 20)) + Pos(cx, cy, lo[2] - 10) * extrude(RegularPolygon(6.5, 6), 5) + Pos(cx, cy, lo[2] - 6) * Cylinder(4.0, 6, align=MIN)
    if kind == "engine oil":                                                     # a small breather filter on top
        c = Vector(cx, cy, hi[2])
        s = s - D.bar(c - Vector(0, 0, 5), c + Vector(0, 0, 5), 4) + tube(c - Vector(0, 0, 1), c + Vector(0, 0, 8), 6.0, 4.0)
        f = turned(Plane(c), [(8, 4.0), (8, 13.0), *[(9 + k, 15.0 if k % 2 else 13.5) for k in range(14)], (24, 13.0), (24, 0.0), (22, 0.0), (22, 4.0)])
        s += f
    out = 1 if kind == "coolant" else -1
    y = hi[1] if out > 0 else lo[1]
    for x in CAN_BRACKET_X:
        for z in (400.0, 430.0):
            s -= Pos(x, y, z) * Rot(90, 0, 0) * Cylinder(3.0, 6)
            s += Pos(x, y - out * 4.5, z) * Rot(90, 0, 0) * (Cylinder(6.0, 7) - Cylinder(2.5, 30))
    return s


def tuple_solid(s):
    return s.solids()[0] if len(s.solids()) == 1 else s


CAN_BRACKET_X = (-130.0, -90.0)


def can_brackets(kind):
    """Two 3 mm steel plates welded to the upper Main Hoop Brace Support, each with two M6 screws into the can."""
    out = 1 if kind == "coolant" else -1
    lo, hi = CAN[kind]
    y = hi[1] if out > 0 else lo[1]
    p, q = D.frame_line("MHBS_U_L" if out > 0 else "MHBS_U_R")
    parts = []
    for x in CAN_BRACKET_X:
        s = box((x - 10, min(y, y + out * 3), 345), (x + 10, max(y, y + out * 3), 440), 0)
        for z in (400.0, 430.0):
            s -= Pos(x, y, z) * Rot(90, 0, 0) * Cylinder(3.3, 20)
            parts.append(Pos(x, y + out * 3, z) * Rot(-90 * out, 0, 0) * (Cylinder(5.25, 3.3, align=MIN) - Pos(0, 0, 1.3) * extrude(RegularPolygon(2.3, 6), 4)) + D.bar((x, y + out * 3.1, z), (x, y - out * 8, z), 2.45))
        parts.append(s - D.bar(p, q, D.TUBE_R + 0.02))
    return Compound(children=parts)


# ------------------------------------------------------------------ all
def pieces(solid, cuts):
    """Parts of a solid inside each box of cuts, {name: (lo, hi)}; the layout holds one box for each piece of a bent pipe."""
    out = {}
    for n, (lo, hi) in cuts.items():
        out[n] = Compound(children=[q for b in solid.solids() for got in [b & box(lo, hi)] if got for q in got.solids()])
    return out


def on_inlet(shape, x0, z0):
    """A model whose axis lies along x at height z0, its plenum side at x0, put on the sloping inlet at the throttle's place."""
    at = PLENUM + IN * AT["throttle"]
    return Pos(*at) * Rot(0, -TILT, 0) * Pos(-x0, 0, -z0) * shape


def above_mouths(b):
    """Whether a loose face of the engine model, by its bounding box, belongs to the stock airbox, which the car does not have."""
    c = (b.min + b.max) * 0.5
    t = (c - MOUTH).dot(UP)
    return (t > -4.5 and b.min.Z > 480) or (c.X > -235 and b.min.Z > 506 and t > -40)


def made(pump_model=None):
    """{name: solid} in car axes. Names that are also in ../car-layout/layout.json fill those boxes."""
    link = pieces(link_pipe(), {"exhaust link": ((-500, -245, 0), (-200, 0, 600)), "exhaust link pipe (lateral)": ((-500, -360, 0), (-200, -245, 200)),
                                "exhaust link pipe (riser)": ((-500, -500, 0), (-200, -360, 600))})
    neck = filler_neck()
    pipe_ = pieces(neck["fuel filler pipe"], {"fuel filler neck riser": ((0, 0, 0), (200, 134, 600)), "fuel filler neck run": ((0, 134, 0), (200, 400, 409)),
                                              "foot": ((0, 134, 409), (200, 400, 600))})
    link["exhaust collector and link pipe"] = Compound(children=[*collector().solids(), *link.pop("exhaust link").solids()])
    pipe_["fuel filler neck"] = Compound(children=[*pipe_.pop("foot").solids(), *[q for n in ("fuel filler sight neck", "fuel filler cap", "fuel filler clamps") for q in neck[n].solids()]])
    pump, foot = fuel_pump(pump_model)
    return {"runners": runners(), "fuel pump": pump, "fuel pump bracket": foot, "manifold gaskets": gaskets(), "manifold brackets": manifold_brackets(), "plenum": plenum(), "restrictor": restrictor(),
            **pieces(headers(), {"exhaust headers": ((-300, -300, 165), (0, 300, 400)), "exhaust headers (merge)": ((-300, -300, 0), (0, 300, 165))}), **link, "exhaust silencer (right)": silencer(), "exhaust silencer packing": silencer_packing(),
            "exhaust silencer hangers": Compound(children=silencer_hangers()),
            "fuel tank": Compound(children=[*fuel_tank().solids(), *drain_plug().solids()]), **pipe_, **tank_supports(),
            "catch can coolant": catch_can("coolant"), "catch can engine oil": catch_can("engine oil"),
            "catch can brackets L": can_brackets("coolant"), "catch can brackets R": can_brackets("engine oil")}


def numbers():
    toward = (KNEE - PLENUM).normalized()
    r = path([MOUTH, *runner_path(0)[1:]], 70).length
    print(f"intake: runners {r:.0f} mm from the throttle bodies' mouths to the bells; plenum {math.pi * (PLENUM_R - WALL) ** 2 * (PLENUM_L + 9) / 1e6:.2f} L")
    print(f"restrictor: {THROAT:.1f} mm throat, {2 * HALF_ANGLE:.0f} degree diffuser to {2 * diffuser_r(0):.1f} mm; inlet falls {TILT:.0f} degrees")
    for y in PORT_Y:
        print(f"exhaust primary at y {y:+.0f}: {path(primary_path(y), PRIMARY_BEND).length:.0f} mm")
    print(f"fuel tank {tank_volume():.2f} L; filler neck {2 * NECK_RI:.0f} mm inside, top {NECK_TOP - TANK[1][2]:.0f} mm above the tank, clear for {CLEAR_Z[1] - 13 - CLEAR_Z[0] - 13:.0f} mm between clamps")


if __name__ == "__main__":
    numbers()
    if "--export" in sys.argv:
        for n, q in made().items():
            export_step(q if isinstance(q, Compound) else Compound(children=[q]), os.path.join(HERE, re.sub(r"[^a-zA-Z0-9]+", "_", n).strip("_") + ".step"))
