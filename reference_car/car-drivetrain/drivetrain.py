"""The drivetrain as solids: sprockets, chain, differential, its carriers and chain adjusters, engine mounts, chain guard, half shafts.

    python3 drivetrain.py            # chain, half shaft and bearing-load numbers
    python3 drivetrain.py --export   # also writes the STEP files of the made parts next to this file

Car axes, mm: x forward, y left, z up, ground z 0, Main Hoop x 0. `made()` gives the parts designed here; `bought(read, place)`
places the makers' models (inputs/cad/, not in the repository; ../car-assembly/parts.py passes its two helpers in).

How the loads go. The chain pulls the differential towards the engine. The left carrier is bolted straight to the engine's two rear
left bosses, so that pull goes back into the engine and not into the frame. The chain runs outboard of both differential bearings, so
the right carrier carries a smaller load the other way, into tabs on frame tubes RDX and EMR_X. The same two tubes hold the engine's
rear bosses, and two brackets on EMF_L and EMF_R hold its front hangers.

Chain adjustment: each differential bearing sits in a ring whose bore is 4 mm off centre. Both rings turn together in their carriers
and are clamped by a pinch bolt.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CAR = os.path.dirname(HERE)
for d in ("car-frame", "car-corners"):
    sys.path.insert(0, os.path.join(CAR, d))
import suspension as S      # noqa: E402
from build123d import (Align, Axis, Box, Circle, Compound, Cylinder, Edge, GeomType, Line, Plane, Polyline, Pos, Rectangle, RegularPolygon,   # noqa: E402
                       Rot, Solid, ThreePointArc, Vector, Wire, chamfer, export_step, extrude, make_face, make_hull)

SOURCES = {
    "differential": "Taylor Race TRE MK2 single drive: packaging model and dimension drawing (taylor-race.com)",
    "driven sprocket": "Taylor Race 520 sprocket for the MK2: 6 x 3/8 in on 139.7, bore 120.65; tooth form ASME B29.1",
    "drive sprocket": "JT JTF1269, 14 teeth: 13-tooth spline 26/30, hub 15.0 wide (jtsprockets.com)",
    "chain": "520: pitch 15.875, roller 10.16 x 6.35; plate and pin sizes ESTIMATE, 17.0 wide over the pins",
    "outer housing": "RCV D4484 (rcvperformance.com)",
    "tripods, shafts, boots": "Taylor Race 02002011, 20-tooth half shaft, 02002074 (taylor-race.com)",
}

# ------------------------------------------------------------------ chain line
P, ROLLER, PLATE_H = 15.875, 10.16, 15.1
Y = 109.0                                                # chain plane, from the engine model
N1, N2, LINKS = 14, 40, 58
DRIVE = (-447.0, 254.5)                                  # engine output shaft (x, z)
AXIS_Z = 205.5                                           # differential axis
TOOTH_W = 5.9
STAR = 66.15                                             # the star's outer face, from the middle of the differential
MID = Y - TOOTH_W / 2 - STAR                             # y of the differential's middle: the sprocket bolts to the star's outer face
BEARING_Y = {"L": MID + 37.74, "R": MID - 37.74}         # bearing centres
BRG_D, BRG_W = 110.0, 13.0
HOUSING = 115.26                                         # open end of each inner tripod housing, from the middle


def pitch_r(n):
    return P / (2 * math.sin(math.pi / n))


def chain_pins(x):
    """Pin positions round both sprockets for a differential axis at x, starting on the driven sprocket, and the closing error."""
    c1, c2, r1, r2 = Vector(*DRIVE), Vector(x, AXIS_Z), pitch_r(N1), pitch_r(N2)
    d = (c1 - c2)
    a, lean = math.atan2(d.Y, d.X), math.acos((r2 - r1) / d.length)
    L = math.sqrt(d.length ** 2 - (r2 - r1) ** 2)
    top, bottom = a + lean, a - lean                      # the tangent points' angles on both sprockets
    seq, s = [], 0.0
    wrap2, wrap1 = 2 * math.pi - 2 * lean, 2 * lean
    # pins on the driven sprocket step by its pitch angle; the straight runs and the other sprocket follow by distance

    def at(s):
        if s < L:
            q = c2 + Vector(math.cos(top), math.sin(top)) * r2
            return q + (c1 + Vector(math.cos(top), math.sin(top)) * r1 - q) * (s / L)
        s -= L
        if s < r1 * wrap1:
            t = top - s / r1
            return c1 + Vector(math.cos(t), math.sin(t)) * r1
        s -= r1 * wrap1
        if s < L:
            q = c1 + Vector(math.cos(bottom), math.sin(bottom)) * r1
            return q + (c2 + Vector(math.cos(bottom), math.sin(bottom)) * r2 - q) * (s / L)
        s -= L
        t = bottom - s / r2
        return c2 + Vector(math.cos(t), math.sin(t)) * r2
    total = 2 * L + r1 * wrap1 + r2 * wrap2
    q = at(0.0)
    for _ in range(LINKS):
        seq.append(q)
        lo, hi = s + P * 0.98, s + P * 1.05
        for _ in range(50):                               # next pin: one pitch away in a straight line
            m = (lo + hi) / 2
            lo, hi = (m, hi) if (at(m) - q).length < P else (lo, m)
        s = lo
        q = at(s)
    return seq, s - total


def solve_x():
    """The differential's x at which 58 links just close."""
    lo, hi = -690.0, -665.0                               # further back: the chain does not reach (error negative)
    for _ in range(40):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if chain_pins(m)[1] < 0 else (lo, m)
    return round(lo, 2)


AXIS_X = -678.76                                         # solve_x(); checked in numbers()
AXIS = (AXIS_X, AXIS_Z)
_u = (Vector(*DRIVE) - Vector(*AXIS)).normalized()       # along the chain, towards the engine
_w = Vector(-_u.Y, _u.X)
ECC, RING_R = 4.0, 64.0
B = Vector(*AXIS) - (_u - _w) * (ECC * math.sqrt(0.5))   # centre of the adjuster rings: 2.8 mm behind the axis with a new chain
TAKE_UP = ECC * (1 + math.sqrt(0.5))                     # how far back the axis can move as the chain wears

# ------------------------------------------------------------------ mount points (x, z)
LOWER, UPPER = Vector(-494, 151), Vector(-516, 408)      # engine rear bosses
RDX, EMR = Vector(-580, 337.32), Vector(-560, 95.0)      # frame tubes across the car
TAB_U, TAB_L = Vector(-596.5, 311), Vector(-578.5, 119)  # right carrier's bolts
KNEE = Vector(-558, 303)                                 # where the left carrier's upper arm passes below RDX
BOSS = {"lower": (54.0, -76.5), "upper": (64.0, -85.0)}  # y of the bosses' left and right faces
FRONT = {"L": (Vector(-197, 276), 136.0, 164.5), "R": (Vector(-189, 269), 165.0, 194.5)}      # (x, z), |y| of the hanger's two faces
TUBE_R = 12.7
M10, M8, M6 = 10.2, 8.2, 6.3                             # clearance holes
RING_T = 1.5                                             # lip that keeps the bearing in
CARRIER_Y = {"L": (BEARING_Y["L"] - 7.0, BEARING_Y["L"] + 6.5 + RING_T), "R": (BEARING_Y["R"] - 6.5 - RING_T, BEARING_Y["R"] + 7.0)}
ARM_Y = {"L": (67.0, 81.5), "R": (BEARING_Y["R"] - 5.0, BEARING_Y["R"] + 5.0)}
TAB = 3.0
GUARD_T, GUARD_W = 2.66, 51.0                             # three times the chain's 17 mm (T.5.2.7.b); the engine casing leaves no room for more
GUARD_Y = (Y - GUARD_W / 2, Y + GUARD_W / 2)
GUARD_R = (pitch_r(N1) + PLATE_H / 2 + 2.0, pitch_r(N2) + PLATE_H / 2 + ECC + 3.0)       # inside radii at the drive and driven ends


# ------------------------------------------------------------------ helpers
def xz(y):
    """Sketch plane at y with sketch x = car x and sketch y = car z; extruding goes towards -y."""
    return Plane((0, y, 0), x_dir=(1, 0, 0), z_dir=(0, -1, 0))


def plate(sketch, y0, y1):
    return extrude(xz(y1) * sketch, y1 - y0)


def disc(c, r):
    return Pos(c.X, c.Y) * Circle(r)


def ycyl(c, r, y0, y1):
    return plate(disc(c, r), min(y0, y1), max(y0, y1))


def hull(*circles):
    return make_hull([e for c, r in circles for e in disc(c, r).edges()])


def bar(p, q, r):
    p, q = Vector(*p), Vector(*q)
    return Plane(p, z_dir=(q - p)) * Cylinder(r, (q - p).length, align=(Align.CENTER, Align.CENTER, Align.MIN))


def bolt(d, head, tip, nut_at, nut=None):
    """A socket cap screw from under its head `head` to `tip`, with a flanged lock nut (its height `nut`, or d) whose seat is `nut_at`. Points in car axes."""
    head, tip, nut_at = Vector(*head), Vector(*tip), Vector(*nut_at)
    a = (tip - head).normalized()
    at = Plane(head, z_dir=a)
    s = at * (Pos(0, 0, 0) * Cylinder(d / 2, (tip - head).length, align=(Align.CENTER, Align.CENTER, Align.MIN)))
    cap = Cylinder(0.75 * d, d, align=(Align.CENTER, Align.CENTER, Align.MAX))
    cap -= Pos(0, 0, -d) * extrude(RegularPolygon(0.4 * d / math.cos(math.pi / 6), 6), 0.5 * d)
    s += at * cap
    n = Plane(nut_at, z_dir=a) * (extrude(RegularPolygon(0.85 * d / math.cos(math.pi / 6), 6), nut or d) + Cylinder(1.1 * d, 0.15 * d, align=(Align.CENTER, Align.CENTER, Align.MIN)))
    return [s, n - at * Cylinder(d / 2, 2 * (tip - head).length)]


# ------------------------------------------------------------------ sprockets and chain
def tooth_gap(n):
    """Points from the outside down one flank, round the roller seat and out again: (outer, seat start, seat mid, seat end, outer).
    ISO 606 minimum form: seat 0.505 d1, seat angle 140 - 90/n, flank radius 0.12 d1 (n + 2). Gap centred on +x at the pitch radius."""
    r, tip = pitch_r(n), P * (0.6 + 1 / math.tan(math.pi / n)) / 2
    ri, half, re = 0.505 * ROLLER, math.radians(70 - 45 / n), 0.12 * ROLLER * (n + 2)
    u = Vector(-math.cos(half), math.sin(half))            # from the roller's centre to the seat's end, upper side
    seat, c = Vector(r, 0) + u * ri, Vector(r, 0) + u * (ri + re)

    def flank(t):                                          # turning about the flank's centre, outwards
        a = math.atan2(-u.Y, -u.X) + t
        return c + Vector(math.cos(a), math.sin(a)) * re
    lo, hi = 0.0, 1.2
    for _ in range(50):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if flank(m).length < tip else (lo, m)
    return tip, flank(lo), flank(lo / 2), seat, Vector(r - ri, 0)


def toothed(n, first):
    """Outline of an n-tooth sprocket, one gap centred on the angle `first`."""
    tip, out, mid, seat, bottom = tooth_gap(n)
    edges = []
    for k in range(n):
        a, b = math.degrees(first) + 360 * k / n, math.degrees(first) + 360 * (k + 1) / n
        def at(p, t): return Vector(*p).rotate(Axis.Z, t)
        def low(p): return Vector(p.X, -p.Y)
        edges += [ThreePointArc(at(low(out), a), at(low(mid), a), at(low(seat), a)), ThreePointArc(at(low(seat), a), at(bottom, a), at(seat, a)),
                  ThreePointArc(at(seat, a), at(mid, a), at(out, a)), ThreePointArc(at(out, a), at(Vector(tip, 0), (a + b) / 2), at(low(out), b))]
    return make_face(Wire(edges)), tip


def crowned(solid, tip, width):
    """Tooth tips bevelled on both sides, so that the chain runs on easily."""
    blank = Cylinder(tip + 0.01, width)
    return solid & Rot(90, 0, 0) * chamfer(blank.edges().filter_by(GeomType.CIRCLE), 1.4, 3.6)


def star_angles():
    """Angles of the star's six holes in the x-z plane, from the packaging model placed by bought()."""
    return [math.radians(45 + 60 * k) for k in range(6)]


def driven_sprocket():
    first = math.atan2(*reversed((chain_pins(AXIS_X)[0][0] - Vector(*AXIS)).to_tuple()[:2]))
    face, tip = toothed(N2, first)
    s = Pos(0, TOOTH_W / 2, 0) * extrude(Plane((0, 0, 0), x_dir=(1, 0, 0), z_dir=(0, -1, 0)) * face, TOOTH_W)
    s = crowned(s, tip, TOOTH_W)
    hole = lambda r, a, d: Pos(r * math.cos(a), 0, r * math.sin(a)) * Rot(90, 0, 0) * Cylinder(d / 2, 20)      # noqa: E731
    s -= Rot(90, 0, 0) * Cylinder(120.65 / 2, 20)
    for a in star_angles():
        s -= hole(139.7 / 2, a, 9.65)
        for off, r, d in ((30, 76, 19), (14.5, 82, 9), (-14.5, 82, 9)):           # lightening holes
            s -= hole(r, a + math.radians(off), d)
    return Pos(AXIS_X, Y, AXIS_Z) * s


def drive_sprocket():
    pins = chain_pins(AXIS_X)[0]
    near = min(pins, key=lambda q: abs((q - Vector(*DRIVE)).length - pitch_r(N1)) + (q.X < DRIVE[0]) * 100)
    first = math.atan2(near.Y - DRIVE[1], near.X - DRIVE[0])
    face, tip = toothed(N1, first)
    s = Pos(0, TOOTH_W / 2, 0) * extrude(Plane((0, 0, 0), x_dir=(1, 0, 0), z_dir=(0, -1, 0)) * face, TOOTH_W)
    s = crowned(s, tip, TOOTH_W) + Rot(90, 0, 0) * Cylinder(21.0, 15.0)
    bore = Circle(13.0)
    for k in range(13):
        bore += Rot(0, 0, 360 / 13 * k) * Pos(13.5, 0) * Rectangle(3.0, 3.3)
    s -= Pos(0, 10, 0) * extrude(Plane((0, 0, 0), x_dir=(1, 0, 0), z_dir=(0, -1, 0)) * bore, 20)
    return Pos(DRIVE[0], Y, DRIVE[1]) * s


def chain():
    """58 links as plates, pins and rollers."""
    pins, _ = chain_pins(AXIS_X)

    def link(a, b, y, t):
        d = (b - a).normalized()
        n, m, h = Vector(-d.Y, d.X), (a + b) * 0.5, PLATE_H / 2
        w = h - 2.2                                        # half height at the waist
        up, dn = [q + n * h for q in (a, b)], [q - n * h for q in (a, b)]
        e = [ThreePointArc(up[0], m + n * w, up[1]), ThreePointArc(up[1], b + d * h, dn[1]), ThreePointArc(dn[1], m - n * w, dn[0]), ThreePointArc(dn[0], a - d * h, up[0])]
        f = make_face(Wire(e))
        return [plate(f, Y + s * y - t / 2, Y + s * y + t / 2) for s in (1, -1)]
    out = []
    for k, a in enumerate(pins):
        b = pins[(k + 1) % len(pins)]
        out += link(a, b, 4.25 if k % 2 else 6.45, 2.0)
        out += [ycyl(a, 2.54, Y - 8.5, Y + 8.5), ycyl(a, ROLLER / 2, Y - 3.1, Y + 3.1) - ycyl(a, 2.6, Y - 4, Y + 4)]
    return Compound(children=out)


# ------------------------------------------------------------------ carriers and adjusters
def adjuster(side):
    """The ring between bearing and carrier, its bore off centre by ECC; four holes for a peg spanner."""
    y0, y1 = CARRIER_Y[side]
    lip = (y1 - RING_T, y1) if side == "L" else (y0, y0 + RING_T)
    r = ycyl(B, RING_R, y0, y1) - ycyl(Vector(*AXIS), BRG_D / 2, y0 - 1, y1 + 1)
    r += (ycyl(Vector(*AXIS), BRG_D / 2 + 1, *lip) - ycyl(Vector(*AXIS), BRG_D / 2 - 3.5, lip[0] - 1, lip[1] + 1)) & ycyl(B, RING_R, y0, y1)
    thick = math.atan2(B.Y - AXIS_Z, B.X - AXIS_X)
    for a in (-0.5, -0.17, 0.17, 0.5):
        q = B + Vector(math.cos(thick + a), math.sin(thick + a)) * (RING_R - 4.2)
        r -= ycyl(q, 2.05, (lip[0] - 1) if side == "L" else y0 - 1, y1 + 1 if side == "L" else lip[1] + 1)
    return r


def carrier(side):
    """7075-T6 plate: a split ring round the adjuster and arms to the mounts."""
    y0, y1 = CARRIER_Y[side]
    a0, a1 = ARM_Y[side]
    back = -_u                                            # the split points away from the engine
    side_ = Vector(-back.Y, back.X)
    lug = B + back * (RING_R + 21.5)
    slab = make_face(Polyline(*[(q.X, q.Y) for q in (B + back * 60 + side_ * 13.5, B + back * (RING_R + 29) + side_ * 13.5, B + back * (RING_R + 29) - side_ * 13.5, B + back * 60 - side_ * 13.5)], close=True))
    body = plate(disc(B, RING_R + 13), y0, y1) + plate(slab, y0, y1)
    if side == "L":
        arms = plate(hull((B + _u * 45 - _w * 18, 32), (LOWER, 13.0)), a0, a1)
        arms += plate(hull((B + _u * 36 + _w * 34, 34), (KNEE, 17)), a0, a1) + plate(hull((KNEE, 17), (UPPER, 14)), a0, a1)
        arms += plate(hull((KNEE, 9), (LOWER, 9)), a0, a1)
        for q in GUARD_BOLTS:
            body += plate(hull((B + (q - B).normalized() * 62, 14), (q, 9)), y0, y1)
        body += arms
        body += (arms & ycyl(B, GUARD_R[1] - 4, a0, a1)).moved(Pos(0, y1 - a1, 0))      # as thick as the ring inside the guard's rim: the arms' middle is then close to the bearing's
        body += ycyl(LOWER, 13.0, BOSS["lower"][0] + TAB, a1) + ycyl(UPPER, 14.0, BOSS["upper"][0] + TAB, a1)
        holes = [(LOWER, M10), (UPPER, M10), (G_UP, M6), (G_LOW, M6)]
        pockets = [hull((B + _u * 100 - _w * 34, 9), (LOWER + (B - LOWER) * 0.22, 5)), hull((B + _u * 74 + _w * 56, 9), (KNEE + (B - KNEE) * 0.16, 6))]
    else:
        body += plate(hull((B + _u * 30 + _w * 50, 26), (TAB_U, 12)), a0, a1) + plate(hull((B + _u * 40 - _w * 45, 26), (TAB_L, 12)), a0, a1)
        holes, pockets = [(TAB_U, M8), (TAB_L, M8)], []
    if side == "L":
        holes += [(q, M6) for q in GUARD_BOLTS]
    for q, d in holes:
        body -= ycyl(q, d / 2, 30 if side == "L" else y0 - 5, 95 if side == "L" else y1 + 5)
    for p in pockets:
        body -= plate(p, y0 - 20, y1 + 20)
    body -= ycyl(B, RING_R + 0.02, y0 - 30, y1 + 30)
    split = make_face(Polyline(*[(q.X, q.Y) for q in (B + back * 50 + side_ * 1.25, B + back * 120 + side_ * 1.25, B + back * 120 - side_ * 1.25, B + back * 50 - side_ * 1.25)], close=True))
    body -= plate(split, y0 - 5, y1 + 5)
    ym = (y0 + y1) / 2
    ends = [Vector((lug + side_ * s).X, ym, (lug + side_ * s).Y) for s in (30, -30)]
    body -= bar(ends[0], ends[1], M6 / 2)
    return body


def pinch_bolt(side):
    back = -_u
    side_ = Vector(-back.Y, back.X)
    lug, ym = B + back * (RING_R + 21.5), sum(CARRIER_Y[side]) / 2
    at = lambda s: ((lug + side_ * s).X, ym, (lug + side_ * s).Y)      # noqa: E731
    up = 1 if side_.Y > 0 else -1
    return bolt(6.0, at(up * 13.5), at(-up * 23), at(-up * 13.5))


# ------------------------------------------------------------------ engine mounts
def frame_line(name):
    seg = next(m for m in FRAME["members"] if m["id"] == name)["segments"][0]
    at = {n["id"]: (n["x"], n["y"], n["z"]) for n in FRAME["nodes"]}
    return Vector(*at[seg["from"]]), Vector(*at[seg["to"]])


FRAME = json.load(open(os.path.join(CAR, "car-frame", "design.json")))


def tab(tube, eye, r, y0, y1, hole, width=17.0):
    """A plate welded to a tube that runs across the car, with an eye."""
    d = (eye - tube).normalized()
    n = Vector(-d.Y, d.X)
    s = make_hull([*disc(eye, r).edges(), Line(tube + n * width + d * 4, tube - n * width + d * 4)])
    return plate(s, y0, y1) - ycyl(tube, TUBE_R + 0.02, y0 - 1, y1 + 1) - ycyl(eye, hole / 2, y0 - 1, y1 + 1)


def rear_tabs():
    """The tabs welded to RDX and EMR_X, {name: solid}: 3 mm 4130."""
    (l0, l1), (u0, u1), a = BOSS["lower"], BOSS["upper"], ARM_Y["L"][1]
    out = {}
    out["engine mount rear upper"] = Compound(children=[tab(RDX, UPPER, 13, u0, u0 + TAB, M10), tab(RDX, UPPER, 13, a, a + TAB, M10), tab(RDX, UPPER, 13, u1 - TAB, u1, M10)])
    out["engine mount rear lower"] = Compound(children=[tab(EMR, LOWER, 12.5, l0, l0 + TAB, M10), tab(EMR, LOWER, 12.5, a, a + TAB, M10), tab(EMR, LOWER, 12.5, l1 - TAB, l1, M10)])
    a0, a1 = ARM_Y["R"]
    out["differential tabs, right"] = Compound(children=[tab(t, e, 12, y, y + TAB, M8, 15) for t, e in ((RDX, TAB_U), (EMR, TAB_L)) for y in (a0 - TAB, a1)])
    return out


def front_bracket(side):
    """A 3 mm 4130 channel with a 6 mm end plate, open at the top for a spanner, from the engine's front hanger to frame tube EMF."""
    c, _, face = FRONT[side]
    p, q = (Vector(v.X, abs(v.Y), v.Z) for v in frame_line(f"EMF_{side}"))      # drawn on the left; the right one is mirrored
    half, wall = 20.0, 3.0

    def taper(y0, inset, low, high):
        """From a rectangle at the engine (y0) to one along the tube's centre line; low and high are the walls' edges at each end."""
        ends = []
        for t in (0.0, 1.0):
            quad = []
            for x, k in ((c.X - half + inset, 0), (c.X + half - inset, 0), (c.X + half - inset, 1), (c.X - half + inset, 1)):
                on = p + (q - p) * ((x - p.X) / (q.X - p.X))
                quad.append((x, on.Y, on.Z + (low, high)[k][1]) if t else (x, y0, c.Y + (low, high)[k][0]))
            ends.append(Wire([Line(quad[i], quad[(i + 1) % 4]) for i in range(4)]))
        return Solid.make_loft(ends, True)
    body = taper(face, 0.0, (-17, -14), (13, 14))
    whole = body.volume
    body = body - taper(face + 6.0, wall, (-17 + wall, -14 + wall), (40, 40)) - bar(p, q, TUBE_R + 0.02)
    body -= ycyl(c, M10 / 2, face - 20, face + 20)
    assert len(body.solids()) == 1 and 0.15 < body.volume / whole < 0.5, f"front bracket {side}: {body.volume / whole:.2f} of the box is left"
    return body if side == "L" else body.mirror(Plane.XZ)


# ------------------------------------------------------------------ chain guard
def guard_path(extra):
    """Outline round both sprockets, `extra` outside the guard's inside face."""
    return hull((Vector(*DRIVE), GUARD_R[0] + extra), (B, GUARD_R[1] + extra))


def guard_z(x, top):
    """Height of the guard's inside face at x on its straight upper or lower run."""
    c1, c2, r1, r2 = Vector(*DRIVE), B, *GUARD_R
    d = c1 - c2
    a, lean = math.atan2(d.Y, d.X), math.acos((r2 - r1) / d.length)
    t = a + lean if top else a - lean
    n = Vector(math.cos(t), math.sin(t))
    p = c2 + n * r2
    m = Vector(-n.Y, n.X)
    return p.Y + (x - p.X) * m.Y / m.X


G_UP = Vector(-556, guard_z(-556, True) - 13)             # bolts of the guard's front half, in the left carrier's arms
G_LOW = Vector(-556, guard_z(-556, False) + 13)
GUARD_BOLT_R = 92.0                                      # outside the turning sprocket bolts
GUARD_BOLTS = [B + Vector(math.cos(math.radians(a)), math.sin(math.radians(a))) * GUARD_BOLT_R for a in (140, 235)]
CUT_X = {"top": -600.0, "bottom": -596.0}                 # where the two halves meet


def guard():
    """{name: solid}: the shield (rear and front halves), its tabs and splice plates, and the finger guard. 2.66 mm steel, 51 mm wide,
    closed all round the chain."""
    y0, y1 = GUARD_Y
    ring = plate(guard_path(GUARD_T), y0, y1) - plate(guard_path(0), y0 - 1, y1 + 1)
    rear = ring & (Pos(-800, Y, 380) * Box(2 * (800 + CUT_X["top"]) - 2, 200, 360) + Pos(-800, Y, 100) * Box(2 * (800 + CUT_X["bottom"]) - 2, 200, 200))
    front = ring & (Pos(-300, Y, 380) * Box(-2 * (300 + CUT_X["top"]), 200, 360) + Pos(-300, Y, 100) * Box(-2 * (300 + CUT_X["bottom"]), 200, 200))
    tabs = []

    def ear(q, c, r_to, y):
        """A tab from the guard's edge to a bolt on the carrier."""
        d = (q - c).normalized()
        n = Vector(-d.Y, d.X)
        far = c + d * r_to
        return plate(make_hull([*disc(q, 9).edges(), Line(far + n * 14, far - n * 14)]), y, y + GUARD_T) - ycyl(q, M6 / 2, y - 1, y + 4)
    tabs += [ear(q, B, GUARD_R[1] - 0.5, CARRIER_Y["L"][1]) for q in GUARD_BOLTS]        # welded to the inside of the rear half
    for q, top in ((G_UP, True), (G_LOW, False)):                                       # welded to the edge of the front half
        z = guard_z(q.X, top)
        slope = (guard_z(q.X + 10, top) - z) / 10
        run = [Vector(q.X + s, z + slope * s + (1 if top else -1) * (GUARD_T - 0.05)) for s in (-14, 14)]
        tabs.append(plate(make_hull([*disc(q, 9).edges(), Line(*run)]), ARM_Y["L"][1], ARM_Y["L"][1] + GUARD_T) - ycyl(q, M6 / 2, 70, 90))
    # splice plates, welded to the front half and bolted to the rear half
    for x, top in ((CUT_X["top"], True), (CUT_X["bottom"], False)):
        z, s = guard_z(x, top), 1 if top else -1
        a = math.atan((guard_z(x + 10, top) - z) / 10)
        at = Pos(x, Y, z) * Rot(0, -math.degrees(a), 0)
        splice = at * Pos(-4, 0, s * GUARD_T * 1.5) * Box(44, GUARD_W, GUARD_T)
        for k in (-1, 1):
            hole = at * Pos(-15, k * 18, 0) * Cylinder(M6 / 2, 30)
            splice, rear = splice - hole, rear - hole
        tabs.append(splice)
    front -= Pos(DRIVE[0] + 48, y0 + 11.5, DRIVE[1] - 5) * Box(30, 27.0, 63)      # round the ledge of the casing ahead of the output sprocket
    front -= Pos(DRIVE[0] - 12, y0 + 4.5, DRIVE[1] - 60) * Box(30, 11.0, 24)       # round a boss of the casing below it
    # finger guard over the output sprocket: 1.5 mm steel, 10 mm holes (T.5.2.10)
    face = guard_path(GUARD_T) & Pos(DRIVE[0], DRIVE[1]) * Rectangle(130, 200)
    for i in range(-6, 7):
        for j in range(-7, 8):
            q = Vector(DRIVE[0] + 14 * i + 7 * (j % 2), DRIVE[1] + 12.1 * j)
            if (q - Vector(*DRIVE)).length < GUARD_R[0] - 7 or (DRIVE[0] - 58 < q.X < DRIVE[0] and guard_z(q.X, False) + 8 < q.Y < guard_z(q.X, True) - 8):
                face -= disc(q, 5.0)
    return {"chain guard": Compound(children=[*rear.solids(), *front.solids()]), "chain guard tabs": Compound(children=tabs),
            "finger guard": plate(face, y1, y1 + 1.5)}


# ------------------------------------------------------------------ bolts
def bolts():
    """{name: [solids]} in the sizes listed in ../car-systems/systems.json."""
    out = {}
    (l0, l1), (u0, u1), h = BOSS["lower"], BOSS["upper"], ARM_Y["L"][1] + TAB
    p = lambda c, y: (c.X, y, c.Y)      # noqa: E731
    out["engine bolt, rear lower"] = bolt(10.0, p(LOWER, h), p(LOWER, h - 180), p(LOWER, l1 - TAB))
    out["engine bolt, rear upper"] = bolt(10.0, p(UPPER, h), p(UPPER, h - 190), p(UPPER, u1 - TAB))
    for side, (c, inner, face) in FRONT.items():
        s = 1 if side == "L" else -1
        out[f"engine bolt, front {side}"] = bolt(10.0, p(c, s * (face + 6)), p(c, s * (face + 6 - 50)), p(c, s * inner))
    a0, a1 = ARM_Y["R"]
    for n, c in (("upper", TAB_U), ("lower", TAB_L)):
        out[f"right carrier bolt, {n}"] = bolt(8.0, p(c, a1 + TAB), p(c, a1 + TAB - 30), p(c, a0 - TAB))
    for side in "LR":
        out[f"adjuster pinch bolt {side}"] = pinch_bolt(side)
    s0 = Y + TOOTH_W / 2
    out["sprocket bolts"] = [b for a in star_angles() for b in bolt(9.525, *[(AXIS_X + 69.85 * math.cos(a), y, AXIS_Z + 69.85 * math.sin(a)) for y in (s0, s0 - TOOTH_W - 7.94 - 9.5, s0 - TOOTH_W - 7.94)], nut=7.2)]
    yl = CARRIER_Y["L"]
    g = []
    for q in GUARD_BOLTS:
        g += bolt(6.0, p(q, yl[1] + GUARD_T), p(q, yl[0] - 9), p(q, yl[0]))
    for q in (G_UP, G_LOW):
        g += bolt(6.0, p(q, ARM_Y["L"][1] + GUARD_T), p(q, ARM_Y["L"][0] - 9), p(q, ARM_Y["L"][0]))
    for x, top in ((CUT_X["top"], True), (CUT_X["bottom"], False)):
        z, s = guard_z(x, top), 1 if top else -1
        a = math.atan((guard_z(x + 10, top) - z) / 10)
        at = Pos(x, Y, z) * Rot(0, -math.degrees(a), 0)
        for k in (-1, 1):
            f = lambda h: tuple((at * Pos(-15, k * 18, s * h)).position)      # noqa: E731
            g += bolt(6.0, f(-0.0), f(2 * GUARD_T + 9), f(2 * GUARD_T))
    out["chain guard bolts"] = g
    return out


def made():
    """{name: solid} of everything designed here."""
    out = {"output sprocket": drive_sprocket(), "differential sprocket": driven_sprocket(), "chain": chain()}
    for s in "LR":
        out[f"differential carrier {s}"] = carrier(s)
        out[f"chain adjuster {s}"] = adjuster(s)
        out[f"engine mount front {s}"] = front_bracket(s)
    out.update(rear_tabs())
    out.update(guard())
    out.update({n: Compound(children=b) for n, b in bolts().items()})
    return out


# ------------------------------------------------------------------ half shafts
WHEEL = tuple(S.hard_points("rear")["wheel"])
STUB_SHOULDER = 90.0                                      # inboard of the wheel centre (../car-corners/rear_corner.py JOINT_Y)
OUTER_LEN = 53.0                                          # D4484: shoulder to open end
DEEP = 22.0                                               # tripod centre inside each housing's open end at ride height
TRACK = 43.5                                              # depth of the roller tracks
SHAFT_PAST = 13.0                                         # shaft end past the tripod's centre


def shaft_ends(side, wheel=None, turn=None):
    """Tripod centres (inner, outer) for a side; `wheel` a moved wheel centre, `turn` a function that turns a vector with the upright."""
    s = 1 if side == "L" else -1
    w = Vector(*(wheel or (WHEEL[0], WHEEL[1], WHEEL[2])))
    inboard = Vector(0, -(STUB_SHOULDER + OUTER_LEN - DEEP), 0)
    inboard = turn(inboard) if turn else inboard
    outer = w + inboard
    inner = Vector(AXIS_X, s * MID + HOUSING - DEEP, AXIS_Z)
    flip = lambda v: Vector(v.X, s * v.Y, v.Z)      # noqa: E731
    return flip(inner), flip(outer)


def shaft_length(side):
    i, o = shaft_ends(side)
    return (o - i).length + 2 * SHAFT_PAST


BLANK = {"L": "16in", "R": "20in"}


def bought(read, place):
    """{name: solid}: the makers' models, placed. Names whose file is missing are left out."""
    out = {}
    d = read("differential_tre_mk2/TAYLOR_Mk2_Diff_Packaging_Model-Single_Drive.IGS")
    if d:
        # model x runs from the sprocket end to the other: car -y; model y: car x, so model z: car z
        out["differential TRE MK2"] = place(d, (AXIS_X, MID, AXIS_Z), (0, -1, 0), (1, 0, 0))
    tri, boot = read("halfshaft_tre/INV-02002011.IGS"), read("halfshaft_tre/INV-02002074.IGS")
    for side in "LR":
        s = 1 if side == "L" else -1
        i, o = shaft_ends(side)
        a = (o - i).normalized()
        z = Vector(0, 0, 1)
        phase = lambda ax, deg: (z - ax * z.dot(ax)).normalized().cross(ax).rotate(Axis((0, 0, 0), tuple(ax)), deg)      # noqa: E731
        bar_ = read(f"halfshaft_tre/FSAE_20T_Shaft_{BLANK[side]}.STEP")
        if bar_:
            L = shaft_length(side)
            cut = bar_ & Box(L, 60, 60)
            for e in (-1, 1):                             # circlip grooves either side of each tripod
                for k in (-1, 1):
                    cut -= Pos(e * (L / 2 - SHAFT_PAST) + k * 9.0, 0, 0) * Rot(0, 90, 0) * (Cylinder(15, 1.2) - Cylinder(10.2, 1.2))
            out[f"half shaft {side}"] = place(cut, (i + o) * 0.5, a, phase(a, 0))
        if tri:
            for n, c in (("inner", i), ("outer", o)):
                out[f"tripod {n} {side}"] = place(tri, c, a, phase(a, 0 if side == "L" else 60))      # rollers in the housings' tracks
        if boot:
            for n, c, y in (("inner", i, s * MID + HOUSING), ("outer", o, WHEEL[1] - STUB_SHOULDER - OUTER_LEN)):
                d_ = 1 if n == "inner" else -1            # the boot's wide end grips the housing; its neck points along the shaft
                out[f"boot {n} {side}"] = place(boot, (c.X, s * (y - d_ * 9.0), c.Z), (0, s * d_, 0), (1, 0, 0))
    return out


def outer_housing(read, place):
    """RCV's D4484 in the left rear corner's axes (origin at the wheel centre, y outboard)."""
    cup = read("axle_rcv/D4484.STEP")
    return cup and place(cup, (0, -(STUB_SHOULDER + OUTER_LEN), 0), (0, 1, 0), (1, 0, 0))


def plunge():
    """Over the wheel travel: [(side, wheel travel, depth of the inner tripod if the outer one keeps still, joint angles)]."""
    import front_corner as F
    import numpy as np
    out = []
    h = S.hard_points("rear")
    for dz in (-S.TRAVEL, -S.TRAVEL / 2, 0.0, S.TRAVEL / 2, S.TRAVEL):
        import rear_corner as R
        links, *_ = F.links_seen_by_upright(dz, 0.0, "rear", R.joints())
        # the links' inner ends are fixed to the car: where the upright sees them gives its position
        seen = {n: np.array(i, float) for n, _, i in links}
        true = {n: np.array(i, float) for n, _, i in F.links_seen_by_upright(0.0, 0.0, "rear", R.joints())[0]}
        names = sorted(seen)
        A, C = np.array([seen[n] for n in names]), np.array([true[n] for n in names])
        U, _, Vt = np.linalg.svd((A - A.mean(0)).T @ (C - C.mean(0)))
        M = Vt.T @ np.diag([1, 1, np.sign(np.linalg.det(Vt.T @ U.T))]) @ U.T
        shift = C.mean(0) - M @ A.mean(0)
        for side in "LR":
            w = tuple(np.array(h["wheel"]) + shift)
            i, o = shaft_ends(side, w, lambda v: Vector(*(M @ np.array(tuple(v)))))
            i0, o0 = shaft_ends(side)
            s = 1 if side == "L" else -1
            a = (o - i).normalized()
            axle = Vector(*(M @ np.array([0, 1.0, 0])))
            axle = Vector(axle.X, s * axle.Y, axle.Z)
            out.append((side, dz, DEEP - ((o - i).length - (o0 - i0).length), a.get_angle(Vector(0, s, 0)), a.get_angle(axle)))
    return out


# ------------------------------------------------------------------ numbers
SHOCK = 1.5                                               # clutch drop on top of the engine's own torque, ESTIMATE
FIRST_GEAR = 2.111 * 2.750                                # CBR600RR primary and first gear, ESTIMATE (workshop figures)
ENGINE_NM = 60.0                                          # restricted peak torque, ESTIMATE


def loads():
    """Chain tension and what each bearing carries (N): the chain runs outboard of both bearings."""
    t = ENGINE_NM * FIRST_GEAR / (pitch_r(N1) / 1000)
    peak = t * SHOCK
    span = BEARING_Y["L"] - BEARING_Y["R"]
    return dict(steady=t, peak=peak, L=peak * (Y - BEARING_Y["R"]) / span, R=-peak * (Y - BEARING_Y["L"]) / span)


def numbers():
    x = solve_x()
    assert abs(x - AXIS_X) < 0.02, f"58 links close with the differential axis at x {x}"
    f = loads()
    print(f"chain: {LINKS} links, {N1}/{N2} teeth, centres {(Vector(*DRIVE) - Vector(*AXIS)).length:.1f} mm; adjusters take up {TAKE_UP:.1f} mm, "
          f"{100 * TAKE_UP * 2 / (LINKS * P):.1f}% chain wear")
    print(f"differential: axis x {AXIS_X}, z {AXIS_Z}, middle y {MID:.2f}; bearings at y {BEARING_Y['L']:.1f} and {BEARING_Y['R']:.1f}")
    print(f"chain tension {f['steady'] / 1000:.1f} kN in first gear, {f['peak'] / 1000:.1f} kN with a clutch drop; bearings {f['L'] / 1000:.1f} and {f['R'] / 1000:.1f} kN")
    for s in "LR":
        i, o = shaft_ends(s)
        print(f"half shaft {s}: {shaft_length(s):.1f} mm, cut from the {BLANK[s]} blank; tripod centres {tuple(round(v, 1) for v in i)} and {tuple(round(v, 1) for v in o)}")
    print("side, wheel travel, inner tripod depth (0 to 43.5 in the housing), angle at the differential, angle at the wheel")
    for s, dz, deep, a, b in plunge():
        print(f"  {s} {dz:+6.1f}  {deep:5.1f}  {a:4.1f}  {b:4.1f}")


if __name__ == "__main__":
    numbers()
    if "--export" in sys.argv:
        for n, s in made().items():
            if "bolt" not in n:
                export_step(s if s.wrapped else s, os.path.join(HERE, n.replace(",", "").replace(" ", "_") + ".step"))
