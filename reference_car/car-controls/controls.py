"""Steering column with its joints and hanger, the beam that carries the steering rack, and the pedal box, as parts to make.

    python3 controls.py [--export]

Bought parts they hold (models in ../../inputs/cad): go-kart rack, quick release, steering wheel, Tilton 72-260 balance bar,
Wilwood master cylinders, reservoirs. Points come from ../car-layout/layout.json, the pedal's lever from ../car-frame/brakes.py.

Column: 19 mm tube, bolted to the quick release's stub by a sleeve and to the pinion by a coupler. It turns in a split
bearing on one 31.75 mm tube hung from the top of the Front Hoop on the centreline, inside the 50 mm band that T.1.2.3.f
leaves for it. Rack: two split clamps on its fixed tube, on a cross tube between the side diagonals.
Pedal box: a welded steel sled that carries both pedals and both master cylinders, so that the brake force closes inside it.
Four bolts hold it to two rails; the holes, 25 mm apart, give the 175 mm of adjustment. It is drawn fully forward.
"""
import json
import math
import os
import re
import sys

from build123d import (Align, Axis, Box, Circle, Compound, Cylinder, Plane, Polyline, Pos, Rot, Solid, Vector, export_step, extrude, fillet, make_face,
                       make_hull)

HERE = os.path.dirname(os.path.abspath(__file__))
CAR = os.path.dirname(HERE)
for d in ("car-frame", "car-drivetrain"):
    sys.path.insert(0, os.path.join(CAR, d))
import brakes as B  # noqa: E402
import drivetrain as D  # noqa: E402

LAYOUT = json.load(open(os.path.join(CAR, "car-layout", "layout.json")))
MIN = (Align.CENTER, Align.CENTER, Align.MIN)
WHEEL = Vector(*LAYOUT["points"]["steering wheel centre"]["at"])
_r = LAYOUT["boxes"]["steering rack"]
RACK = Vector(*[(a + b) / 2 for a, b in zip(_r["min"], _r["max"])])
PINION, PINION_TOP, PINION_R = 20.1, 58.8, 7.2            # the rack model: pinion off the bar, its end along the column, its radius
_d = RACK - WHEEL
_a = math.atan2(_d.Z, _d.X) + math.asin(PINION / _d.length)
UP = Vector(-math.cos(_a), 0, -math.sin(_a))              # along the column, to the driver
ACROSS = Vector(-math.sin(_a), 0, math.cos(_a))           # square to it, forward and up
FOOT = RACK + ACROSS * PINION                             # where the column's axis passes the rack bar
LENGTH = (WHEEL - FOOT).dot(UP)

R, RI = 9.5, 7.8                                          # column tube
STUB_R, STUB_END = 12.7, 85.45                            # quick release's stub, its end from the wheel's centre
BEARING = 124.0                                           # the bearing's middle, from the wheel's centre
RACK_TUBE, CLAMP_Y = 10.72, (65.0, 85.0)                  # the rack's fixed tube; its collars at y 85.5 then bear on the clamps
BEAM_Z = 131.6                                            # centre of the cross tube; its x is the rack's

PIVOT, BAR = (1430.0, 184.0), (1444.0, 220.0)             # brake pedal pivot and balance bar, x and z
PAD_Z = PIVOT[1] + B.PEDAL_ARM
RAIL_Y, RAIL_Z, RAIL_X = (-85.0, 70.0), (82.0, 101.0), (1212.0, 1582.0)
CROSS_X, CROSS_H = (1250.0, 1568.0), 12.7
BASE = 104.0                                              # top of the sled's base plate
SLED_X = (1395.0, 1524.7)                                 # its front face is the master cylinders' mounting face
SLED_BOLTS = (1408.0, 1508.0)
MC_Y, MC_Z, MC_BOLT = (-35.0, 35.0), 220.0, 57.15 / 2
THROTTLE_Y, THROTTLE = -100.0, (1430.0, 124.0)
TRAVEL = 60.0                                             # brake pad's full travel along its arc, where the pedal has the over-travel switch pushed home
CABLE = (1364.0, -130.0, 232.0)                           # end of the throttle cable's sheath


def turned(at, points):
    """Solid of revolution about a plane's normal, from (distance along it, radius) points."""
    from build123d import revolve
    face = make_face(Plane.XZ * Polyline(*[(r, z) for z, r in points], close=True))
    return at * revolve(face, Axis.Z)


def ring(at, z0, z1, r, bore):
    return at * Pos(0, 0, z0) * (Cylinder(r, z1 - z0, align=MIN) - Cylinder(bore, 3 * (z1 - z0)))


def block(lo, hi):
    return Pos(*[(a + b) / 2 for a, b in zip(lo, hi)]) * Box(*[b - a for a, b in zip(lo, hi)])


def side(points, y0, y1):
    """A plate in a plane of constant y, from the hull of circles (x, z, r)."""
    face = make_hull([e for x, z, r in points for e in (Pos(x, z) * Circle(r)).edges()])
    return D.plate(face, y0, y1)


def hole(x, z, r):
    return Pos(x, 0, z) * Rot(90, 0, 0) * Cylinder(r, 600)


# ------------------------------------------------------------------ steering
def on_column(t):
    """Plane at a distance along the column from its foot, z to the driver, x to the left."""
    return Plane(FOOT + UP * t, z_dir=UP, x_dir=(0, 1, 0))


def cross_bolt(t, r, about):
    """An M6 bolt through the column at t, against the outside radius r, turned `about` degrees round it."""
    at = on_column(t) * Rot(0, 0, about)
    u = (Vector(*(at * Pos(1, 0, 0)).position) - Vector(*at.position)).normalized()
    c = FOOT + UP * t
    return D.bolt(6.0, c - u * r, c + u * (r + 7.5), c + u * r, nut=5.0)


def steering_column():
    """The tube, its sleeve at the quick release, its coupler at the pinion, a collar each side of the bearing, and four M6 cross bolts."""
    foot = on_column(0)
    top, bearing = LENGTH - STUB_END, LENGTH - BEARING
    tube = ring(foot, PINION_TOP + 1.0, top, R, RI)
    sleeve = turned(foot, [(top - 18, R + 0.02), (top - 18, 14.5), (top + 19, 14.5), (top + 19, STUB_R + 0.03), (top + 0.05, STUB_R + 0.03), (top + 0.05, R + 0.02)])
    coupler = turned(foot, [(37, PINION_R + 0.02), (37, 13.0), (88, 13.0), (88, R + 0.02), (PINION_TOP + 0.5, R + 0.02), (PINION_TOP + 0.5, PINION_R + 0.02)])
    collars = [ring(foot, bearing + a, bearing + b, 14.5, R + 0.02) for a, b in ((-24.0, -15.5), (15.5, 19.5))]
    bolts, out = [], []
    for t, r, turn in ((top + 10, 14.5, 0), (top - 9, 14.5, 0), (76.0, 13.0, 0), (47.0, 13.0, 90)):
        bolts += cross_bolt(t, r, turn)
        at = on_column(t) * Rot(0, 0, turn) * Rot(0, 90, 0)
        tube, sleeve, coupler = [q - at * Cylinder(3.05, 60) for q in (tube, sleeve, coupler)]
    for q in (tube, sleeve, coupler, *collars, *bolts):
        out += q.solids()
    return Compound(children=out)


def column_support():
    """The hanging tube, the split bearing block at its end (steel half welded on, aluminium cap, plain bush) and four drilled-head M6 screws."""
    c = FOOT + UP * (LENGTH - BEARING)
    at = Plane(c, z_dir=UP, x_dir=(0, 1, 0))                                            # its y is ACROSS or its opposite
    s = 1 if at.y_dir.dot(ACROSS) > 0 else -1
    blank = Box(47, 36, 30) - Cylinder(12.5, 60)
    upper = at * (blank & Pos(0, s * 25, 0) * Box(100, 49.8, 100))
    cap = at * (blank & Pos(0, -s * 25, 0) * Box(100, 49.8, 100))
    bush = ring(at, -15.4, 15.4, 12.48, R + 0.03)
    top = Vector(900, 0, 700)
    along = (top - c).normalized()
    post = D.bar(c + along * 14, top, 31.75 / 2) - D.bar(c + along * 10, top + along * 5, 31.75 / 2 - 1.651)
    post = post - at * Box(47, 36, 30) - at * Cylinder(17.5, 200)
    post -= D.bar((900, -200, 700), (900, 200, 700), 12.72)
    screws = []
    for x in (-17.0, 17.0):
        for z in (-9.0, 9.0):
            p = [Vector(*(at * Pos(x, y, z)).position) for y in (-s * 18.05, s * 11.0)]
            q = D.bolt(6.0, p[0], p[1], p[1])[0]
            screws.append(q)
            bore = D.bar(p[0] - (p[1] - p[0]), p[1] + (p[1] - p[0]).normalized() * 2, 3.02)
            upper, cap = upper - bore, cap - bore
    out = max((upper + post).solids(), key=lambda q: q.volume)
    return Compound(children=[out, *cap.solids(), bush, *screws])


LEVER_Z = 505.0                                           # height of the hand levers' clamp on the hanging tube


def hand_levers():
    """Clutch lever (left) and gear lever (right) behind the wheel: a split clamp on the hanging tube, a pivot bolt and a 5 mm blade each."""
    c0, top = FOOT + UP * (LENGTH - BEARING), Vector(900, 0, 700)
    along = (top - c0).normalized()
    at = Plane(c0 + along * ((LEVER_Z - c0.Z) / along.Z), z_dir=along, x_dir=(0, 1, 0))
    back = 1 if at.y_dir.X < 0 else -1                                                  # local y towards the driver
    block_ = Cylinder(23, 24) + Box(84, 16, 24)
    out = []
    bore = Cylinder(15.9, 60) + Pos(34, 0, 0) * Cylinder(3.03, 60) + Pos(-34, 0, 0) * Cylinder(3.03, 60)
    slots = Pos(34, 0, 0) * Box(24, 30, 5.6) + Pos(-34, 0, 0) * Box(24, 30, 5.6)
    body = block_ - bore - slots
    for s in (-1, 1):                                                                   # the clamp's two halves, 1 mm apart, held by the pivot bolts' ears
        half = body & Pos(0, s * 50.5, 0) * Box(200, 100, 100)
        out += [at * q for q in half.solids()]
        a = [at.from_local_coords(Vector(s * 34, 0, z)) for z in (-12.05, 17.0, 12.05)]
        out += D.bolt(6.0, *a)
        pts = [(s * 34, 0, 9.0), (s * 70, back * 22, 7.0), (s * 118, back * 40, 7.0)]
        blade = None
        for p, q in zip(pts, pts[1:]):
            piece = extrude(make_hull([e for x, y, r in (p, q) for e in (Pos(x, y) * Circle(r)).edges()]), 5.0)
            blade = piece if blade is None else blade + piece
        arm = extrude(make_hull([e for x, y, r in ((s * 34, 0, 9.0), (s * 34, -back * 30, 6.0)) for e in (Pos(x, y) * Circle(r)).edges()]), 5.0)   # the cable's arm
        blade = blade + arm - Pos(s * 34, 0, 0) * Cylinder(3.03, 60) - Pos(s * 34, -back * 30, 0) * Cylinder(2.5, 60)
        out += [at * q for q in (Pos(0, 0, -2.5) * blade).solids()]
    return Compound(children=out)


def lever_arm(side):
    """Where a lever's cable starts, 10 mm above the hole in its arm. side: 1 clutch, -1 gears."""
    c0, top = FOOT + UP * (LENGTH - BEARING), Vector(900, 0, 700)
    along = (top - c0).normalized()
    at = Plane(c0 + along * ((LEVER_Z - c0.Z) / along.Z), z_dir=along, x_dir=(0, 1, 0))
    return at.from_local_coords(Vector(side * 34, 30 if at.y_dir.X > 0 else -30, 10.0))


def switch_panel():
    """2 mm aluminium panel on two tabs from the Front Hoop: the cockpit main switch, the starter button and two warning lamps."""
    x, y, z = LAYOUT["points"]["cockpit main switch"]["at"]
    panel = block((812, 200, 425), (814, 262, 560))
    panel = fillet(panel.edges().filter_by(Axis.X), 8)
    out, holes = [], [(y, z, 11.0), (215, 530, 8.0), (243, 530, 5.0), (243, 548, 5.0)]
    for a, b, r in holes:
        panel -= D.bar((800, a, b), (820, a, b), r + 0.05)
    out.append(D.bar((x - 6, y, z), (x + 6, y, z), 20.0) + D.bar((x + 5, y, z), (x + 52, y, z), 11.0))             # push-off mushroom switch
    out.append(D.bar((808, 215, 530), (811.95, 215, 530), 11.0) + D.bar((811, 215, 530), (840, 215, 530), 8.0))
    out += [D.bar((808, 243, b), (811.95, 243, b), 7.0) + D.bar((811, 243, b), (828, 243, b), 5.0) for b in (530, 548)]
    hoop = D.bar((900, 255, 355), (900, 255, 620), 12.72)
    for b in (445.0, 510.0):
        tab = block((814.05, 254, b - 10), (900, 256.5, b + 10)) + block((814.05, 238, b - 10), (816.5, 256.5, b + 10)) - hoop
        if abs(b - z) < 25:
            tab -= D.bar((800, y, z), (870, y, z), 21)
        out.append(max(tab.solids(), key=lambda q: q.volume))
    return Compound(children=[panel, *[q for o in out for q in o.solids()]])


def rack_beam():
    """A 25.4 mm cross tube between the side diagonals, two welded saddles and two split clamps with M8 bolts."""
    x, z = RACK.X, RACK.Z
    half = abs(D.frame_line("FSD_L")[0].Y + (D.frame_line("FSD_L")[1].Y - D.frame_line("FSD_L")[0].Y) * (x - D.frame_line("FSD_L")[0].X) / (D.frame_line("FSD_L")[1].X - D.frame_line("FSD_L")[0].X))
    steel = D.bar((x, -half, BEAM_Z), (x, half, BEAM_Z), 12.7) - D.bar((x, -half - 1, BEAM_Z), (x, half + 1, BEAM_Z), 12.7 - 1.245)
    for n in ("FSD_L", "FSD_R"):
        a, b = D.frame_line(n)
        steel -= D.bar(a, b, 12.72)
    steel = max(steel.solids(), key=lambda s: s.bounding_box().size.Y)
    tube = D.bar((x, -half, BEAM_Z), (x, half, BEAM_Z), 12.5)
    clamps, bolts = [], []
    y0, y1 = CLAMP_Y
    for s in (-1, 1):
        a, b = sorted((s * y0, s * y1))
        seat = block((x - 28, a, 160.5), (x + 28, b, 165.5))
        for c, d in ((a, a + 3), (b - 3, b)):
            seat += side([(x - 24, 159, 1.5), (x + 24, 159, 1.5), (x - 10, BEAM_Z, 4), (x + 10, BEAM_Z, 4)], c, d)
        seat -= tube
        ymid = (a + b) / 2
        low = block((x - 28, a, 165.55), (x + 28, b, z - 0.4)) - D.bar((x, -200, z), (x, 200, z), RACK_TUBE + 0.02)
        cap = side([(x - 25, z + 3.4, 3.0), (x + 25, z + 3.4, 3.0), (x - 8, z + 13, 4.0), (x + 8, z + 13, 4.0)], a, b) - D.bar((x, -200, z), (x, 200, z), RACK_TUBE + 0.02)
        for k in (-1, 1):
            px = x + k * 19.5
            bore = D.bar((px, ymid, 140), (px, ymid, 230), 4.1)
            face = Pos(px, ymid, z + 11) * Cylinder(6.6, 30, align=MIN)
            seat, low, cap = seat - bore, low - bore, cap - bore - face
            bolts += D.bolt(8.0, (px, ymid, z + 11.05), (px, ymid, 149.0), (px, ymid, 160.45))
        steel += seat
        clamps += [low, cap]
    return Compound(children=[*steel.solids(), *[q for c in clamps for q in c.solids()], *bolts])


# ------------------------------------------------------------------ pedal box
def pad(x, y, z, w, h):
    """A pedal's face: a 4 mm plate with ridges for grip and a lip on each side."""
    s = block((x - 4, y - w / 2, z - h / 2), (x, y + w / 2, z + h / 2))
    for k in range(-2, 3):
        s += block((x - 5.2, y - w / 2 + 3, z + 8 * k - 1), (x - 4, y + w / 2 - 3, z + 8 * k + 1))
    for e in (-1, 1):
        s += block((x - 10, y + e * (w / 2 - 1.5) - 1.5, z - h / 2), (x - 4, y + e * (w / 2 - 1.5) + 1.5, z + h / 2))
    return s


def brake_pedal():
    """Two 5 mm steel plates, 45 mm deep at the balance bar, welded to the bar's housing, a pivot tube, a spacer and the pad."""
    (px, pz), (bx, bz) = PIVOT, BAR
    x = 1408.0
    s = None
    for y0, y1 in ((-20.0, -15.0), (15.0, 20.0)):
        p = side([(px, pz, 14.0), (bx, bz, 22.5)], y0, y1) + side([(bx - 1, bz, 21.5), (x + 5, PAD_Z + 6, 7.0)], y0, y1)
        p -= hole(1431.0, 275.0, 9.0) + hole(1424.0, 308.0, 6.5)
        s = p if s is None else s + p
    s += D.bar((px, -20, pz), (px, 20, pz), 9.0) + D.bar((1415, -16, 340), (1415, 16, 340), 5.0)
    s -= hole(bx, bz, 15.12)
    s += pad(x, 0.0, PAD_Z, 70.0, 44.0)
    s = max(s.solids(), key=lambda q: q.volume) - hole(px, pz, 6.0)
    bushes = [ring(Plane((px, 0, pz), z_dir=(0, 1, 0)), a, b, 5.98, 5.03) for a, b in ((-20.6, -2.0), (2.0, 20.6))]
    return Compound(children=[*s.solids(), *bushes])


def throttle_pedal():
    """One 5 mm aluminium arm on a hub, with the cable's pin and the pad."""
    (px, pz), y = THROTTLE, THROTTLE_Y
    x = 1408.0
    s = side([(px, pz, 11.0), (px - 6, 232, 8.0)], y - 2.5, y + 2.5) + side([(px - 6, 232, 8.0), (x + 3, PAD_Z + 8, 5.0)], y - 2.5, y + 2.5)
    s += D.bar((px, y - 8, pz), (px, y + 8, pz), 9.0) + D.bar((px - 6, y, CABLE[2]), (px - 6, CABLE[1] - 5, CABLE[2]), 4.0)
    s += pad(x, y, PAD_Z, 58.0, 44.0)
    s -= hole(px, pz, 5.03) + hole(1427.0, 165.0, 4.0) + hole(1425.5, 195.0, 4.0)
    wire = D.bar((CABLE[0] + 3, *CABLE[1:]), (px - 10, *CABLE[1:]), 0.75) - D.bar((px - 6, y, CABLE[2]), (px - 6, CABLE[1] - 5, CABLE[2]), 4.02)
    return Compound(children=[*s.solids(), *wire.solids()])


def sled():
    """The welded steel sled: base plate, brake pivot lugs that run forward into the master cylinder plate, gussets, reservoir shelf,
    throttle lugs, cable post, throttle stop, over-travel switch bracket; with its bolts."""
    x0, x1 = SLED_X
    f = x1 - 5.0
    (px, pz), (tx, tz) = PIVOT, THROTTLE
    s = block((x0, -142, BASE - 2.5), (x1, 82, BASE))
    s -= Pos(1458, 48, BASE) * Cylinder(14, 20) + Pos(1458, -58, BASE) * Cylinder(10, 20) + Pos(1455, 0, BASE) * Cylinder(15, 20) + Pos(1472, -118, BASE) * Cylinder(12, 20)
    face = block((f, -56, BASE), (x1, 56, 260)) + block((f, -16, 259), (x1, 16, 296))
    for y in MC_Y:
        face -= D.bar((f - 10, y, MC_Z), (x1 + 10, y, MC_Z), 19.1)
        for k in (-1, 1):
            face -= D.bar((f - 10, y, MC_Z + k * MC_BOLT), (x1 + 10, y, MC_Z + k * MC_BOLT), 4.05)
    s += face
    for e in (-1, 1):
        y0, y1 = sorted((e * 21.5, e * 26.5))
        s += side([(px, pz, 21.0), (px - 18, BASE - 1, 3.0), (f + 2, BASE - 1, 3.0), (f - 2, 193, 5.0)], y0, y1) - hole(1481.0, 146.0, 24.0) - hole(px, pz, 5.1)
        y0, y1 = sorted((e * 48.0, e * 51.0))
        s += side([(1445, BASE, 2.0), (f + 2, BASE, 2.0), (f + 2, 245, 2.0)], y0, y1) - hole(1494.0, 140.0, 14.0)
        y0, y1 = sorted((THROTTLE_Y + e * 9.0, THROTTLE_Y + e * 13.0))
        s += side([(tx, tz, 12.0), (tx - 16, BASE - 1, 2.0), (tx + 16, BASE - 1, 2.0)], y0, y1)
    s -= D.bar((tx, -130, tz), (tx, -70, tz), 5.05)
    s += block((f, -60, 296), (1577, 60, 298.5))                               # the reservoirs stand on this shelf
    s += side([(f, 262, 1.5), (f, 295, 1.5), (1565, 295, 1.5)], -2.0, 2.0)
    s -= Pos(1550, 0, 298) * Cylinder(12, 20)
    post = side([(1400, BASE, 3.0), (1428, BASE, 3.0), (CABLE[0] + 4, CABLE[2] + 6, 5.0)], -142.0, -139.0)
    post += block((CABLE[0], -142, CABLE[2] - 11), (CABLE[0] + 3, CABLE[1] + 9, CABLE[2] + 11))
    post -= D.bar((CABLE[0] - 5, *CABLE[1:]), (CABLE[0] + 9, *CABLE[1:]), 2.0)
    s += post
    s += block((1498, -112, BASE), (1502, -88, 222)) + side([(1502, BASE, 1.5), (1520, BASE, 1.5), (1502, 200, 1.5)], -101.5, -98.5) - D.bar((1490, -100, 208), (1510, -100, 208), 3.02)
    s += block((1496, -16, 260), (f + 1, 16, 263)) + block((1496, -16, 260), (1499, 16, 293)) - D.bar((1490, 0, 279), (1503, 0, 279), 8.1)
    for x in SLED_BOLTS:
        for y in RAIL_Y:
            s -= Pos(x, y, BASE) * Cylinder(4.1, 30)
    out = list(s.solids())
    out += D.bolt(10.0, (px, 26.55, pz), (px, -41.0, pz), (px, -26.55, pz))                        # brake pivot
    out += D.bolt(10.0, (tx, THROTTLE_Y + 13.05, tz), (tx, THROTTLE_Y - 27.0, tz), (tx, THROTTLE_Y - 13.05, tz))
    for y in MC_Y:
        for k in (-1, 1):
            out += D.bolt(7.9, (f - 0.05, y, MC_Z + k * MC_BOLT), (f + 24.0, y, MC_Z + k * MC_BOLT), (x1 + 6.4, y, MC_Z + k * MC_BOLT), nut=7.0)
    out += D.bolt(6.0, (1476, -100, 208), (1512, -100, 208), (1502.05, -100, 208))                  # throttle stop, its head towards the pedal
    switch = D.bar((1465, 0, 279), (1471, 0, 279), 11.0) + D.bar((1471, 0, 279), (1512, 0, 279), 8.0) + D.bar((1492.5, 0, 279), (1495.9, 0, 279), 11.0) - D.bar((1500, 0, 279), (1530, 0, 279), 7.0)
    out += switch.solids()                                                                          # push-pull over-travel switch (T.3.3)
    for x in SLED_BOLTS:
        for y in RAIL_Y:
            out += D.bolt(8.0, (x, y, BASE + 0.05), (x, y, RAIL_Z[0] - 10.5), (x, y, RAIL_Z[0] - 0.05))
    for k in (-1, 1):                                                                               # two springs that each return the throttle alone
        for i in range(3):
            y = THROTTLE_Y + k * (3.6 + 1.7 * i)
            out.append(Plane((tx, y, tz), z_dir=(0, 1, 0)) * Solid.make_torus(10.0, 0.75))
    return Compound(children=out)


def rails():
    """Two rectangular tubes along the car with the sled's holes, on two cross tubes welded between the bulkhead's lower supports."""
    out = []
    for y in RAIL_Y:
        a, b = (RAIL_X[0], y - 12.7, RAIL_Z[0]), (RAIL_X[1], y + 12.7, RAIL_Z[1])
        s = block(a, b) - block((a[0] - 1, a[1] + 1.65, a[2] + 1.65), (b[0] + 1, b[1] - 1.65, b[2] - 1.65))
        for x0 in SLED_BOLTS:
            for k in range(8):
                x = x0 - 25.0 * k
                s -= Pos(x, y, RAIL_Z[0]) * Cylinder(4.1, 60)
        out.append(s)
    for x in CROSS_X:
        half = 235.0
        a, b = (x - 12.7, -half, RAIL_Z[0] - CROSS_H), (x + 12.7, half, RAIL_Z[0])
        s = block(a, b) - block((a[0] + 1.65, a[1] - 1, a[2] + 1.65), (b[0] - 1.65, b[1] + 1, b[2] - 1.65))
        for n in ("FBS_L_L", "FBS_L_R"):
            p, q = D.frame_line(n)
            s -= D.bar(p, q, 12.72)
        s = min(s.solids(), key=lambda t: abs(t.bounding_box().center().Y))
        out.append(s)
    return Compound(children=[q for s in out for q in s.solids()])


# ------------------------------------------------------------------ all
def made():
    return {"steering column": steering_column(), "steering column support": column_support(), "steering rack beam": rack_beam(),
            "hand levers": hand_levers(), "switch panel": switch_panel(),
            "pedal box": Compound(children=[*brake_pedal().solids(), *throttle_pedal().solids()]), "pedal sled": sled(), "pedal rails": rails()}


def forward_reach():
    """The furthest forward any point of the brake pedal gets at full travel."""
    turn = Rot(0, math.degrees(TRAVEL / B.PEDAL_ARM), 0)
    return (Pos(PIVOT[0], 0, PIVOT[1]) * turn * Pos(-PIVOT[0], 0, -PIVOT[1]) * brake_pedal()).bounding_box().max.X


def strength():
    """Hand checks at the loads the rules and the driver give. Rows of (what, stress MPa, yield MPa)."""
    force, steel = 2000.0, 435.0                            # T.3.2.2's pedal load
    depth = 45.0
    rows = [("brake pedal plates at the balance bar, 2000 N", force * (PAD_Z - BAR[1]) / (2 * 5.0 * depth ** 2 / 6), steel)]
    span, a = CROSS_X[1] - CROSS_X[0], SLED_BOLTS[0] - CROSS_X[0]
    moment = force * (PAD_Z - RAIL_Z[1])                    # on the sled; two rails share it as a couple at its bolts
    w = moment / (SLED_BOLTS[1] - SLED_BOLTS[0]) / 2
    b = SLED_BOLTS[1] - CROSS_X[0]
    r = w * (b - a) / span
    m = max(abs(r * a), abs(r * (span - b)))
    i = (25.4 * 19 ** 3 - 22.1 * 15.7 ** 3) / 12 - 2 * 1.65 * 8.2 * 8.7 ** 2        # less the bolt holes
    rows.append(("pedal rails, 2000 N on the brake", m * 9.5 / i, steel))
    pull, arm = 600.0, (Vector(900, 0, 700) - (FOOT + UP * (LENGTH - BEARING))).length      # ESTIMATE: the driver's push on the wheel
    d, t = 31.75, 1.651
    rows.append(("column support, 600 N at the bearing", pull * arm / (math.pi / 32 * (d ** 4 - (d - 2 * t) ** 4) / d), steel))
    tie = max(k["compressionN"] for k in json.load(open(os.path.join(CAR, "car-systems", "systems.json")))["links"] if "front tie rod" in k["id"])
    m = 2 * tie * (RACK.Z - BEAM_Z) / 2
    rows.append(("rack beam, both tie rods pushing the same way", m / (math.pi / 32 * (25.4 ** 4 - 22.91 ** 4) / 25.4), steel))
    return rows


if __name__ == "__main__":
    print(f"brake pedal at {TRAVEL:.0f} mm of travel reaches x {forward_reach():.0f}; the master cylinders start at x {LAYOUT['boxes']['master cylinder (front brakes)']['min'][0]:.0f} and need 25 mm (F.8.6.3)")
    for what, s, y in strength():
        print(f"{what}: {s:.0f} MPa of {y:.0f} yield ({y / s:.1f} times)")
    if "--export" in sys.argv:
        for n, s in made().items():
            export_step(s, os.path.join(HERE, re.sub(r"[^a-zA-Z0-9]+", "_", n).strip("_") + ".step"))
