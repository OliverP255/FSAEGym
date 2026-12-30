"""The left front corner as solids: hub, upright, rotor, bearings, caliper envelope and wheel.

    python3 reference_car/car-corners/front_corner.py            # sizes, masses, bearing and hub strength
    python3 reference_car/car-corners/front_corner.py --check    # also clearances over full steer and wheel travel (1-2 min)
    python3 reference_car/car-corners/front_corner.py --export   # also writes the STEP files next to this file

Needs build123d. The team makes the hub, upright and rotor, so they are designed here. Bought parts are drawn from their
makers' published sizes (SOURCES below); the makers' own CAD files are not in the repository. The joints come from
../car-frame/suspension.py and steering.py, so moving a joint there moves the upright.

mm; origin at the wheel centre, x forward, y outboard, z up, wheel upright and straight ahead. The right corner mirrors.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
for d in ("car-frame", "car-systems"):
    sys.path.insert(0, os.path.join(os.path.dirname(HERE), d))
import brakes as B        # noqa: E402
import link_loads as K    # noqa: E402
import steering as St     # noqa: E402
import suspension as S    # noqa: E402
from build123d import (Axis, Box, Circle, Cone, Cylinder, Vector, GeomType, Location, Plane, Polygon, Pos, Rot, export_step,   # noqa: E402
                       extrude, fillet, make_face, Polyline, revolve)

IN = 25.4
SOURCES = {
    "wheel": "Keizer 10 in FSAE 4-lug, 2 in outer and 5 in inner half: drawings KA-08-07-8, KA-08-08 and 10i centre (keizerwheels.com)",
    "caliper": "Wilwood GP200 120-16888, flyer FL255 (wilwood.com)",
    "bearing": "SKF JL 26749 F/710 tapered roller bearing, sizes and ratings from bd_warehouse 0.3.0 (Apache-2.0)",
    "joint": "COM-6 spherical bearing: 3/8 bore, 0.8125 OD, 0.406 race, 8400 lbf static (motion.com); ball width 0.500 and 13 deg ESTIMATE",
}

# ---- wheel (Keizer). The seam is the joint between the two rim halves.
RIM_OUTER, RIM_INNER = 2.0 * IN, 5.0 * IN
SEAM = (RIM_INNER - RIM_OUTER) / 2                       # outboard of the wheel's centre plane
CENTRE_DEPTH, CENTRE_FLANGE, SHEET = 0.780 * IN, 0.300 * IN, 0.125 * IN
FACE = SEAM + SHEET + CENTRE_FLANGE - CENTRE_DEPTH       # the wheel's mounting face; the hub flange bears on it
BORE, BOLT_CIRCLE = 2.5 * IN, 4.25 * IN
RIM_CLEAR = 9.625 / 2 * IN                               # "brake clearance"
# inside radius of the inner half at each distance inboard of the seam, measured from Keizer's CAD
RIM_INSIDE = ((0.0, 79.4), (0.3, 92.0), (10.2, 110.7), (20.1, 121.9), (26.8, 122.2), (93.9, 122.2), (113.8, 123.5), (123.7, 124.0), (133.6, 133.0))

# ---- brake
ROTOR_R, ROTOR_T, ROTOR_Y = B.ROTOR_D / 2, 0.25 * IN, -14.0
MOUNT_H, MOUNT_HALF, MOUNT_HOLE, MOUNT_OFFSET = 1.10 * IN, 2.38 * IN / 2, 0.32 * IN, 0.86 * IN
CAL_IN, CAL_OUT, CAL_HALF, LUG_T = 1.33 * IN, 1.18 * IN, 3.85 * IN / 2, 9.6     # LUG_T scaled off the drawing
CAL_D1 = ROTOR_R - MOUNT_H                               # wheel axis to the line of the mounting holes
CAL_FACE = ROTOR_Y - MOUNT_OFFSET                        # the bracket face the caliper bolts to
CAL_TOP = 37.1                                           # body height above the holes: fits the flyer's "E" column to 0.1 mm
CAL_E = math.hypot(CAL_D1 + CAL_TOP, 43.1)               # outside radius on this rotor

# ---- hub and bearings. O arrangement: cone backs outward, preload set by the KM6 nut at the inboard end
BRG = dict(d=32.0, D=53.0, T=14.5, B=15.0, C=11.5, d1=43.4, a=11.0, C_kN=27.0, C0_kN=35.5, Y0=1.0, mass=0.11)
SHOULDER, NUT_FACE = -30.0, -94.0                        # y of the two cone backs
STUD_D, ROTOR_BOLT_D, ROTOR_BOLT_R = 12.0, 8.0, 36.0
AL, STEEL, IRON = 2.81e-6, 7.85e-6, 7.2e-6               # kg/mm^3: 7075-T6, 4130, cast iron

# ---- upright
JOINT_GAP, PLATE, LOWER_PLATE = 0.5 * IN + 2 * 3.2, 0.25 * IN, 5 / 16 * IN               # ball plus two spacers between the clevis plates, so the link can tilt
BOLT_HOLE, EDGE, HEAD = 9.6, 15.0, 6.0                   # AN6 bolt; hole centre to plate edge; bolt head height
WALL, SIDE, LEG = 0.25 * IN, 0.25 * IN, 20.0                         # leg plates: outboard wall, the other three sides of the box, half width
FLARE = 14.0                                             # how far a leg's plates widen at the housing, each side
BRACKET = 10.0                                           # caliper bracket
HOUSING_R, HOUSING_Y = 1.25 * IN, (-92.0, -32.0)        # 2.5 x 0.25 in tube, bored for the cups


def local(p):
    w = S.hard_points("front")["wheel"]
    return tuple(p[k] - w[k] for k in range(3))


def joints():
    """The upright's three joints, each with the lean of its bolt (deg, top inboard) square to its link at ride height."""
    h = S.hard_points("front")
    fv = S.front_view(h)
    upper = math.degrees(math.atan2(fv["ub"][1] - fv["U"][1], fv["ub"][0] - fv["U"][0]))
    arm, rack = St.arm_point(), St.R_IN
    tie = math.degrees(math.atan2(arm[2] - rack[2], arm[1] - rack[1]))
    return dict(lower=(local(h["lower_bj"]), 0.0), upper=(local(h["upper_bj"]), upper), tie=(local(arm), tie))


def turned(points):
    """Solid of revolution about the wheel axis from (radius, y) points."""
    return revolve(make_face(Polyline(*points, close=True)), Axis.Y)


def ycyl(r, y0, y1, x=0.0, z=0.0):
    return Pos(x, (y0 + y1) / 2, z) * Rot(90, 0, 0) * Cylinder(r, y1 - y0)


def yplate(sketch, y0, y1):
    """A sketch in (x, z) made into a plate from y0 to y1."""
    return extrude(Plane((0, y1, 0), x_dir=(1, 0, 0), z_dir=(0, -1, 0)) * sketch, y1 - y0)


def box(x, y, z):
    return Pos(*((a[0] + a[1]) / 2 for a in (x, y, z))) * Box(*(a[1] - a[0] for a in (x, y, z)))


def lobes(core, r, end, half, y0, y1):
    """Four-lobed flange: a core and four arms ending in bosses at radius r."""
    out = ycyl(core, y0, y1)
    for k in range(4):
        a = Rot(0, 45 + 90 * k, 0)
        out += a * (box((0, r), (y0, y1), (-half, half)) + ycyl(end, y0, y1, r))
    return out


def around(r, k):
    a = math.radians(45 + 90 * k)
    return r * math.cos(a), -r * math.sin(a)


def hub():
    """7075-T6, one piece: wheel flange, rotor flange and the bearing journals."""
    rotor_out, rotor_in = ROTOR_Y + ROTOR_T / 2, ROTOR_Y - ROTOR_T / 2
    j = BRG["d"] / 2
    body = turned([(9, NUT_FACE - 12), (14.8, NUT_FACE - 12), (14.8, NUT_FACE), (j, NUT_FACE), (j, SHOULDER), (21.5, SHOULDER), (21.5, rotor_in), (24, rotor_in),
                   (24, rotor_out), (30, rotor_out), (30, rotor_out + 8), (27, rotor_out + 8), (27, FACE - 10), (34, FACE - 10), (34, FACE),
                   (BORE / 2 - 0.05, FACE), (BORE / 2 - 0.05, FACE + 8), (20, FACE + 8), (20, -2), (9, -18)])
    body += lobes(30, ROTOR_BOLT_R, 9, 9, rotor_out, rotor_out + 8) + lobes(38, BOLT_CIRCLE / 2, 14, 14, FACE - 10, FACE)
    edges = [e for e in body.edges() if e.geom_type == GeomType.CIRCLE and abs(e.radius - j) < 0.01 and abs(e.center().Y - SHOULDER) < 0.01]
    body = fillet(edges, 1.2)                            # the cone's own corner is 1.6
    for k in range(4):
        x, z = around(BOLT_CIRCLE / 2, k)
        body -= ycyl(STUD_D / 2, FACE - 11, FACE + 1, x, z)
        x, z = around(ROTOR_BOLT_R, k)
        body -= ycyl(ROTOR_BOLT_D / 2 + 0.05, rotor_out - 1, rotor_out + 9, x, z)
    return body


def rotor(register=24.05):
    y0, y1 = ROTOR_Y - ROTOR_T / 2, ROTOR_Y + ROTOR_T / 2
    out = ycyl(ROTOR_R, y0, y1) - ycyl(register, y0 - 1, y1 + 1)
    for k in range(4):
        x, z = around(ROTOR_BOLT_R, k)
        out -= ycyl(ROTOR_BOLT_D / 2 + 0.05, y0 - 1, y1 + 1, x, z)
    return out


def bearings():
    """Cone and cup of both bearings as plain tapered rings (no rollers)."""
    b, out = BRG, []
    for back, s in ((SHOULDER, -1), (NUT_FACE, 1)):
        cone = turned([(b["d"] / 2, back), (b["d1"] / 2, back), (b["d1"] / 2 - 3.0, back + s * b["B"]), (b["d"] / 2, back + s * b["B"])])
        cb = back + s * b["T"]
        cup = turned([(b["D"] / 2, cb), (b["D"] / 2, cb - s * b["C"]), (b["D"] / 2 - 2.0, cb - s * b["C"]), (b["D"] / 2 - 4.5, cb)])
        out += [cone, cup]
    return out


def bearing_sets():
    """Both bearings in detail, as [[cone, cup, cage, *rollers], ...]. The outside sizes are the maker's; the raceway angles, the 23 rollers
    and the cage are ESTIMATE, since the maker offers its CAD only through a request form."""
    b, out = BRG, []
    race = lambda s, t: (115.7 - s) * t                      # noqa: E731  # raceways meet on the axis 115.7 mm from the cone's back
    ce, co, n = 0.2174, 0.1763, 23                           # tangents of the cup's and the cone's raceway angles
    j, middle, half = b["d"] / 2, math.atan(0.19685), math.atan((ce - co) / (1 + ce * co)) / 2
    for back, sgn in ((SHOULDER, -1), (NUT_FACE, 1)):
        y = lambda s, back=back, sgn=sgn: back + sgn * s     # noqa: E731
        cone = turned([(j, y(0)), (b["d1"] / 2, y(0)), (b["d1"] / 2, y(2.2)), (race(2.2, co), y(2.2)), (race(12.3, co), y(12.3)), (19.4, y(12.3)), (19.4, y(b["B"])), (j, y(b["B"]))])
        a, c = b["T"] - b["C"], b["T"]
        cup = turned([(b["D"] / 2, y(a)), (b["D"] / 2, y(c)), (race(c, ce), y(c)), (race(a, ce), y(a))])
        r0, r1 = ((115.7 - s) * math.tan(half) / math.cos(middle) for s in (2.7, 11.9))
        length = 9.2 / math.cos(middle)
        rollers = []
        for k in range(n):
            t = 2 * math.pi * k / n
            at = [Vector(race(s, 0.19685) * math.cos(t), y(s), race(s, 0.19685) * math.sin(t)) for s in (2.7, 11.9)]
            rollers.append(Plane(at[0], z_dir=at[1] - at[0]) * Pos(0, 0, length / 2) * Cone(r0 - 0.02, r1 - 0.02, length))
        mid = lambda s, d: race(s, 0.19685) + d              # noqa: E731
        cage = turned([(mid(1.4, 0.2), y(1.4)), (mid(1.4, 1.2), y(1.4)), (mid(13.6, 1.2), y(13.6)), (mid(13.6, 0.2), y(13.6))])
        for k in range(n):
            t = 2 * math.pi * k / n
            p = [Vector(race(s, 0.19685) * math.cos(t), y(s), race(s, 0.19685) * math.sin(t)) for s in (2.4, 12.2)]
            d = p[1] - p[0]
            cage -= Plane(p[0], z_dir=d) * Pos(0, 0, d.length / 2) * Cone(r0 + 0.15, r1 + 0.15, d.length)
        out.append([cone, cup, *cage.solids(), *rollers])
    return out


def hardware():
    """Nuts and heads that come close to other parts: (name, solid)."""
    out = [("KM6 nut", ycyl(22.5, NUT_FACE - 8.5, NUT_FACE) - ycyl(15, NUT_FACE - 9, NUT_FACE + 1))]
    for k in range(4):
        x, z = around(BOLT_CIRCLE / 2, k)
        out.append((f"stud head {k + 1}", ycyl(8.5, FACE - 15, FACE - 10, x, z)))
    y0, y1 = ROTOR_Y - ROTOR_T / 2 - 9.6, ROTOR_Y - ROTOR_T / 2     # the rotor nuts turn with the hub: checked as a ring
    out.append(("rotor nuts, turning", ycyl(ROTOR_BOLT_R + 7.5, y0, y1) - ycyl(ROTOR_BOLT_R - 7.5, y0 - 1, y1 + 1)))
    return out


def caliper():
    """Envelope from the flyer: body, lugs and the slot for the rotor. Ahead of the axle."""
    y_in, y_out = ROTOR_Y - ROTOR_T / 2 - CAL_IN, ROTOR_Y + ROTOR_T / 2 + CAL_OUT
    d = CAL_D1
    body = yplate(Polygon((d + 14, -CAL_HALF), (d + 26, -CAL_HALF), (d + CAL_TOP, -43.1), (d + CAL_TOP, 43.1), (d + 26, CAL_HALF), (d + 14, CAL_HALF),
                          (d - 3, 21), (d - 3, -21), align=None), y_in, y_out)
    for s in (-1, 1):
        for a, b in ((CAL_FACE, CAL_FACE + LUG_T), (2 * ROTOR_Y - CAL_FACE - LUG_T, 2 * ROTOR_Y - CAL_FACE)):
            body += ycyl(8.0, a, b, d, s * MOUNT_HALF) + box((d, d + 18), (a, b), (s * MOUNT_HALF - 8, s * MOUNT_HALF + 8))
        body -= ycyl(MOUNT_HOLE / 2, CAL_FACE - 1, CAL_FACE + LUG_T + 1, d, s * MOUNT_HALF)
    return body - ycyl(ROTOR_R + 2, ROTOR_Y - ROTOR_T / 2 - 0.5, ROTOR_Y + ROTOR_T / 2 + 0.5)


def clevis(at, lean, back, plate, width=2 * LEG):
    """Two plates about a joint, open inboard, with a wall `back` mm outboard of the bolt. Returns plates, wall, hole."""
    where = Pos(*at) * Rot(lean, 0, 0)
    g = JOINT_GAP / 2
    tab = Cylinder(EDGE, plate) + extrude(Plane.XY.offset(-plate / 2) * Polygon((-EDGE, 0), (EDGE, 0), (width / 2, back / 2), (width / 2, back), (-width / 2, back), (-width / 2, back / 2), align=None), plate)
    plates = [where * Pos(0, 0, s * (g + plate / 2)) * tab for s in (-1, 1)]
    wall = where * Pos(0, back + WALL / 2, 0) * Box(width, WALL, 2 * (g + plate))
    for s in (-1, 1):                                    # the 4 mm fillet weld inside each corner; it clears the joint's 10.3 mm race
        corner = [(back, s * g), (back - 4, s * g), (back, s * (g - 4))][::s]      # anticlockwise, or extrude goes the other way
        wall += where * extrude(Plane((-width / 2, 0, 0), x_dir=(0, 1, 0), z_dir=(1, 0, 0)) * Polygon(*corner, align=None), width)
    return plates, wall, where * Cylinder(BOLT_HOLE / 2, 60)


def flares(x, y, up):
    """A leg's two cross plates widen by FLARE each side where they meet the housing, so that no sharp corner is left there."""
    s, w = 1 if up else -1, LEG + FLARE
    corners = [(x - w, s * 20), (x + w, s * 20), (x + w, s * 27), (x + LEG, s * 52), (x - LEG, s * 52), (x - w, s * 27)]
    face = Polygon(*corners[::s], align=None)            # anticlockwise, or extrude goes the other way
    return yplate(face, y + 16.5, y + 16.5 + WALL) + yplate(face, y - 2, y - 2 + SIDE)


def upright():
    """Welded 4130: a turned bearing housing, two clevises on boxed legs, the steering arm and the caliper bracket."""
    j, (y0, y1) = joints(), HOUSING_Y
    outside = ycyl(HOUSING_R, y0, y1)
    body, holes = outside, []
    # lower leg
    (lx, ly, lz), lean = j["lower"]
    plates, wall, hole = clevis((lx, ly, lz), lean, 16.5, LOWER_PLATE)
    top = lz + JOINT_GAP / 2 + LOWER_PLATE
    body += plates[0] + plates[1] + wall + box((-LEG, LEG), (ly + 16.5, ly + 16.5 + WALL), (lz, -20)) + box((-LEG, LEG), (ly - 2, ly - 2 + SIDE), (top - 1, -20))
    for s in (-1, 1):
        body += box((s * (LEG - SIDE / 2) - SIDE / 2, s * (LEG - SIDE / 2) + SIDE / 2), (ly - 2, ly + 16.5 + WALL), (top - 1, -20))
    body += flares(lx, ly, False)
    holes.append(hole)
    # upper leg: its bolt leans inboard, so the side plates run up into the lower clevis plate and are trimmed there
    (ux, uy, uz), lean = j["upper"]
    plates, wall, hole = clevis((ux, uy, uz), lean, 16.5, PLATE)
    under = Pos(ux, uy, uz) * Rot(lean, 0, 0) * Pos(0, 0, -(JOINT_GAP / 2 + PLATE / 2) - 100) * Box(200, 200, 200)
    legs = box((ux - LEG, ux + LEG), (uy + 16.5, uy + 16.5 + WALL), (18, uz + 6)) + box((ux - LEG, ux + LEG), (uy - 2, uy - 2 + SIDE), (20, uz + 6))
    for s in (-1, 1):
        legs += box((ux + s * (LEG - SIDE / 2) - SIDE / 2, ux + s * (LEG - SIDE / 2) + SIDE / 2), (uy - 2, uy + 16.5 + WALL), (8, uz + 6))
    body += plates[0] + plates[1] + wall + (legs & under)
    holes.append(hole)
    # steering arm: two plates from the upper leg and housing back to the tie rod
    (tx, ty, tz), lean = j["tie"]
    where = Pos(tx, ty, tz) * Rot(lean, 0, 0)
    for s in (-1, 1):
        arm = Cylinder(EDGE, PLATE) + extrude(Plane.XY.offset(-PLATE / 2) * Polygon((0, -EDGE), (-tx - 12, -EDGE), (-tx - 12, 30), (30, 30), (0, EDGE), align=None), PLATE)
        body += where * Pos(0, 0, s * (JOINT_GAP / 2 + PLATE / 2)) * arm
    body += where * Pos(24, 5, 0) * Box(4, 34, JOINT_GAP + PLATE)
    holes.append(where * Cylinder(BOLT_HOLE / 2, 60))
    plate, bolts = caliper_bracket()
    body += plate
    holes += bolts
    # bores: cups against a central shoulder
    inner = SHOULDER - BRG["T"], NUT_FACE + BRG["T"]
    body -= ycyl(25.4, y0 - 10, y1 + 10) + ycyl(BRG["D"] / 2, inner[0], y1 + 10) + ycyl(BRG["D"] / 2, y0 - 10, inner[1])
    for h in holes:
        body -= h
    return body


def caliper_bracket():
    """The plate the caliper bolts to, with its two gussets, and its bolt holes."""
    holes = []
    d, m = CAL_D1, MOUNT_HALF
    y = (CAL_FACE - BRACKET, CAL_FACE)
    body = yplate(Polygon((0, -29), (30, -36), (52, -40), (52, 40), (30, 36), (0, 29), align=None), *y)
    for s in (-1, 1):
        body += box((50, d), y, (min(s * 21.5, s * (m + 10)), max(s * 21.5, s * (m + 10)))) + ycyl(10.0, *y, d, s * m)
        body += box((50, 58), y, (min(s * 15.5, s * 23), max(s * 15.5, s * 23))) - ycyl(6.0, y[0] - 1, y[1] + 1, 58, s * 15.5)     # 6 mm root radius
        body += extrude(Plane((0, 0, s * 26.0 - 2), x_dir=(1, 0, 0), z_dir=(0, 0, 1)) * Polygon((10, -88), (28, -80), (50, y[0]), (50, y[1]), (10, y[1]), align=None), 4)
        holes.append(ycyl(MOUNT_HOLE / 2, y[0] - 1, y[1] + 1, d, s * m))
    return body, holes


def rim():
    """The inner half as a shell from its measured inside radius; the outer half is outboard of every part here."""
    inside = [(r, SEAM - d) for d, r in RIM_INSIDE]
    return turned(inside + [(r + SHEET, y) for r, y in reversed(inside)])


def wheel_centre():
    return ycyl(7.375 / 2 * IN, FACE + CENTRE_DEPTH - CENTRE_FLANGE, FACE + CENTRE_DEPTH) + ycyl(5.975 / 2 * IN, FACE, FACE + CENTRE_DEPTH) - ycyl(BORE / 2, FACE - 1, FACE + 30)


# ---------------------------------------------------------------- strength of the hub and bearings
def reactions(force, yo, yi):
    """Forces (x, y, z) on the upright at bearing planes yo and yi, and the pads' force on the rotor, for a tyre force."""
    fx, fy, fz = force
    r = S.R_TYRE
    pad = -fx * r / B.R_EFF if fx < 0 else 0.0            # the caliper is ahead of the axle, so the pads push the rotor up

    def at(y, other):
        return (fx * (0 - other) / (y - other), 0.0, (fz * (0 - other) + fy * r + pad * (ROTOR_Y - other)) / (y - other))
    return at(yo, yi), at(yi, yo), pad


def bearing_loads(axle="front", shoulder=SHOULDER, nut_face=NUT_FACE, bore=18.0):
    """Per load case (link_loads.cases): reactions at the two pressure centres, equivalent static load, and the hub's
    von Mises stress at the outer bearing's shoulder (bending, with the half shaft's torque when driving)."""
    z = math.pi / 32 * (BRG["d"] ** 4 - bore ** 4) / BRG["d"]
    out = {}
    for name, (fx, fy, fz) in K.cases(axle).items():
        o, i, pad = reactions((fx, fy, fz), shoulder - BRG["a"], nut_face + BRG["a"])
        ro, ri = math.hypot(*o), math.hypot(*i)
        p0 = max(ro, ri, 0.5 * max(ro, ri) + BRG["Y0"] * (abs(fy) + 0.5 * min(ro, ri) / 1.8))
        m = fz * -shoulder + fy * S.R_TYRE + pad * (ROTOR_Y - shoulder)
        torque = max(0.0, fx) * S.R_TYRE
        out[name] = dict(outer=ro, inner=ri, p0=p0, s0=BRG["C0_kN"] * 1000 / p0, stress=math.hypot(math.hypot(m, fx * shoulder) / z, math.sqrt(3) * torque / (2 * z)))
    return out


def masses(parts):
    return {"hub": parts["hub"].volume * AL, "upright": parts["upright"].volume * STEEL, "rotor": parts["rotor"].volume * IRON,
            "two bearings": 2 * BRG["mass"]}


# ---------------------------------------------------------------- clearances
def matrix(axis, ang):
    import numpy as np
    k = np.array(axis)
    x = np.array([[0, -k[2], k[1]], [k[2], 0, -k[0]], [-k[1], k[0], 0]])
    return np.eye(3) + math.sin(ang) * x + (1 - math.cos(ang)) * x @ x


def links_seen_by_upright(dz, rack=0.0, axle="front", joints_=None):
    """Links as (name, outer, inner) in the upright's own frame, for wheel travel dz and rack travel `rack`; the steer angle;
    and how far each spherical joint is turned."""
    import numpy as np
    h = S.hard_points(axle)
    (l1, l2), (u1, u2), lb, ub = h["lower_in"], h["upper_in"], h["lower_bj"], h["upper_bj"]
    al, au = St.axis_unit(l1, l2), St.axis_unit(u1, u2)
    phi = S.solve(lambda a: S.rodrigues(lb, l1, al, a)[2] - lb[2] - dz, -0.6, 0.6) if dz else 0.0
    lb2 = S.rodrigues(lb, l1, al, phi)
    th = S.solve(lambda a: math.dist(S.rodrigues(ub, u1, au, a), lb2) - math.dist(lb, ub), -0.8, 0.8) if dz else 0.0
    ub2 = S.rodrigues(ub, u1, au, th)
    k0, k1 = np.array(St.axis_unit(lb, ub)), np.array(St.axis_unit(lb2, ub2))
    c = np.cross(k0, k1)
    s = np.linalg.norm(c)
    tilt = matrix(c / s, math.asin(s)) if s > 1e-12 else np.eye(3)
    arm, r_in = (St.arm_point(), St.R_IN) if axle == "front" else (K.TOE_OUT, K.TOE_IN)
    length, a0, l0 = math.dist(arm, r_in), np.array(lb), np.array(lb2)
    arm, r_in = np.array(arm), np.array(r_in) + [0, rack, 0]
    psi = S.solve(lambda p: np.linalg.norm(l0 + matrix(k1, p) @ tilt @ (arm - a0) - r_in) - length, -1.0, 1.0)
    R = matrix(k1, psi) @ tilt
    w = np.array(h["wheel"])

    def back(p):
        return tuple(a0 + R.T @ (np.array(p) - l0) - w)
    d = S.dampers()[axle]
    rows = [("lower fore", lb2, max(l1, l2)), ("lower aft", lb2, min(l1, l2)), ("upper fore", ub2, max(u1, u2)), ("upper aft", ub2, min(u1, u2)),
            ("tie rod" if axle == "front" else "toe link", l0 + R @ (arm - a0), r_in), ("pushrod", S.rodrigues(d["A"], l1, al, phi), d["Rp"])]
    # how far each spherical joint is turned from square to its bolt
    j, turn = joints_ or joints(), {}
    for key, normal in (("lower", np.cross(np.subtract(l1, lb2), np.subtract(l2, lb2))), ("upper", np.cross(np.subtract(u1, ub2), np.subtract(u2, ub2))), ("tie", None)):
        lean = math.radians(j[key][1])
        bolt = R @ np.array([0, -math.sin(lean), math.cos(lean)])
        if key == "tie":
            u = r_in - (l0 + R @ (arm - a0))
            turn[key] = 90 - math.degrees(math.acos(abs(bolt @ u) / np.linalg.norm(u)))
        else:
            turn[key] = math.degrees(math.acos(min(1.0, abs(bolt @ normal) / np.linalg.norm(normal))))
    return [(n, back(p), back(q)) for n, p, q in rows], math.degrees(psi), turn


def rod(p, q, start=0.0, length=170.0, r=K.OD / 2):
    """The outer end of a link, from `start` mm past its joint."""
    u = S.unit(tuple(q[k] - p[k] for k in range(3)))
    a = tuple(p[k] + start * u[k] for k in range(3))
    return Plane(a, z_dir=u) * Pos(0, 0, (length - start) / 2) * Cylinder(r, length - start)


def clearances(parts, axle="front", joints_=None, hardware_=None):
    """[(what, mm)]: fixed gaps first, then the smallest gap of each link over steer (front) and travel."""
    joints_, rows = joints_ or joints(), []

    def gap(a, b, x, y):
        rows.append((f"{a} to {b}", x.distance_to(y)))
    for a, b in (("caliper", "rim"), ("caliper", "wheel centre"), ("caliper", "hub"), ("upright", "rim"), ("upright", "rotor"), ("upright", "hub"),
                 ("outer joint", "upright"), ("outer joint", "caliper")):
        if a in parts:
            gap(a, b, parts[a], parts[b])
    (lx, ly, lz), _ = joints_["lower"]
    head = Pos(lx, ly, lz - JOINT_GAP / 2 - LOWER_PLATE - HEAD / 2) * Cylinder(8.3, HEAD)
    gap("lower joint bolt head", "rim", head, parts["rim"])
    for n, s in hardware() if hardware_ is None else hardware_:
        for other in ("upright", "caliper"):
            gap(n, other, s, parts[other])
    travel = St.lock()[0]
    racks = (-travel, 0.0, travel) if axle == "front" else (0.0,)
    others = [n for n in ("rim", "upright", "caliper", "rotor", "outer joint") if n in parts]
    low, joint_turn, steer = {}, {}, []
    for dz in (-S.TRAVEL, 0.0, S.TRAVEL):
        for rack in racks:
            links, psi, turn = links_seen_by_upright(dz, rack, axle, joints_)
            steer.append(psi)
            for k, v in turn.items():
                joint_turn[k] = max(joint_turn.get(k, 0.0), v)
            for n, p, q in links:
                solid = rod(p, q, 0.0 if n == "pushrod" else 20.0)      # a link's own cup is inside its clevis up to 20 mm
                for other in others:
                    d = solid.distance_to(parts[other])
                    if d < low.get((n, other), (1e9,))[0]:
                        low[n, other] = (d, f"travel {dz:+.0f}, steer {psi:+.0f}")
    rows += [(f"{n} to {o} ({at})", d) for (n, o), (d, at) in low.items()]
    return rows, joint_turn, (min(steer), max(steer))


def build():
    return sound({"hub": hub(), "upright": upright(), "rotor": rotor(), "caliper": caliper(), "rim": rim(), "wheel centre": wheel_centre()})


def sound(parts):
    for n, p in parts.items():
        if len(p.solids()) != 1 or not p.is_valid:
            raise SystemExit(f"{n}: {len(p.solids())} solids, valid {p.is_valid}: it must be one sound piece")
    return parts


if __name__ == "__main__":
    parts = build()
    print(f"mounting face {FACE:.1f} mm outboard of the wheel centre plane; caliper outside radius {CAL_E:.1f} mm in a rim clear to {RIM_CLEAR:.1f}")
    for n, m in masses(parts).items():
        print(f"  {n:13s} {m:5.2f} kg")
    for n, r in bearing_loads().items():
        print(f"  {n:22s} bearings {r['outer'] / 1000:6.1f} and {r['inner'] / 1000:6.1f} kN, static safety {r['s0']:4.1f}; hub bending {r['stress']:4.0f} MPa (7075-T6 yields at 503)")
    if "--check" in sys.argv:
        rows, turn, steer = clearances(parts)
        print(f"steer {steer[0]:+.1f} to {steer[1]:+.1f} deg, wheel travel +-{S.TRAVEL:.0f} mm")
        for n, d in sorted(rows, key=lambda r: r[1]):
            print(f"  {d:6.1f} mm  {n}")
        print("  joint angle, deg from square:", {k: round(v, 1) for k, v in turn.items()})
    if "--export" in sys.argv:
        for n in ("hub", "upright", "rotor"):
            export_step(parts[n], os.path.join(HERE, f"front_{n}.step"))
