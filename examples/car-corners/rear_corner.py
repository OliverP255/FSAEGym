"""The left rear corner as solids: driven hub, upright, rotor, bearings, half shaft joint, caliper envelope and wheel.

    python3 rear_corner.py            # sizes, masses, bearing and hub strength
    python3 rear_corner.py --check    # also clearances over the wheel travel (1-2 min)
    python3 rear_corner.py --export   # also writes the STEP files next to this file

Same wheel, caliper, bearings and joints as front_corner.py, which holds the shared parts. mm; origin at the wheel
centre, x forward, y outboard, z up.

The hub has the 22-tooth spline of the VW Golf Mk1 front hub. Two half shafts fit it: a complete aftermarket Golf Mk1
shaft (81 mm outer joint), shortened, which the parts budget covers; or RCV's FSAE tripod housing D4484 (65 mm), which
is lighter and dearer. Clearances use the larger Golf joint. The stub's nut clamps the hub, bearing cones, spacer tube
and joint together, so the spacer's length sets the bearing preload.
"""
import math
import os
import sys

import front_corner as F
from front_corner import (BOLT_CIRCLE, BORE, BRG, EDGE, FACE, JOINT_GAP, LEG, LOWER_PLATE, PLATE, ROTOR_BOLT_D, ROTOR_BOLT_R, ROTOR_T, ROTOR_Y,
                          SIDE, STUD_D, WALL, K, S, box, clevis, lobes, turned, ycyl)
from build123d import Box, Cylinder, GeomType, Plane, Polygon, Pos, Rot, export_step, extrude, fillet

SOURCES = {
    "spline and stub": "RCV D4484 STEP file (rcvperformance.com): tip diameter 24.26, spline 20 to 48 and thread 54 to 86 mm from the shoulder",
    "Golf joint": "81 mm outside, M20 x 1.5, 22 teeth (Cifam 607-005, spareto.com); 65 mm long ESTIMATE; stub taken as D4484's",
}
SPLINE_R, STUB = 24.26 / 2, dict(spline=(20.0, 48.0), thread=(54.0, 86.0))
SHOULDER, NUT_FACE = -22.0, -80.0            # y of the two cone backs
SPACER = 2.0                                 # ring between the inner cone and the joint's shoulder
JOINT_Y = NUT_FACE - SPACER                  # the joint's shoulder
SEAT = -12.0                                 # the stub nut's seat, inside the hub
HOUSING_Y = (-78.0, -24.0)
JOINT_R, JOINT_L = 40.5, 65.0
STEEL = F.STEEL                              # 4340, heat treated: 900 MPa yield ESTIMATE
FLANGE, BARREL = 7.0, 26.0
STUB_HEAD = 5.0


def joints():
    """The upright's three joints, each with the lean of its bolt (deg, top inboard) square to its link at ride height."""
    h = S.hard_points("rear")
    fv = S.front_view(h)
    upper = math.degrees(math.atan2(fv["ub"][1] - fv["U"][1], fv["ub"][0] - fv["U"][0]))
    lower = math.degrees(math.atan2(fv["lb"][1] - fv["L"][1], fv["lb"][0] - fv["L"][0]))
    o, i = K.TOE_OUT, K.TOE_IN
    return dict(lower=(local_r(h["lower_bj"]), lower), upper=(local_r(h["upper_bj"]), upper),
                tie=(local_r(o), math.degrees(math.atan2(o[2] - i[2], o[1] - i[1]))))


def local_r(p):
    w = S.hard_points("rear")["wheel"]
    return tuple(p[k] - w[k] for k in range(3))


def hub():
    """4340 steel, one piece. The spline is drawn at its tip diameter."""
    r_out, r_in = ROTOR_Y + ROTOR_T / 2, ROTOR_Y - ROTOR_T / 2
    j = BRG["d"] / 2
    body = turned([(SPLINE_R, NUT_FACE + 1), (j, NUT_FACE + 1), (j, SHOULDER), (21.5, SHOULDER), (21.5, SHOULDER + 3), (BARREL, SHOULDER + 3),
                   (BARREL, r_out), (30, r_out), (30, r_out + 6), (BARREL, r_out + 6), (BARREL, FACE - FLANGE), (32, FACE - FLANGE), (32, FACE),
                   (BORE / 2 - 0.05, FACE), (BORE / 2 - 0.05, FACE + 6), (28, FACE + 6), (28, FACE - 3), (21, FACE - 10), (21, SEAT), (SPLINE_R, SEAT)])
    body += lobes(30, ROTOR_BOLT_R, 8, 8, r_out, r_out + 6) + lobes(36, BOLT_CIRCLE / 2, 12, 11, FACE - FLANGE, FACE)
    body -= ycyl(21, r_out - 1, r_out + 7) + ycyl(21, FACE - FLANGE - 1, FACE + 1)
    body = fillet([e for e in body.edges() if e.geom_type == GeomType.CIRCLE and abs(e.radius - j) < 0.01 and abs(e.center().Y - SHOULDER) < 0.01], 1.2)
    for k in range(4):
        x, z = F.around(BOLT_CIRCLE / 2, k)
        body -= ycyl(STUD_D / 2, FACE - FLANGE - 1, FACE + 1, x, z)
        x, z = F.around(ROTOR_BOLT_R, k)
        body -= ycyl(ROTOR_BOLT_D / 2 + 0.05, r_out - 1, r_out + 7, x, z)
    return body


def outer_joint():
    """Envelope of the Golf joint with its stub: it turns with the hub."""
    stub = ycyl(11.1, JOINT_Y, JOINT_Y + STUB["thread"][1])
    return ycyl(JOINT_R, JOINT_Y - JOINT_L, JOINT_Y - 4) + ycyl(26.9, JOINT_Y - 5, JOINT_Y) + stub


def hardware():
    out = []
    for k in range(4):
        x, z = F.around(BOLT_CIRCLE / 2, k)
        out.append((f"stud head {k + 1}", ycyl(8.5, FACE - FLANGE - STUB_HEAD, FACE - FLANGE, x, z)))
    y1 = ROTOR_Y - ROTOR_T / 2
    out.append(("rotor nuts, turning", ycyl(ROTOR_BOLT_R + 7.5, y1 - 9.6, y1) - ycyl(ROTOR_BOLT_R - 7.5, y1 - 10.6, y1 + 1)))
    return out


def leg(at, lean, plate, end):
    """A clevis and the boxed leg that joins it to the housing; `end` is the leg's z at the housing."""
    x, y, z = at
    up = z > 0
    plates, wall, hole = clevis(at, lean, 16.5, plate)
    far = z - 6 if up else z + 6
    zs = (min(end, far), max(end, far))
    body = box((x - LEG, x + LEG), (y + 16.5, y + 16.5 + WALL), zs) + box((x - LEG, x + LEG), (y - 2, y - 2 + SIDE), zs)
    for s in (-1, 1):
        c = x + s * (LEG - SIDE / 2)
        body += box((c - SIDE / 2, c + SIDE / 2), (y - 2, y + 16.5 + WALL), zs)
    # stop the leg at the clevis plate nearer the housing
    side = 1 if up else -1
    keep = Pos(*at) * Rot(lean, 0, 0) * Pos(0, 0, -side * (JOINT_GAP / 2 + plate / 2 + 100)) * Box(200, 200, 200)
    return plates[0] + plates[1] + wall + (body & keep), hole


def upright():
    """Welded 4130, as at the front: bearing housing, two boxed legs, a clevis for the toe link and the caliper bracket."""
    j, (y0, y1) = joints(), HOUSING_Y
    body, holes = ycyl(F.HOUSING_R, y0, y1), []
    for part, hole in (leg(*j["lower"], LOWER_PLATE, -8.0), leg(*j["upper"], PLATE, 8.0)):
        body += part
        holes.append(hole)
    (tx, ty, tz), lean = j["tie"]
    where = Pos(tx, ty, tz) * Rot(lean, 0, 0)
    for s in (-1, 1):
        arm = Cylinder(EDGE, PLATE) + extrude(Plane.XY.offset(-PLATE / 2) * Polygon((0, -EDGE), (-tx - 15, -22), (-tx - 15, 22), (0, EDGE), align=None), PLATE)
        body += where * Pos(0, 0, s * (JOINT_GAP / 2 + PLATE / 2)) * arm
    body += where * Pos(26, 0, 0) * Box(4, 34, JOINT_GAP + PLATE)
    holes.append(where * Cylinder(F.BOLT_HOLE / 2, 60))
    plate, bolts = F.caliper_bracket()
    body += plate
    holes += bolts
    inner = SHOULDER - BRG["T"], NUT_FACE + BRG["T"]
    body -= ycyl(25.4, y0 - 10, y1 + 10) + ycyl(BRG["D"] / 2, inner[0], y1 + 10) + ycyl(BRG["D"] / 2, y0 - 10, inner[1])
    for h in holes:
        body -= h
    return body


def build():
    return F.sound({"hub": hub(), "upright": upright(), "rotor": F.rotor(BARREL + 0.05), "caliper": F.caliper(), "rim": F.rim(),
                    "wheel centre": F.wheel_centre(), "outer joint": outer_joint()})


def masses(parts):
    return dict(F.masses(parts), hub=parts["hub"].volume * STEEL)


if __name__ == "__main__":
    parts = build()
    for n, m in masses(parts).items():
        print(f"  {n:13s} {m:5.2f} kg")
    print(f"  stub: spline in the hub over {STUB['spline'][1] - STUB['spline'][0]:.0f} mm; thread from {JOINT_Y + STUB['thread'][0]:.0f} to {JOINT_Y + STUB['thread'][1]:.0f}, nut seat at {SEAT:.0f}")
    for n, r in F.bearing_loads("rear", SHOULDER, NUT_FACE, 2 * SPLINE_R).items():
        print(f"  {n:22s} bearings {r['outer'] / 1000:6.1f} and {r['inner'] / 1000:6.1f} kN, static safety {r['s0']:4.1f}; hub {r['stress']:4.0f} MPa (4340 yields at 900, ESTIMATE)")
    if "--check" in sys.argv:
        rows, turn, _ = F.clearances(parts, "rear", joints(), hardware())
        print(f"wheel travel +-{S.TRAVEL:.0f} mm")
        for n, d in sorted(rows, key=lambda r: r[1]):
            print(f"  {d:6.1f} mm  {n}")
        print("  joint angle, deg from square:", {k: round(v, 1) for k, v in turn.items()})
    if "--export" in sys.argv:
        for n in ("hub", "upright", "rotor"):
            export_step(parts[n], os.path.join(F.HERE, f"rear_{n}.step"))
