"""Brackets for the battery, ECU, radiator and seat, as parts to make: 3 mm steel tabs welded to the frame, aluminium trays.

    python3 mounts.py [--export]
"""
import os
import re
import sys

from build123d import Box, Circle, Compound, Cylinder, Plane, Polyline, Pos, Vector, export_step, extrude, make_face, make_hull

from body import block, tubes_near
import drivetrain as D

HERE = os.path.dirname(os.path.abspath(__file__))
BATTERY = (38.0, -234.5, 100.0), (152.0, -165.5, 198.0)  # the real parts in place, from inputs/cad
ECU = (22.0, 158.0, 200.5), (172.0, 249.1, 232.6)
RADIATOR = (-347.7, 335.0, 159.9), (-68.3, 435.0, 490.1)
SEAT_SIDE = 215.0, 212.9                                 # the seat's side at z 116 and at z 150 where its brackets bolt on


def along(name, x):
    a, b = D.frame_line(name)
    return a + (b - a) * ((x - a.X) / (b.X - a.X))


def cope(s, at, reach=60.0):
    """A weldment without the frame tubes that it is welded to."""
    for p, q, d in tubes_near(at, reach):
        s = s - D.bar(p, q, d / 2 + 0.02)
    return max(s.solids(), key=lambda t: t.volume)


def across(x, points, t=3.0):
    """A plate square to the car's length at x with the outline `points` (y, z)."""
    pl = Plane((x, 0, 0), x_dir=(0, 1, 0), z_dir=(1, 0, 0))
    return pl * extrude(make_face(Polyline(*points, close=True)), t)


def battery_box():
    """A 2 mm aluminium tray and hold-down strap, on a 3 mm steel shelf from the right lower side impact tube."""
    (x0, y0, z0), (x1, y1, z1) = BATTERY
    tray = block((x0 - 3, y0 - 3, z0 - 2.1), (x1 + 3, y1 + 3, z0 + 40)) - block((x0 - 1, y0 - 1, z0 - 0.1), (x1 + 1, y1 + 1, z0 + 60))
    a, b = x0 + 12, x0 + 32
    strap = block((a, y0 - 5.1, z0 + 20), (b, y1 + 5.1, z1 + 2.6)) - block((a - 1, y0 - 3.1, z0), (b + 1, y1 + 3.1, z1 + 0.6))
    rivets = [D.bar((a + 10, y, z0 + 30), (a + 10, y + s * 5.0, z0 + 30), 2.4) for y, s in ((y0 - 6.1, 1), (y1 + 6.1, -1))]
    for r in rivets:
        tray, strap = tray - r, strap - r
    tube = along("SIL_R", (x0 + x1) / 2)
    shelf = block((x0 + 10, tube.Y - 2, z0 - 5.2), (x1 - 10, y1, z0 - 2.2)) + block((x0 + 10, tube.Y - 2, 66), (x1 - 10, tube.Y + 1, z0 - 2.2))
    return Compound(children=[*tray.solids(), *strap.solids(), *rivets, cope(shelf, tube)])


def ecu_plate():
    """A 2 mm steel plate under the ECU, welded to the Main Hoop and to the side impact diagonal, with four rubber mounts' screws."""
    (x0, y0, z0), (x1, y1, _) = ECU
    z = z0 - 5.0
    outline = make_hull([e for x, y, r in ((x0 + 8, y0 + 8, 8), (x1 - 8, y0 + 8, 8), (x1 - 8, 292, 8), (4, 303, 8), (x0 + 8, y1, 8)) for e in (Pos(x, y) * Circle(r)).edges()])
    s = Pos(0, 0, z) * extrude(outline, 2.0) - Pos((x0 + x1) / 2, (y0 + y1) / 2, z) * Cylinder(30, 20)
    s -= Pos(9, 209, z) * Cylinder(13, 20) + Pos(9, 188, z) * Cylinder(13, 20) + Pos(9, 198.5, z) * Box(26, 21, 20)         # the fuel hoses rise past its corner
    pads = [Pos(x, y, z + 3.45) * Cylinder(6.0, 2.85) for x in (x0 + 10, x1 - 10) for y in (y0 + 10, y1 - 10)]
    return Compound(children=[cope(s, Vector(80, 300, z), 200.0), *pads])


def radiator_brackets():
    """Four tabs from the Main Hoop Bracing Supports to the radiator's end tanks, each with a rubber pad."""
    y = RADIATOR[0][1]
    out = []
    for name, x, z in (("MHBS_L_L", -110.0, RADIATOR[0][2] + 15), ("MHBS_L_L", -310.0, RADIATOR[0][2] + 15), ("MHBS_U_L", -110.0, RADIATOR[1][2] - 25), ("MHBS_U_L", -310.0, RADIATOR[1][2] - 25)):
        c = along(name, x)
        up = 1 if z > c.Z else -1
        if name == "MHBS_L_L" and x > -200:               # up inside the side pod's floor
            web = across(x, [(c.Y - 6, c.Z + 8), (c.Y + 10, c.Z), (318, 145), (y - 7, z - 18), (y - 7, z + 12), (y - 14, z + 12), (303, 145)])
        else:
            web = across(x, [(c.Y - 6, c.Z + up * 8), (c.Y + 14, c.Z), (y - 7, z - up * 18), (y - 7, z + up * 12), (y - 14, z + up * 12)])
        web += block((x - 11, y - 7.0, z - 12), (x + 14, y - 4.0, z + 12))
        pad = block((x - 11, y - 3.95, z - 12), (x + 14, y - 0.6, z + 12))
        out += [cope(web, c), pad]
    return Compound(children=out)


def seat_brackets():
    """A tab each side from the lower side impact tubes to the seat's sides, and a tube from the Shoulder Harness Bar to its back."""
    out, x = [], 470.0
    c = along("SIL_L", x)
    side = lambda z: SEAT_SIDE[0] + (SEAT_SIDE[1] - SEAT_SIDE[0]) * (z - 116) / 34 + 0.15                # noqa: E731
    web = across(x, [(c.Y - 8, c.Z + 8), (c.Y + 6, c.Z + 8), (c.Y + 2, 125), (side(162), 162), (side(104), 104), (c.Y - 16, 100)])
    flange = across(x - 14, [(side(104), 104), (side(104) + 3, 104), (side(162) + 3, 162), (side(162), 162)], 31.0)
    web += flange
    tab = cope(web, c)
    for z in (118.0, 148.0):
        tab -= D.bar((x - 7, side(z) - 5, z), (x - 7, side(z) + 8, z), 3.05)
    out += [tab, tab.mirror(Plane.XZ)]
    a, b = Vector(0, 0, 720), Vector(182.7, 0, 712)
    u = (b - a).normalized()
    brace = D.bar(a, b, 9.525) - D.bar(a - u, b + u, 9.525 - 1.245) - D.bar((0, -50, 720), (0, 50, 720), 12.72)
    n = Vector(1, 0, 0)                                # square to the seat's back
    foot = Vector(179.6, 0, 712)
    brace -= Plane(foot, z_dir=n) * Pos(0, 0, 50) * Cylinder(80, 100)
    disc = Plane(foot, z_dir=n) * Pos(0, 0, 1.5) * Cylinder(25, 3)
    return Compound(children=[*out, *[max(q.solids(), key=lambda t: t.volume) for q in (brace, disc)]])


def made():
    return {"battery box": battery_box(), "ECU plate": ecu_plate(), "radiator brackets": radiator_brackets(), "seat brackets": seat_brackets()}


if __name__ == "__main__":
    for n, s in made().items():
        print(n, len(s.solids()), "solids", round(sum(q.volume for q in s.solids()) / 1000), "cm3")
        if "--export" in sys.argv:
            export_step(s, os.path.join(HERE, re.sub(r"[^a-zA-Z0-9]+", "_", n) + ".step"))
