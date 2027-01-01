"""Coil-over damper. The function gives a list of separate solid bodies, in mm."""
import math

from kit import (block, from_cad, hexagon, hull2, put, rod, spring, thread, tube, turned, union)


def damper(length=200.0):
    """Upper eye at the origin, lower eye at z = -length, bolts along y, reservoir towards +x. Full length is 200 and the travel 56."""
    from build123d import Axis, Box, Cylinder, GeomType, Plane, Polyline, Pos, Rot, extrude, fillet, make_face
    down = lambda m: put(m, (0, 0, 0), (0, 0, -1), (1, 0, 0))               # noqa: E731  from here on, z runs from the upper eye to the lower
    eye, thick, res = 11.4, 13.7, 48.0
    # upper head: eye, collar round the body, and the arm to the reservoir, in one casting
    lug = Rot(90, 0, 0) * Cylinder(eye, thick) + Pos(0, 0, 9) * Box(2 * eye, thick, 18)
    collar = Pos(0, 0, 23.2) * Cylinder(18.9, 15.8)
    arm = extrude(Plane.XZ.offset(-7.5) * make_face(Polyline((9, 5), (19, 8), (45, 27), (50, 44), (33, 44), (33, 35), (22, 28), (9, 28), close=True)), 15)
    cup = Pos(res, 0, 44.5) * Cylinder(16.9, 9)
    h = lug + collar
    h = fillet([e for e in h.edges().filter_by(GeomType.CIRCLE) if abs(e.radius - 18.9) < 0.01], 1.5)
    head = union(from_cad(h), from_cad(fillet(arm.edges().filter_by(Axis.Y), 2.0)), from_cad(fillet(cup.edges().group_by(Axis.Z)[0], 3.0)))
    pocket = hull2((22, 14.5, 1.8), (41, 28.5, 1.8), (37.5, 32, 1.8), (24, 23, 1.8)).extrude(40)      # the arm is hollowed on both sides
    for y in (-4.0, 44.0):
        head -= put(pocket, (0, y, 0), (0, -1, 0), (1, 0, 0))
    tilt, at = (0.515, 0, -0.857), (res - 1.0, 0, 43.0)                    # the compression knob leans out and back towards the eye
    head += put(turned([(0, -4), (10.2, -4), (10.2, 23.0), (9.4, 24.0), (0, 24.0)]), at, tilt, (0, 1, 0)) ^ block((-100, -100, -100), (100, 100, 48.9))
    head += put(turned([(0, 0), (4.2, 0), (4.2, 14.5), (3.6, 15.2), (0, 15.2)]) - hexagon(4, 13, 20, (False, False)), (res + 7.5, 0, 46), (0.86, 0, -0.51)) ^ block((0, -20, 20), (100, 20, 48.9))
    head -= put(rod(5.55, -20, 20), (0, 0, 0), (0, 1, 0)) + rod(14.5, 24, 40) + rod(14.4, 43, 60).translate((res, 0, 0)) + put(rod(2.5, 0, 34), (12, 0, 25), (1, 0, 0.62))
    knob = turned([(0, 24.2), (8.9, 24.2), (8.9, 32.2), (7.7, 33.2), (0, 33.2)])
    for k in range(30):
        knob -= rod(0.45, 25.2, 31.6).rotate((0, 0, 12 * k)).translate((8.95 * math.cos(math.radians(12 * k)), 8.95 * math.sin(math.radians(12 * k)), 0))
    knob -= block((-5.5, -0.6, 32.4), (5.5, 0.6, 34))
    knob = put(knob, at, tilt, (0, 1, 0))
    # body with its thread for the spring's seat, and its end cap
    end = 118.0                                                            # where the body ends, and the shaft comes out
    lead = 1.5
    body = union(rod(14.45, 24.2, 31.5), thread(32, lead, 31.3, 78), rod(15.0, 77.9, end - 4), turned([(0, end - 4.1), (15.9, end - 4.1), (15.9, end - 1), (15, end), (0, end)]))
    body -= rod(13.0, 30, end - 9) + rod(6.1, 20, end + 1)
    seat = turned([(0, 46.0), (17.5, 46.0), (19.5, 47.8), (25.3, 48.3), (25.3, 52.7), (17.4, 52.7), (17.4, 54.4), (0, 54.4)])
    seat -= thread(32, lead, 44, 56, hole=True)
    for k in range(8):                                                     # notches for a hook spanner
        seat -= block((23.2, -2.2, 40), (30, 2.2, 60)).rotate((0, 0, 45 * k))
    piston = rod(12.95, 86 - (200 - length), 98 - (200 - length)) - rod(4.9, 60, 120) - union(*[rod(1.6, 50, 120).translate((9 * math.cos(1.047 * k), 9 * math.sin(1.047 * k), 0)) for k in range(6)])
    # everything below moves up when the damper is pressed
    up = 200.0 - length
    low = 200.0 - up
    foot = low - 24.1                                                      # the lower spring seat's outer face
    shaft = union(rod(6.0, 99 - up, low - 20.5), rod(4.85, 80 - up, 99.1 - up)) - rod(2.0, 70, low - 12)
    nut = hexagon(13, 79.9 - up, 85.9 - up) - rod(4.87, 60, 90)
    stop = turned([(0, low - 46), (9.0, low - 46), (12.5, low - 44.5), (13.7, low - 41.5), (12.5, low - 38.8), (10.5, low - 37.6), (11.5, low - 35.8), (10.5, low - 34.5), (0, low - 34.5)])
    stop -= rod(6.05, 60, low)
    cup2 = turned([(0, foot - 4.6), (17.4, foot - 4.6), (17.4, foot - 3.3), (25.7, foot - 3.3), (25.7, foot - 0.5), (25.2, foot), (0, foot)])
    cup2 -= rod(10.55, foot - 10, foot + 1)
    slot = block((0, -6.1, foot - 10), (30, 6.1, foot + 1))                # the seat slips on sideways over the shaft
    cup2 -= slot
    e = Rot(90, 0, 0) * Cylinder(eye - 0.4, thick) + Pos(0, 0, -11) * Box(2 * (eye - 0.4), thick, 22)
    e = e + Pos(0, 0, -21.5) * Cylinder(10.4, 5) + Pos(0, 0, -23.3) * Cylinder(13.0, 1.4)
    lower = from_cad(e).translate((0, 0, low)) ^ rod(40, low - 24.0, low + 30)
    lower -= rod(6.02, low - 30, low - 20.45) + put(rod(5.55, -20, 20), (0, 0, low), (0, 1, 0)) + rod(2.0, low - 21, low - 11)
    red = turned([(0, 11.1), (3.5, 11.1), (3.5, 12.4), (7.0, 12.4), (7.0, 15.6), (6.2, 16.6), (0, 16.6)])
    for k in range(20):
        red -= rod(0.5, 12, 15.8).translate((7.1 * math.cos(math.radians(18 * k)), 7.1 * math.sin(math.radians(18 * k)), 0))
    red = put(red, (0, 0, low - 11.85), (1, 0, 0))
    # reservoir
    gas = [(0, 49.02), (16.9, 49.02)]
    for a in (54.0, 56.6, 59.2):
        gas += [(16.9, a - 0.5), (16.4, a), (16.9, a + 0.5)]
    gas += [(16.9, 60.5), (16.05, 61.0), (16.05, 100.5), (16.9, 101.0)]
    for a in (102.5, 105.1, 107.7):
        gas += [(16.9, a - 0.5), (16.4, a), (16.9, a + 0.5)]
    gas += [(16.9, 112.5), (16.0, 113.4), (0, 113.4)]
    can = union(turned(gas), rod(14.35, 44, 49.1)) - rod(14.0, 43, 104)
    can += turned([(0, 113.3), (7.5, 113.3), (6.6, 117), (0, 117)]) - rod(0.8, 110, 130)
    valve = hexagon(10.5, 117.05, 121.2) + turned([(0, 121), (4.4, 121), (2.2, 122.9), (0, 122.9)]) - rod(0.8, 110, 130)
    move = (res, 0, 0)
    floating = (turned([(0, 78), (13.95, 78), (13.95, 92), (0, 92)]) - rod(11.5, 82, 95) - (rod(15, 84, 87) - rod(12.9, 84, 87)))
    coil = spring(52.4, 8.5, 52.75, foot - 3.35, 6.8)
    bush = lambda z: put(tube(5.5, 4.05, -7.5, 7.5), (0, 0, z), (0, 1, 0))  # noqa: E731
    parts = [head, body, can.translate(move), lower, shaft, coil, seat, cup2, stop, piston, nut, floating.translate(move), valve.translate(move), knob, red, bush(0), bush(low)]
    return [down(m) for m in parts]


def damper_at_ride():
    """The same damper pressed 14 mm, as it stands under the car's weight."""
    return damper(186.0)
