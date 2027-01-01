"""The steering rack and the steering wheel's quick release. Each function gives a list of separate solid bodies, in mm."""
import math

import numpy as np
from kit import (IN, block, bolt_head, from_cad, hexagon, hull2, involute_gear, prism, put, rod, splined, thread, tube, turned,
                 union)
from manifold3d import Manifold

M, TEETH = IN / 16, 24                                                     # 16 pitch, 24 teeth: 4.71 in of travel a turn
LOW = 25.0                                                                 # the pinion's axis is this far below the rack's


def _rack_bar():
    """Toothed bar along y, in the rack's frame, with a tooth gap where the pinion's tooth points up."""
    half = 15.225 * IN / 2
    bar = rod(0.875 * IN / 2, -half + 3.2, half - 3.2)
    line = LOW - M * TEETH / 2                                             # the pitch line, below the rack's axis
    pitch, tan = math.pi * M, math.tan(math.radians(20))
    bar -= block((-20, -20, -53), (20, -(line + M), 53))
    for k in range(-10, 11):
        y = k * pitch
        w = lambda d: pitch / 4 + 0.02 + d * tan                           # noqa: E731  half the gap's width, d below the pitch line
        g = [(y - w(M + 1), -(line + M + 1)), (y + w(M + 1), -(line + M + 1)), (y + w(-1.25 * M), -(line - 1.25 * M)), (y - w(-1.25 * M), -(line - 1.25 * M))]
        bar -= put(prism([(-b, a) for a, b in g], -20, 20), (0, 0, 0), (1, 0, 0), (0, -1, 0))
    for s in (1, -1):
        bar -= put(thread(IN / 4, IN / 28, -1, 20, hole=True), (0, 0, s * half), (0, 0, -s))
    return bar, half


def rack():
    """Rack and pinion with two clamp mounts. Rack along y, mounts' bolting face at x = +25.4, and the splined input points to -x."""
    from build123d import Box, Cylinder, Pos
    # in the turned frame: z along the rack, y up, x towards the steering column
    bar, half = _rack_bar()
    tube_r, mid = 16.0, 44.4
    line = [(0, 0), (19.0, 0), (19.0, mid - 6), (17.6, mid), (17.6, mid + 7), (tube_r, mid + 9)]
    for z in (66.0, 85.05, 104.1, 123.15):                                 # grooves that place the clamps, 0.750 in apart
        line += [(tube_r, z - 0.6), (tube_r - 0.5, z - 0.3), (tube_r - 0.5, z + 0.3), (tube_r, z + 0.6)]
    line += [(tube_r, 11.5 * IN / 2 - 1), (tube_r - 1, 11.5 * IN / 2), (0, 11.5 * IN / 2)]
    arm = turned(line)
    house = union(arm, arm.mirror((0, 0, 1)))
    # the pinion's chamber: a drum along x, joined to the tube by straight webs
    drum = put(rod(25.5, -19.0, 19.0), (0, -LOW, 0), (1, 0, 0))
    web = put(prism([(-40, -10), (-24, 8), (24, 8), (40, -10), (36, -18), (21, -42), (-21, -42), (-36, -18)], -16, 16), (0, 0, 0), (-1, 0, 0), (0, 0, 1))
    house += union(drum, web)
    spots = [(27.4 * math.cos(math.radians(a)), 27.4 * math.sin(math.radians(a))) for a in (17, 163, 270)]
    lobes = [(a, b, 5.6) for a, b in spots]
    for s in (1, -1):                                                      # the face each cover bolts to
        pad = hull2((0, 0, 24.5), *lobes)
        house += put(pad.extrude(4.0), (s * 17.5, -LOW, 0), (s, 0, 0), (0, 0, -s))
    boss = put(rod(13.5, 0, 22.5), (0, 0, 0), (0, 1, 0))                    # the adjuster's boss on top
    house += boss
    hollow = [rod(11.9, -130, 130), rod(12.6, -11.5 * IN / 2 - 1, -11.5 * IN / 2 + 20), rod(12.6, 11.5 * IN / 2 - 20, 11.5 * IN / 2 + 1),
              put(rod(21.5, -14.5, 14.5), (0, -LOW, 0), (1, 0, 0)), put(rod(16.05, -30, 30), (0, -LOW, 0), (1, 0, 0)),
              put(rod(9.6, 0, 30), (0, 0, 0), (0, 1, 0)), put(thread(22, 1.5, 10, 24, hole=True), (0, 0, 0), (0, 1, 0))]
    for s in (1, -1):
        for a, b in spots:
            tap = thread(0.19 * IN, IN / 32, 8, 23, hole=True)
            hollow.append(put(tap, (0, -LOW + b, a), (s, 0, 0), (0, 0, 1)))
    house -= union(*hollow)
    parts = [house, bar]
    for s in (1, -1):                                                      # bushes, and the stops screwed on the bar's ends
        bush = tube(12.55, 0.875 * IN / 2 + 0.03, 11.5 * IN / 2 - 19.9, 11.5 * IN / 2 - 0.5)
        stop = turned([(0, half - 3.15), (13.0, half - 3.15), (14.2, half - 2.6), (14.2, half - 0.9), (11.5, half - 0.9), (11.0, half), (0, half)]) - rod(4, 180, 200)
        stop += turned([(0, half - 5.5), (13.6, half - 5.5), (14.0, half - 5.1), (14.0, half - 3.1), (0, half - 3.1)]) - rod(0.875 * IN / 2 + 0.03, 180, half - 3.16)
        parts += [m if s > 0 else m.mirror((0, 0, 1)) for m in (bush, stop)]
    # pinion, its bearings and splined end
    pin = union(involute_gear(M, TEETH, -12.5, 12.5), rod(10.0, -21.4, 21.4), rod(8.1, 21.3, 30.5), rod(7.0, 30, 50.8), rod(4.0, -36, -21))
    spline = splined(0.625 * IN, 36, 31.0, 50.2) - rod(20, 42.0, 44.6) + rod(6.9, 41, 46)
    ends = turned([(0, 30), (7.2, 30), (7.95, 31), (7.95, 49.8), (7.2, 50.8), (0, 50.8)])
    pin = (pin ^ (rod(40, -40, 30.5) + ends)) + (spline ^ ends) - thread(5 / 16 * IN, IN / 24, 32, 52, hole=True)
    # a pinion tooth points up into a gap of the bar
    parts.append(put(pin, (0, -LOW, 0), (1, 0, 0), (0, 1, 0)))
    for s in (1, -1):
        b = union(tube(16.0, 14.0, 14.8, 21.4), tube(12.2, 10.03, 14.8, 21.4), tube(14.2, 12.0, 15.6, 20.6))
        parts.append(put(b, (0, -LOW, 0), (s, 0, 0), (0, 1, 0)))
    # covers: a ring round the bearing, three spokes and three screw bosses, as on the maker's drawing
    for s in (1, -1):
        plate = hull2((0, 0, 22.0), *lobes).extrude(5.5)
        plate -= Manifold.extrude(hull2((0, 0, 19.0)) - hull2((0, 0, 13.0)), 9).translate((0, 0, 2.2)) ^ union(
            *[prism([(0, 0)] + [(40 * math.cos(math.radians(t)), 40 * math.sin(math.radians(t))) for t in range(a, a + 101, 20)], 0, 9) for a in (-87 + 17, 40, 160)])
        for a, b in spots:
            plate += rod(5.2, 0, 6.4).translate((a, b, 0))
        plate += turned([(0, 0), (13.2, 0), (13.2, 6.4), (12.2, 7.4), (0, 7.4)])
        hole = rod(8.4, -1, 9) if s > 0 else rod(4.3, -1, 9)
        plate -= union(hole, *[rod(2.5, -1, 9).translate((a, b, 0)) + rod(4.4, 3.2, 9).translate((a, b, 0)) for a, b in spots])
        parts.append(put(plate, (s * 21.52, -LOW, 0), (s, 0, 0), (0, 0, -s)))
        for a, b in spots:
            z0 = 21.52 + 3.25
            screw = union(thread(0.19 * IN, IN / 32, z0 - 7.2, z0 + 0.1), rod(2.35, z0 - 1, z0 + 0.1), bolt_head(7.9, 4.8, 4.0).translate((0, 0, z0)))
            parts.append(put(screw, (0, -LOW + b, a), (s, 0, 0), (0, 0, 1)))
    # travel sensor on the pinion's far end
    sensor = union(turned([(0, 29.0), (16.0, 29.0), (16.0, 31.5), (14.0, 31.5), (14.0, 45.0), (13.4, 45.57), (0, 45.57)]),
                   block((-5.5, 13, 36), (5.5, 20.5, 45.57)) - block((-4, 15, 37.5), (4, 21, 44)))
    sensor -= rod(4.2, 20, 39)
    parts.append(put(sensor, (0, -LOW, 0), (-1, 0, 0), (0, -1, 0)))
    # the adjuster: a pad on the back of the bar, a spring and a screwed plug with its lock nut
    pad = (rod(9.5, 0, 16.9) - put(rod(0.875 * IN / 2 + 0.03, -20, 20), (0, 0, 0), (1, 0, 0))) ^ rod(20, 5, 17)
    parts.append(put(pad, (0, 0, 0), (0, 1, 0), (0, 0, 1)))
    parts.append(put(tube(8.0, 4.2, 16.95, 18.4), (0, 0, 0), (0, 1, 0)))
    plug = union(thread(22, 1.5, 18.5, 29.0), rod(9.0, 28.9, 32.0), turned([(0, 31.9), (9.0, 31.9), (9.0, 32.2), (8.2, 32.8), (0, 32.8)])) - hexagon(8, 26, 40, (False, False))
    parts.append(put(plug, (0, 0, 0), (0, 1, 0)))
    parts.append(put(hexagon(25.4, 22.6, 28.4) - thread(22, 1.5, 20, 30, hole=True), (0, 0, 0), (0, 1, 0)))
    # clamps, split on the side away from the car's bulkhead
    for s in (1, -1):
        h = 1.875 * IN / 2
        c = from_cad(Pos(-12.7, 0, 0) * Box(25.4, 2 * (h + 6.3), 12.7) + Cylinder(22.3, 12.7))
        ears = union(*[put(rod(6.3, -25.4, 9), (0, e * h, 0), (1, 0, 0)) for e in (1, -1)])
        c += ears ^ block((-25.4, -50, -6.35), (9, 50, 6.35))
        c -= union(rod(tube_r + 0.05, -10, 10), *[put(rod(3.3, -30, 30), (0, e * h, 0), (1, 0, 0)) for e in (1, -1)])
        for e in (1, -1):
            c -= hull2(*[(x, e * y, q) for x, y, q in ((-19.5, 9.5, 2.5), (-19.5, 17.0, 2.5), (-15.2, 14.6, 2.0))]).extrude(20).translate((0, 0, -10))
        c -= block((-0.5, 10, -10), (0.5, 50, 10))
        parts.append(c.translate((0, 0, s * 10.5 * IN / 2)))
    # out of the working frame: its z is the car's y, its y is up, its x points back to the column
    return [m.transform(np.array([[-1.0, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0]])) for m in parts]


def quick_release():
    """Our own pull-collar quick release. Shaft along x: the spline welds on a 3/4 in steering shaft at -x, and the wheel bolts on at +x."""
    teeth, spl = 24, 25.0
    shaft = union(turned([(0, 0), (11.7, 0), (13.5, 1.8), (13.5, 21), (0, 21)]), splined(spl, teeth, 20.9, 48) ^ turned([(0, 20), (13, 20), (13, 46.4), (11.0, 48), (0, 48)]))
    shaft -= rod(0.75 * IN / 2 + 0.05, -1, 26) + rod(7.5, 20, 60)
    shaft -= Manifold.revolve(hull2((spl / 2 + 1.1, 0, 2.6)), 128).translate((0, 0, 38.5))                     # groove for the balls
    hub = turned([(0, 23), (16.0, 23), (16.0, 44), (17.5, 46.5), (31.5, 46.5), (32, 47), (32, 53.5), (31.5, 54), (0, 54)])
    hub -= splined(spl, teeth, 20, 50, hole=True) + rod(8.5, 49, 60) + rod(spl / 2 + 0.3, 22, 24)
    for k in range(3):
        t = math.radians(90 + 120 * k)
        x, y = 1.75 * IN / 2 * math.cos(t), 1.75 * IN / 2 * math.sin(t)
        hub -= rod(IN / 8 + 0.15, 40, 60).translate((x, y, 0))
        t += math.pi / 3
        hub -= rod(4.5, 40, 60).translate((24.5 * math.cos(t), 24.5 * math.sin(t), 0))
    balls = []
    for t in [2 * math.pi * k / 6 for k in range(6)]:
        at = (13.95 * math.cos(t), 13.95 * math.sin(t), 38.5)
        hub -= put(rod(2.42, 10, 20), (0, 0, 38.5), (math.cos(t), math.sin(t), 0), (0, 0, 1))
        balls.append(Manifold.sphere(2.38, 48).translate(at))
    hub -= rod(20, 25.0, 26.2) - rod(15.0, 25.0, 26.2)
    collar = turned([(0, 27.6), (20.5, 27.6), (21.5, 28.6), (21.5, 31.5), (20, 33), (20, 38), (21.5, 39.5), (21.5, 42.5), (20.5, 43.5), (0, 43.5)])
    collar -= rod(16.05, 20, 36.0) + rod(16.45, 35.9, 41.0) + rod(18.3, 41.0, 50) + rod(18.3, 20, 30.2)
    for k in range(40):
        t = 2 * math.pi * k / 40
        for lo, hi in ((27, 33.0), (38, 44)):
            collar -= rod(0.7, lo, hi).translate((21.8 * math.cos(t), 21.8 * math.sin(t), 0))
    ring = tube(17.4, 15.1, 25.05, 26.15) - block((0, -2, 20), (30, 2, 30))
    wave = tube(17.9, 16.1, 26.3, 27.5)
    return [put(m, (0, 0, 0), (1, 0, 0), (0, 0, 1)) for m in [shaft, hub, collar, ring, wave] + balls]
