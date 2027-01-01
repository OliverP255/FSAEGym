"""The radiator with its fan, and the fuel pump. Each function gives a list of separate solid bodies, in mm."""
import math

import numpy as np
from kit import (block, from_cad, prism, put, ring_points, rod, rounded, swept, tube, turned, union)
from manifold3d import Manifold


def radiator():
    """Aluminium radiator of our own: 32 mm core with upright tubes, a tank above and below, and a fan on the inboard side.
    x along the car, y = 0 the inboard face and y = 100 the face the air enters, z = 0 the bottom. Hose necks for 25 mm bore hose."""
    wide, core0, core1, low, high = 324.0, 61.0, 93.0, 62.0, 282.0          # core from y = core0 to core1 and z = low to high
    wall, pitch, n = 1.5, 10.0, 31
    lie = lambda m, at: put(m, at, (0, -1, 0), (1, 0, 0))                    # noqa: E731  a shape along z now points inboard

    def tank(z0, z1):
        m = put(prism(rounded(wide - 4, 48, 10, (0, 0)), z0, z1), (0, 75, 0))
        m ^= put(prism(rounded(wide - 4, z1 - z0, 8, (0, (z0 + z1) / 2)), -60, 60), (0, 75, 0), (0, -1, 0), (1, 0, 0))
        i = put(prism(rounded(wide - 4 - 2 * wall, 48 - 2 * wall, 8.5), z0 + wall, z1 - wall), (0, 75, 0))
        return m, i
    top, top_in = tank(high, 328.0)
    bottom, bottom_in = tank(8.0, low)
    neck = lambda: turned([(0, 0), (12.4, 0), (13.4, 1.0), (13.4, 3.2), (12.4, 4.4), (12.4, 60), (0, 60)])        # noqa: E731  a bead at the mouth
    solid, hollow = [top, bottom], [top_in, bottom_in]
    for z in (305.0, 47.0):
        solid.append(put(neck(), (8, 0, z), (0, 1, 0)))
        solid.append(put(turned([(0, 46), (12.4, 46), (15.4, 51.2), (15.4, 56), (0, 56)]), (8, 0, z), (0, 1, 0)))
        hollow.append(put(rod(10.9, -1, 60), (8, 0, z), (0, 1, 0)))
    cap_at = (108, 75, 0)
    solid += [rod(15, 326, 339.8).translate(cap_at), tube(20, 11, 338.6, 339.8).translate(cap_at)]
    solid += [put(rod(3.2, 10, 75), (108, 75, 334.5), (0, -1, 0)), put(rod(3.9, 70, 72), (108, 75, 334.5), (0, -1, 0))]
    hollow += [rod(13.4, 332, 341).translate(cap_at), rod(11, 320, 333).translate(cap_at), put(rod(2.2, 5, 80), (108, 75, 334.5), (0, -1, 0))]
    solid.append(put(union(rod(8, 20, 27), rod(4.5, 27, 34)), (-130, 75, 24), (0, -1, 0)))              # drain boss and plug
    for s in (1, -1):                                                      # side plates, and the tabs and pins that hold the radiator
        x = s * (wide / 2 - 4)
        solid.append(block((min(x, x - s * 1.5), core0, low - 2), (max(x, x - s * 1.5), core1, high + 2)))
        for y in (core0, core1 - 1.5):
            solid.append(block((min(x, x + s * 2), y, low), (max(x, x + s * 2), y + 1.5, high)))
        solid.append(turned([(0, 0), (4, 0), (5, 1), (5, 9), (0, 9)]).translate((s * 120, 75, 0)))
        solid.append(put(prism(rounded(22, 18, 4), 75 - 24 - 3, 75 - 24 + 2), (s * 145, 0, 319), (0, 1, 0), (1, 0, 0)))
        hollow.append(put(rod(3.3, 40, 52.5), (s * 145, 0, 321), (0, 1, 0)))
    tubes = [(-(n - 1) / 2 + i) * pitch for i in range(n)]
    for x in tubes:
        solid.append(prism(rounded(2.0, 30, 0.95, (x, 77)), low - 4, high + 4))
        hollow.append(prism(rounded(1.4, 29.4, 0.65, (x, 77)), low - 5, high + 5))
    step, thin = 2.5, 0.1                                                  # fins: a folded strip between every two tubes, 2.5 mm from crest to crest
    folds = int((high - low - 1) / step)
    z = low + 0.5 + step / 2 * np.arange(2 * folds + 1)
    reach = pitch / 2 - 1.0 - thin / 2 - 0.01                                # a strip stays a body of its own, 0.01 mm from its tubes
    side = np.where(np.arange(len(z)) % 2, reach, -reach)
    flat = np.column_stack([np.repeat(side, 2), np.repeat(z, 2) + np.tile([-0.18, 0.18], len(z))])
    way = np.gradient(flat, axis=0)
    off = np.column_stack([-way[:, 1], way[:, 0]]) / np.linalg.norm(way, axis=1)[:, None] * thin / 2
    strip = put(prism(list(map(tuple, flat + off)) + list(map(tuple, (flat - off)[::-1])), 0, 30.6), (0, core1 - 0.7, 0), (0, -1, 0), (1, 0, 0))
    fins = [strip.translate((x + pitch / 2, 0, 0)) for x in tubes[:-1]]
    body = union(*solid) - union(*hollow)
    cap = turned([(0, 340.0), (11, 340.0), (11, 340.0), (21, 340.0), (21, 344), (19.5, 345.5), (9, 345.5), (8, 346.5), (0, 346.5)])
    cap += union(*[prism(rounded(13, 12, 3, (s * 20.5, 0)), 340.4, 342.4) for s in (1, -1)])
    cap += turned([(0, 333.2), (10, 333.2), (13, 333.2), (13, 335.2), (5, 335.2), (5, 341), (0, 341)]) - rod(4, 332, 334)
    cap = cap.translate(cap_at)

    # the fan: a shroud that fits on the core, a ring, four arms, a motor and seven blades
    mid, r = (0, 0, (low + high) / 2), 102.0
    shroud = prism(rounded(312, high - low - 2, 6), 40.5, 60.7) - prism(rounded(309, high - low - 5, 4.5), 42.0, 62)
    shroud += rod(r + 1.8, 24, 41) + rod(r + 4, 24, 26)
    shroud -= rod(r, 20, 45)
    for k in range(5):
        t = math.radians(36 + 72 * k)
        arm = block((24, -3, 24), (r + 1, 3, 30)) ^ put(prism(rounded(200, 6, 2), -5, 5), (100, 0, 27), (0, 1, 0), (1, 0, 0))
        shroud += arm.rotate((0, 0, math.degrees(t)))
    shroud += turned([(0, 24), (27, 24), (27, 31), (0, 31)]) - rod(21, 23.5, 27) - rod(4.5, 20, 40)
    for sx in (1, -1):
        for sz in (1, -1):
            shroud += union(rod(6, 41, 60.7), block((-6, -6, 58.7), (6, 6, 60.7))).translate((sx * 148, sz * 98, 0)) - rod(2.6, 0, 70).translate((sx * 148, sz * 98, 0))
    motor = turned([(0, 4.5), (27, 4.5), (30, 7.5), (30, 23.8), (0, 23.8)]) + rod(20.6, 23.7, 26.5) + rod(4.0, 26, 38)
    for k in range(3):
        motor -= rod(1.7, 3, 9).translate((21 * math.cos(2.094 * k), 21 * math.sin(2.094 * k), 0))
    motor += union(block((-9, 26, 9), (9, 40, 20)) - block((-7.5, 31, 10.5), (7.5, 41, 18.5)), *[block((x - 1.2, 30.5, 14), (x + 1.2, 38, 14.8)) for x in (-3.5, 3.5)])
    hub = turned([(0, 32), (29, 32), (32, 35), (32, 55), (0, 55)]) - turned([(0, 36.5), (28, 36.5), (30, 38), (30, 56), (0, 56)]) + rod(8, 36, 48)
    for k in range(7):
        hub += block((7, -0.8, 36), (30.5, 0.8, 46)).rotate((0, 0, 360 / 7 * k))
    hub -= rod(4.05, 30, 50)
    blade = _blade(31.2, 99.5)
    rotor = union(hub, *[blade.rotate((0, 0, 360 / 7 * k)) for k in range(7)])
    fan = [lie(m, mid) for m in (shroud, motor, rotor)]
    fan = [m.mirror((0, 1, 0)) for m in fan]                               # lie() points inboard; the fan's z runs from the inboard face outward
    return [body, cap] + fan + fins


def _blade(r0, r1):
    """One fan blade round z, twisted from 42 degrees at the hub to 24 at the tip, with a cambered section, swept back towards the tip."""
    spans, around = 14, 16
    v, f = [], []
    for i in range(spans + 1):
        q = i / spans
        r = r0 + (r1 - r0) * q
        pitch, chord, lean = math.radians(42 - 18 * q), 36 + 12 * q - 14 * q ** 4, -0.42 * q ** 1.5
        top, under = [], []
        for k in range(around // 2 + 1):
            u = k / (around // 2)
            half = 1.5 * (4 * u * (1 - u)) ** 0.5 * (1 - 0.45 * q) + 0.22
            bow = 3.2 * 4 * u * (1 - u)
            for side, line in ((1, top), (-1, under)):
                a, b = (u - 0.5) * chord, bow + side * half
                t = (a * math.cos(pitch) - b * math.sin(pitch)) / r + lean
                line.append((r * math.cos(t), r * math.sin(t), 43.5 + a * math.sin(pitch) * 0.72 + b * math.cos(pitch)))
        v += top + under[::-1]
    m = len(v) // (spans + 1)
    for i in range(spans):
        for k in range(m):
            a, b = i * m + k, i * m + (k + 1) % m
            f += [(a, b, b + m), (a, b + m, a + m)]
    for end, flip in ((0, 1), (spans * m, -1)):
        half = m // 2
        for k in range(half - 1):
            p = [end + k, end + k + 1, end + m - 2 - k, end + m - 1 - k]
            f += [(p[0], p[2], p[1])[::flip], (p[0], p[3], p[2])[::flip]]
    from manifold3d import Mesh
    b = Manifold(Mesh(np.array(v, np.float32), np.array(f, np.uint32)))
    return b if b.volume() > 0 else Manifold(Mesh(np.array(v, np.float32), np.array(f, np.uint32)[:, ::-1]))


def fuel_pump():
    """In-tank electric pump, 39 mm, upright: inlet at z = 0, outlet and plug at the top."""
    can = turned([(0, 13.0), (16.5, 13.0), (17.1, 13.2), (17.1, 14.0), (18.3, 14.6), (19.1, 15.6), (19.5, 17.2), (19.5, 90.2), (19.1, 91.8), (18.3, 92.8),
                  (17.4, 93.4), (17.4, 94.0), (0, 94.0)])
    can -= rod(18.3, 15.2, 91.0) + rod(15.6, 12, 16) + rod(16.4, 90, 95)
    inlet = turned([(0, 0), (10.6, 0), (11, 0.4), (11, 12.4), (15.4, 12.4), (15.4, 15.3), (18.2, 15.3), (18.2, 24), (0, 24)])
    inlet -= rod(9.4, -1, 9.0) + rod(3.2, 8, 12)
    for k in range(3):                                                     # webs inside the inlet, and the curved slot into the pump
        inlet += block((2.5, -0.7, 2.5), (9.6, 0.7, 9.1)).rotate((0, 0, 40 + 120 * k))
    inlet -= (tube(7.6, 4.4, 8, 20) ^ prism([(0, 0), (20, -4), (20, 30), (-10, 30)], 0, 30))
    inlet -= put(rod(1.2, -1, 6), (-5.5, -5, 7))
    motor = rod(18.2, 24.2, 90.8)
    cap = turned([(0, 90.9), (16.2, 90.9), (16.2, 95.2), (17.9, 95.2), (17.9, 99.5), (17.0, 100.6), (0, 100.6)])
    spout = [(0, 99), (4.9, 99), (4.9, 104.5), (4.2, 105.2), (4.2, 108.5), (4.9, 108.7), (3.9, 111.5), (3.9, 112.4), (4.9, 112.6), (3.9, 115.4), (3.9, 116.6), (0, 116.6)]
    at = (9.0, 0, 0)
    cap += turned(spout).translate(at)
    cap += union(*[block((-0.8, -7.5, 99), (0.8, 7.5, 104)).rotate((0, 0, a)).translate(at) for a in (0, 90)]) ^ rod(17.5, 90, 120)
    tower = prism(rounded(13.5, 20, 2.0, (-7.2, 0)), 99, 113.5) + prism(rounded(4.0, 9, 1.0, (0.3, 0)), 99, 111)
    tower -= prism(rounded(10.3, 16.8, 1.2, (-7.2, 0)), 102.5, 120)
    tower += prism(rounded(2.2, 5, 0.5, (-14.3, 0)), 107, 110.2) ^ block((-16, -3, 100), (-13.8, 3, 112))
    cap += tower ^ rod(17.9, 90, 130)
    cap -= rod(2.9, 97, 130).translate(at)
    for y in (-4.5, 4.5):
        cap -= block((-7.8, y - 1.7, 95), (-6.6, y + 1.7, 103))
    blades = [prism(rounded(0.8, 2.8, 0.2, (-7.2, y)), 96, 111.5) for y in (-4.5, 4.5)]
    check = turned([(0, 112), (2.7, 112), (2.7, 116.7), (3.8, 116.7), (3.8, 118.2), (2.3, 120), (0, 120)]) - rod(1.5, 111, 121)
    return [can, inlet, motor, cap, check.translate(at)] + blades
