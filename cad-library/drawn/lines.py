"""Fittings on the ends of hoses, pipes and looms. Each function gives a list of separate solid bodies, in mm."""
import math

from kit import (IN, arc, block, from_cad, hexagon, prism, put, rod, rounded, swept, thread, tube, turned, union)

# AN size: thread and pitch, nut's hexagon and length, bore (HAM-LET SAE J514 catalogue, 741HF and 742HF), then our own: hose OD,
# socket hexagon, and how long the rest is against the -6
AN = {
    3: (3 / 8 * IN, IN / 24, 7 / 16 * IN, 0.60 * IN, 0.125 * IN, 6.5, 1 / 2 * IN, 0.72),
    4: (7 / 16 * IN, IN / 20, 9 / 16 * IN, 0.61 * IN, 0.172 * IN, 11.0, 11 / 16 * IN, 0.86),
    6: (9 / 16 * IN, IN / 18, 11 / 16 * IN, 0.72 * IN, 0.297 * IN, 14.0, 7 / 8 * IN, 1.0),
}


def _an(size, bend=None):
    """Nut, nipple and socket. The nut's mouth is at z = 0 and the hose leaves towards +z, or towards +x after a 90 degree `bend`."""
    d, pitch, flats, long, bore, hose, socket, k = AN[size]
    minor = d / 2 - 0.5413 * pitch
    head, neck = minor - 0.15, bore / 2 + 1.35 * k + 0.1
    deep = long * 0.62                                                     # where the nut's thread ends
    lip = long - 3.6 * k                                                   # the nut's inner shoulder pulls on the nipple's head
    nut = hexagon(flats, 0, long) - thread(d, pitch, -pitch, deep, hole=True) - rod(d / 2 + 0.05, -1, pitch * 0.5) \
        - rod(d / 2 + 0.15, deep - 0.01, lip) - rod(neck + 0.15, -1, long + 1)
    nose = deep - 2.2 * k                                                  # the nipple's face, with the 37 degree seat turned into it
    seat = head - 0.5
    nipple = turned([(0, nose), (head, nose), (head, lip - 0.1), (neck, lip - 0.1), (neck, long + 1.2), (0, long + 1.2)])
    nipple -= rod(seat, nose, nose + (seat - bore / 2) / math.tan(math.radians(37)), bore / 2)
    inside = bore / 2 + 0.9 * k                                            # the tail that the hose is pushed over
    tail = lambda a, n: turned([(0, a)] + [q for i in range(n) for q in ((inside - 0.25, a + i * 2.4 * k), (inside + 0.25, a + (i + 0.85) * 2.4 * k))] + [(inside - 0.4, a + n * 2.4 * k), (0, a + n * 2.4 * k)])      # noqa: E731,E501

    def back(a):
        """The hexagon on the nipple, its tail, and the socket screwed up to it, from z = a."""
        hexa, s0 = 6.0 * k, a + 6.0 * k + 0.4
        s1 = s0 + 21.0 * k
        wall = socket / 2 - 0.6
        sock = union(hexagon(socket, s0, s0 + 11 * k), turned([(0, s0 + 10 * k), (wall, s0 + 10 * k), (wall, s1 - 1.5 * k), (wall - 1.2 * k, s1), (0, s1)]))
        for i in range(3):                                                 # grooves round its skirt
            z = s0 + (12.6 + 2.0 * i) * k
            sock -= tube(socket, wall - 0.35, z, z + 0.8 * k)
        grip = [(0, s0 + 3 * k)] + [q for i in range(7) for q in ((hose / 2 + 0.05, s0 + (3 + 2.4 * i) * k), (hose / 2 - 0.35 * k, s0 + (3 + 2.4 * (i + 0.9)) * k))]
        sock -= turned(grip + [(hose / 2 + 0.05, s0 + 19.9 * k), (hose / 2 + 0.05, s1 + 1), (0, s1 + 1)])
        sock -= rod(inside + 0.5, s0 - 1, s0 + 4 * k)
        return union(hexagon(flats, a, a + hexa), rod(inside + 0.35, a + hexa - 0.1, s0 + 3 * k), tail(s0 + 3 * k - 0.1, 6)), sock

    if not bend:
        stem, sock = back(long + 1.0)
        return [nut, union(nipple, stem) - rod(bore / 2, nose - 1, 90), sock]
    up = long + 3.0 * k
    pts = [(0, 0, long), (0, 0, long + 1)] + arc((bend, 0, up), (0, 0, up), (bend, 0, up + bend)) + [(bend + 1.5, 0, up + bend)]
    stem, sock = (put(q, (bend, 0, up + bend), (1, 0, 0), (0, 0, 1)) for q in back(1.0))
    hole = union(rod(bore / 2, nose - 1, long + 0.5), swept(pts, bore / 2), put(rod(bore / 2, 1, 60), (bend, 0, up + bend), (1, 0, 0)))
    return [nut, union(nipple, swept(pts, neck), stem) - hole, sock]


def an3():
    return _an(3)


def an4():
    return _an(4)


def an6():
    return _an(6)


def an6_90():
    return _an(6, bend=16.0)


def tube_nut(tube_d=4.75):
    """An M10 x 1 brake tube nut: its tip at z = 0, its hexagon away from the port."""
    nut = union(thread(10, 1, 0, 10.5), rod(4.25, 10, 12), hexagon(11, 11.2, 17.2))
    return nut - rod(tube_d / 2 + 0.1, -1, 20) - rod(3.3, -0.01, 0.9, tube_d / 2 + 0.1)


def brake_tee():
    """The body, then its three tube nuts."""
    arm, half, drop, tab = 6.8, 7.0, 19.5, 12.7                            # half the width of an arm, half the thickness, drop, eye's end
    # the run lies along y and the branch points up
    ways = ((0, 1), (0, -1), (1, 0))                                       # (up, across)
    from build123d import Axis, Box, Cylinder, Pos, Rot, chamfer, fillet
    b = Box(2 * half, 2 * drop, 2 * arm) + Pos(0, 0, drop / 2) * Box(2 * half, 2 * arm, drop)
    b = fillet([e for e in b.edges().filter_by(Axis.X) if e.center().Z > arm - 0.1 and abs(abs(e.center().Y) - arm) < 0.1 and e.center().Z < drop - 1], 3.0)
    b = fillet(b.edges().filter_by(Axis.X).filter_by(lambda e: abs(e.center().Y) > arm + 1 or e.center().Z > drop - 1), 1.5)
    b = chamfer(b.faces().sort_by(Axis.X)[0].edges() + b.faces().sort_by(Axis.X)[-1].edges(), 0.6)
    eye_z = -tab + 3.6
    lug = Pos(0, 0, eye_z) * Rot(0, 90, 0) * Cylinder(3.6, 5) + Pos(0, 0, eye_z / 2) * Box(5, 7.2, -eye_z)
    body = union(from_cad(b), from_cad(lug))
    eye = put(rod(2.1, -20, 20), (0, 0, eye_z), (1, 0, 0))
    body -= eye
    nuts = []
    for up, across in ways:
        way = (0, across, up)
        end = tuple(drop * q for q in way)
        port = union(thread(10, 1, -12.5, 0.5, hole=True), rod(5.05, -0.6, 1, 5.9), rod(4.45, -13.2, -12), rod(1.6, -drop - 1, -13), rod(1.6, -14.5, -13.2, 3.3))
        body -= put(port, end, way)
        nuts.append(put(tube_nut(), tuple(end[i] - 11.0 * way[i] for i in range(3)), way))
    return [body] + nuts


def banjo():
    """Banjo end for a -3 hose, its M10 x 1 bolt and two copper washers. Bolt along z with its head up; the hose leaves towards +z, as at
    the car's calipers. z = 0 is the face that the lower washer stands on."""
    thick, w = 9.0, 1.0
    eye_z = w + thick / 2
    ring = turned([(0, w), (8.7, w), (9.5, w + 0.8), (9.5, w + thick - 0.8), (8.7, w + thick), (0, w + thick)])
    bend, out = 9.0, 21.5
    pts = [(6, 0, eye_z), (out - bend, 0, eye_z)] + arc((out - bend, 0, eye_z + bend), (out - bend, 0, eye_z), (out, 0, eye_z + bend)) + [(out, 0, eye_z + bend + 2)]
    top = eye_z + bend + 1.5
    sleeve = turned([(0, 0), (4.0, 0), (5.2, 1.2), (5.2, 3), (4.9, 3.4), (4.9, 16.5), (4.4, 17), (0, 17)])
    eye = union(ring, swept(pts, 3.0), put(sleeve, (out, 0, top)))
    hollow = tube(7.0, 5.1, eye_z - 1.6, eye_z + 1.6) + rod(5.1, 0, 20)
    drill = [(5.5, 0, eye_z)] + pts[1:]
    eye -= union(hollow, swept(drill, 1.6), put(rod(1.6, -0.5, 30), (out, 0, top)), put(rod(3.3, 4, 30), (out, 0, top)))
    under = 2 * w + thick
    bolt = union(thread(10, 1, under - 20, under - 9.5), rod(4.9, under - 9.7, under + 0.1), hexagon(11, under, under + 7.5, (False, True)), rod(7.0, under, under + 1.2))
    bolt -= union(rod(1.75, under - 21, eye_z + 1.6), rod(1.75, eye_z + 1.6, eye_z + 2.6, 0.01), put(rod(1.25, -8, 8), (0, 0, eye_z), (1, 0, 0)), tube(8, 4.2, eye_z - 1.5, eye_z + 1.5))
    washers = [tube(7.4, 5.25, z, z + w) for z in (0, w + thick)]
    return [eye, bolt] + washers


def _clamp(dn, s, c=12.0, ear=10.0, e=7.0, g=5.8):
    """A spring band clamp to DIN 3021 form A, sitting on a hose of outside diameter dn that runs along z. Its ears point to -x."""
    r, step = dn / 2, 3.0

    def sheet(t0, t1, w0, w1):
        """The band from angle t0 to t1, and from z = w0 to w1."""
        t0, t1 = round(t0 / step), round(t1 / step)                        # every piece has its corners at the same angles, so they join cleanly
        t = [math.radians(step * i) for i in range(t0, t1 + 1)]
        k = 1 / math.cos(math.radians(step) / 2)                           # the flats stand outside the hose
        return prism([((r + s) * math.cos(q), (r + s) * math.sin(q)) for q in t] + [(r * k * math.cos(q), r * k * math.sin(q)) for q in t[::-1]], w0, w1)

    def lug(at, wide, side):
        """An ear bent outward at angle `at`, with a rounded corner at its foot, and its tip turned in a little."""
        u = (math.cos(math.radians(at)), math.sin(math.radians(at)))
        v = (-u[1] * side, u[0] * side)
        p = lambda a, b: (u[0] * a + v[0] * b, u[1] * a + v[1] * b)        # noqa: E731
        line = [p(r + s * 0.1, -0.6 * s)] + [p(r + s + s * (1 - math.cos(q)) * 0.8, -0.9 * s * (1 - math.sin(q))) for q in (0, 0.5, 1.0, math.pi / 2)]
        line += [p(r + s + ear - 0.3, 0), p(r + s + ear, 0.3), p(r + s + ear, s - 0.3), p(r + s + ear - 0.3, s), p(r + 0.1, s)]
        m = prism(line if side > 0 else line[::-1], -wide / 2, wide / 2)
        corner = put(prism(rounded(wide, 2 * ear, min(1.5, wide / 4)), -60, 60), (u[0] * (r + s), u[1] * (r + s), 0), v + (0,), (0, 0, 1))
        return m ^ (corner + rod(r + s + ear / 2, -20, 20))
    span = 45 if dn > 12 else 51
    a, b = 180 - span, 180 + span
    foot = max(3.0 * round(math.degrees(s / r) / 3.0), 3.0)
    band = sheet(b - 360, a, -c / 2, c / 2)
    band = union(band, sheet(a, b + foot, e / 2, c / 2), sheet(a, b + foot, -c / 2, -e / 2), sheet(a - foot, b + 3, -g / 2, g / 2))
    # the top end of the band is slotted for the tongue, and the slot runs back a little so that the clamp can open
    slot = sheet(a - 27, a, -e / 2, e / 2) - sheet(a - foot, a + 3, -g / 2, g / 2)
    band -= slot + sheet(b, b + 21, g / 2, e / 2) + sheet(b, b + 21, -e / 2, -g / 2)
    return [union(band, lug(a, g, -1), lug(b, e, 1), sheet(b, b + foot, -c / 2, c / 2))]


def clamp32():
    return _clamp(32, 1.7)


def clamp16():
    return _clamp(16, 0.8)


def clamp9():
    return _clamp(9, 0.6, c=8.0, ear=7.0, e=4.6, g=3.8)


def dt_plug():
    """Eight-way sealed plug, 4 x 2 on 9.12 mm, for the socket contacts of an 8-way DT receptacle. Wires enter at x = 0 and it mates
    towards +x. Long side along z."""
    from build123d import Axis, Box, Plane, Pos, Rot, chamfer, extrude, fillet, make_face, Polyline
    way_x = lambda w, h, c, a, b: put(prism(rounded(w, h, c), a, b), (0, 0, 0), (1, 0, 0), (0, 1, 0))       # noqa: E731  y wide, z high, along x
    wide, high = 19.71, 24.46
    shell = way_x(wide, high, 5.0, 0, 25.4)
    shell ^= put(prism([(-0.1, -8.6), (-0.1, 8.6), (0.0, wide / 2 - 0.5), (0.5, wide / 2), (26, wide / 2), (26, -wide / 2), (0.5, -wide / 2), (0, -wide / 2 + 0.5)], -40, 40), x=(1, 0, 0))
    shell += way_x(wide - 1.2, high - 1.2, 4.6, 25.3, 26.4)
    for side in (1, -1):
        up = side
        rib = [(0.0, 10.0), (0.0, 12.2), (2.1, 14.33), (12.3, 14.33), (12.7, 15.66), (25.0, 15.66), (25.4, 15.2), (25.4, 10.0)]
        low = [(0.0, 10.0), (0.0, 12.2), (1.5, 13.6), (25.0, 13.6), (25.4, 13.2), (25.4, 10.0)]
        for line, y in ((rib, 3.2), (low, -4.05)):
            shell += put(prism([(x, z * up) for x, z in line], y, y + 0.85), (0, 0, 0), (0, -1, 0), (1, 0, 0)).mirror((0, 1, 0)) if up > 0 else \
                put(prism([(x, z * up) for x, z in line], -y, -y + 0.85), (0, 0, 0), (0, -1, 0), (1, 0, 0)).mirror((0, 1, 0))
        # the latch: a thumb pad over the wires, and an arm with the hook that holds the receptacle
        pad = Pos(7.4, 0, 16.5) * Box(7.6, 5.1, 4.2)
        pad = fillet(pad.edges(), 0.7)
        arm = Pos(13.4, 0, 14.9) * Box(13.0, 5.1, 1.4)
        arm = fillet(arm.edges().filter_by(Axis.Y), 0.5)
        foot = Pos(21.0, 0, 13.6) * Box(5.0, 5.1, 3.4)
        hook = extrude(Plane.XZ.offset(-2.0) * make_face(Polyline((15.2, 15.2), (15.2, 17.0), (16.3, 17.0), (18.6, 15.2), close=True)), 4.0)
        latch = pad + arm + foot + hook
        latch -= Pos(6.0, 0, 16.3) * Box(7.0, 3.05, 1.8)
        m = from_cad(latch)
        shell += m if side > 0 else m.mirror((0, 0, 1))
    skin = way_x(wide + 1.7, high + 1.7, 5.85, 16.7, 25.3)                  # two keys on the corners of one side let the plug in one way only
    shell += skin ^ (block((0, -20, 9.7), (30, -5.5, 12.7)) + block((0, -20, -12.7), (30, -5.5, -9.7)))
    shell -= way_x(15.2, 20.0, 3.0, -1, 7.5) + way_x(16.5, 21.2, 3.2, 21.5, 40)
    spots = [(y, z) for y in (-4.56, 4.56) for z in (-7.18, -2.73, 2.73, 7.18)]
    for y, z in spots:
        shell -= put(rod(1.9, 7, 30), (0, y, z), (1, 0, 0))
    grommet = way_x(15.0, 19.8, 2.9, 0.9, 7.45)
    for y, z in spots:                                                     # a funnel and a narrow lip for each wire
        hole = union(rod(1.85, 0, 1.9), rod(1.85, 1.89, 2.6, 0.45), rod(0.45, 2, 8), rod(1.1, 3.6, 4.6), rod(1.1, 5.5, 6.5))
        grommet -= put(hole, (0, y, z), (1, 0, 0))
    seal = way_x(wide + 0.3, 24.6, 5.1, 26.45, 29.36) + way_x(wide + 0.2, 23.6, 4.9, 29.3, 30.91)
    for x in (27.3, 28.35):
        seal += way_x(21.16, 25.86, 5.7, x - 0.28, x + 0.28)
    seal -= way_x(16.5, 21.2, 3.2, 20, 40)
    wedge = way_x(6.5, 18.8, 0.8, 21.75, 30.2)
    for z in (-7.18, -2.73, 2.73, 7.18):
        wedge -= block((28.9, -4, z - 0.9), (31, 4, z + 0.9))
    wedge -= block((26.5, -1.6, -3.5), (31, 1.6, 3.5))
    fingers = []
    for y, z in spots:
        wedge -= put(rod(1.95, 20, 32), (0, y, z), (1, 0, 0))
    for y, z in spots:                                                     # the ends of the contact cavities, with a 1.6 mm pin hole
        fingers.append(put(tube(1.85, 0.8, 21.45, 29.6), (0, y, z), (1, 0, 0)))
    return [union(shell, *fingers, block((21.4, -3.4, -9), (21.7, 3.4, 9))), grommet, seal, wedge]
