"""The impact attenuator and the parts of the brake pedal's hydraulics. Each function gives a list of separate solid bodies, in mm."""
import math

from kit import (IN, block, from_cad, hexagon, hull2, outline, prism, put, ring_points, rod, rounded, thread, tube, turned, union)
from manifold3d import CrossSection, Manifold


def attenuator():
    """The FSAE standard honeycomb: 5052 foil, cells along x. Cut cells at the edges stay open."""
    long, wide, high = 200.0, 200.0, 100.0
    cell, foil = 0.1875 * IN, 0.002 * IN
    a, b = cell / 2 - foil / 2, cell / 2 - foil                             # half the clear gap between free walls, and between glued (double) walls
    hole = CrossSection([ring_points(a * 2 / math.sqrt(3), 6)]) ^ CrossSection([[(-9, -b), (9, -b), (9, b), (-9, b)]])
    dy, dz = cell * math.sqrt(3) / 2, cell
    ny, nz = int(wide / 2 / dy) + 2, int(high / 2 / dz) + 2
    holes = [hole.translate((i * dy, (j + 0.5 * (i % 2)) * dz)) for i in range(-ny, ny + 1) for j in range(-nz, nz + 1)]
    sheet = CrossSection([[(-wide / 2, -high / 2), (wide / 2, -high / 2), (wide / 2, high / 2), (-wide / 2, high / 2)]])
    sheet = sheet - CrossSection.batch_boolean(holes, __import__("manifold3d").OpType.Add)
    sheet = CrossSection.batch_boolean([c for c in sheet.decompose() if c.area() > 20], __import__("manifold3d").OpType.Add)
    return [put(Manifold.extrude(sheet, long), z=(1, 0, 0), x=(0, 1, 0))]


def reservoir():
    """Brake fluid reservoir of our own: bottle, screw cap with a ribbed edge, and rubber bellows under the cap. Outlet at the bottom."""
    from build123d import Axis, Box, Cylinder, Pos, fillet
    b = Pos(-5, 0, 28) * Box(40, 40, 36)
    b = fillet(b.edges().filter_by(Axis.Z), 9)
    b = fillet(b.faces().sort_by(Axis.Z)[0].edges() + b.faces().sort_by(Axis.Z)[-1].edges(), 3)
    tab = Pos(18, 0, 31) * Box(14, 4, 26)
    tab = fillet(tab.edges().filter_by(Axis.Y).group_by(Axis.X)[-1], 5)
    foot = Pos(-5, 0, 9.5) * Cylinder(7, 3)
    i = Pos(-5, 0, 28) * Box(35, 35, 31)
    i = fillet(i.edges().filter_by(Axis.Z), 6.5)
    i = fillet(i.faces().sort_by(Axis.Z)[0].edges(), 2)
    at = (-5, 0, 0)
    spout = turned([(0, 0), (3.4, 0), (4.3, 1.8), (3.5, 2.0), (3.5, 3.4), (4.3, 5.2), (3.5, 5.4), (3.5, 9), (0, 9)]).translate(at)
    neck = union(rod(13.85, 45.5, 54), thread(31, 2.5, 47.6, 53.6)).translate(at)
    bottle = union(from_cad(b), from_cad(tab), from_cad(foot), spout, neck)
    bottle -= union(from_cad(i), rod(12, 40, 60).translate(at), rod(2.2, -1, 20).translate(at), put(rod(3.2, -5, 5), (19, 0, 36), (0, 1, 0)), put(rod(3.2, -5, 5), (19, 0, 26), (0, 1, 0)))
    for z in (22, 40):                                                     # the lowest and highest level
        bottle -= block((-15, -21, z), (5, -19.6, z + 0.8))
    cap = turned([(0, 47), (18, 47), (18.5, 47.5), (18.5, 58.5), (17, 60), (0, 60)])
    for k in range(36):
        t = 2 * math.pi * k / 36
        cap -= rod(0.9, 48.5, 70).translate((18.9 * math.cos(t), 18.9 * math.sin(t), 0))
    cap -= union(thread(31, 2.5, 46, 55.2, hole=True), rod(15.6, 46.9, 47.6), rod(14.6, 50, 56.5), rod(0.5, 50, 70))
    bellows = turned([(0, 54.1), (14.3, 54.1), (14.3, 55.1), (11.4, 55.1), (11.4, 48.5), (9.6, 46.5), (11.4, 44.5), (11.0, 41.5), (0, 41.5)])
    bellows -= turned([(0, 56), (10.4, 56), (10.4, 48.9), (8.4, 46.5), (10.4, 44.1), (10.2, 42.5), (0, 42.5)])
    return [bottle, cap.translate(at), bellows.translate(at)]


def master_cylinder():
    """5/8 in bore cylinder. The bolting face of its flange is at x = 0, the body runs to +x and the inlet points up."""
    from build123d import Cylinder, GeomType, Pos, Rot, fillet
    face, end = 85.4, 7.5                                                  # outlet end to bolting face; outlet boss's length
    lie = Rot(0, 90, 0)
    body = Pos((face - end) / 2, 0, 0) * lie * Cylinder(17.1, face - end)
    boss = Pos(face - 15, 0, 8.1) * lie * Cylinder(8.9, 30)
    stem = Pos(face - 48.8, 0, 12) * Cylinder(11.1, 24)
    b = body + boss + stem
    b = fillet([e for e in b.edges() if e.geom_type == GeomType.CIRCLE and abs(e.center().X - (face - end)) < 0.1 and e.radius > 15], 2.5)
    rim = [e for e in b.edges() if e.geom_type != GeomType.CIRCLE and 12 < e.center().Z < 17.2 and abs(e.center().X - (face - 48.8)) < 11.2]
    b = fillet(rim, 2.0)
    m = union(from_cad(b), put(Manifold.extrude(hull2((0, 28.575, 9.5), (0, -28.575, 9.5), (0, 0, 21)), 7.5), z=(1, 0, 0), x=(0, 0, 1)).rotate((90, 0, 0)))
    m += put(rod(17.1, -5.1, 1), z=(1, 0, 0))
    q = [math.radians(5 * k) for k in range(19)]                           # the fillet where the body meets its flange
    m += put(turned([(0, 7), (20.1, 7)] + [(20.1 - 3 * math.sin(t), 10.5 - 3 * math.cos(t)) for t in q] + [(0, 10.5)]), z=(1, 0, 0))
    for s in (1, -1):                                                      # seats for the bolts' washers, and the holes
        m -= put(union(rod(5.1, -20, 20), rod(8.2, 6.5, 20)), (0, 0, s * 28.575), (1, 0, 0))
    up = (face - 48.8, 0, 0)
    inlet = union(rod(9.8, 24.7, 26.9), turned([(0, 24), (11.1, 24), (11.1, 24.7), (9.8, 24.7), (9.8, 26.9), (11.1, 26.9), (11.1, 32.9), (10.6, 33.4), (0, 33.4)]))
    m = m ^ block((-50, -50, -50), (200, 50, 50))
    m += inlet.translate(up)
    m -= union(thread(11 / 16 * IN, IN / 20, 33.4 - 10.2, 34, hole=True), rod(8.9, 32.9, 34), rod(7.6, 19.5, 24), rod(1.6, 5, 21)).translate(up)
    m -= put(union(rod(15.875 / 2, -6, 66), rod(10.5, -6, 4), rod(11.5, -2.7, -1.4), rod(15.875 / 2, 65.9, 70.5, 0.01)), (0, 0, 0), (1, 0, 0))
    npt = thread(10.0, IN / 27, 0, 10.5, hole=True)                        # 1/8-27 NPT, drawn without its 1 in 16 taper
    m -= put(union(npt, rod(5.4, -1, 0.4), rod(4.3, 10, 13), rod(1.6, 12, 27)), (face, 0, 8.3), (-1, 0, 0))
    m -= put(rod(1.6, 0, 9), (face - 22.5, 0, 0), (0, 0, 1))
    return [m]


def pushrod():
    """The cylinder's pushrod, washer and snap ring, in the cylinder's frame, at rest."""
    tip, r = -113.3, 5 / 16 * IN / 2
    bar = union(thread(2 * r, IN / 24, 0, 44.5), rod(r - 0.05, 44.4, 118), turned([(0, 113.9), (r, 113.9), (5.5, 116.5), (5.5, 117.5), (4.2, 119.5), (0, 121.5)]))
    bar = put(bar, (tip, 0, 0), (1, 0, 0))
    washer = put(tube(10.2, r + 0.3, -1.3, 0.5), (0, 0, 0), (1, 0, 0))
    ring = tube(11.3, 9.0, -2.6, -1.5) - block((0, -2.5, -5), (20, 2.5, 5))
    ring += union(*[tube(1.9, 0.8, -2.6, -1.5).translate((7.9, s * 3.6, 0)) for s in (1, -1)]) ^ rod(11.3, -3, 0)
    return [bar, washer, put(ring, (0, 0, 0), (1, 0, 0), (0, 0, 1))]


def balance_bar():
    """A 7/16 in bar along y through a pivot tube at the origin. The clevises point to +x, towards the cylinders."""
    d, pitch, long, apart = 7 / 16 * IN, IN / 20, 5.20 * IN, 2.63 * IN
    along = lambda m, at=(0, 0, 0): put(m, at, (0, 1, 0), (1, 0, 0))        # noqa: E731
    plain = d / 2 - 0.05
    bar = union(thread(d, pitch, -long / 2, -17), rod(plain, -17.1, 17.1), thread(d, pitch, 17, long / 2), rod(7.5, 7.6, 9.0))
    bar -= union(rod(1.6, -long / 2 - 1, -long / 2 + 12), hexagon(4.0, long / 2 - 9, long / 2 + 1, (False, False)))
    bores = 1.002 * IN / 2
    sleeve = union(tube(1.1875 * IN / 2, bores, -20.6, 20.6)) - union(rod(1.1875 * IN / 2 + 1, -21, -20.0) - rod(14.4, -21, -19.9))
    for s in (1, -1):                                                      # grooves for the rings that hold the bearing
        sleeve -= rod(bores + 0.6, min(s * 7.35, s * 8.55), max(s * 7.35, s * 8.55))
    parts = [along(bar), along(sleeve)]
    ball = Manifold.sphere(9.6, 128) ^ rod(20, -7.6, 7.6)
    ball -= rod(plain + 0.03, -20, 20)
    race = tube(bores - 0.02, 7.5, -6.0, 6.0) - Manifold.sphere(9.65, 128)
    race += tube(bores - 0.02, 11.2, -7.25, 7.25) - Manifold.sphere(9.65, 128)
    parts += [along(ball), along(race)]
    for s in (1, -1):
        lo, hi = sorted((s * 7.4, s * 8.5))
        parts.append(along(tube(bores + 0.5, bores - 2.0, lo, hi) - block((0, -2, -30), (30, 2, 30))))
    from build123d import Axis, Box, Cone, Cylinder, Pos, Rot, fillet
    head = Cylinder(14.0, 21)
    neck = Pos(14.5, 0, 0) * Rot(0, 90, 0) * Cone(10.3, 6.6, 29)
    tip = Pos(34.0, 0, 0) * Rot(0, 90, 0) * Cylinder(6.6, 12)
    c = head + neck + tip
    c = fillet([e for e in c.edges() if abs(abs(e.center().Z) - 10.5) < 0.1], 1.5)
    clevis = from_cad(c)
    clevis -= union(rod(9.55, -20, 20), put(thread(5 / 16 * IN, IN / 24, 19, 41, hole=True), (0, 0, 0), (1, 0, 0)), put(rod(3.4, 5, 20), (0, 0, 0), (1, 0, 0)))
    window = put(prism(rounded(24, 14, 7), -20, 20), (0, 0, 0), (0, 1, 0), (1, 0, 0))      # the bar swings in this window
    clevis -= window ^ block((-20, -20, -10), (11, 20, 10))
    pin = turned([(0, -10.9), (6, -10.9), (9.0, -10.2), (9.45, -9.7), (9.45, 9.7), (9.0, 10.2), (6, 10.9), (0, 10.9)])
    for s in (1, -1):
        y = s * apart / 2
        lo, hi = sorted((y + s * 14.6, y + s * 20.6))
        nut = hexagon(11 / 16 * IN, lo, hi) - thread(d, pitch, lo - 1, hi + 1, hole=True)
        parts += [clevis.translate((0, y, 0)), pin.translate((0, y, 0)) - along(thread(d, pitch, y - 11, y + 11, hole=True)), along(nut)]
    return parts
