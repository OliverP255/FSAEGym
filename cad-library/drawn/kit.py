"""Shapes that the drawn parts are made of: turned, hexagonal, threaded, splined, toothed and wound, as manifold3d solids, in mm.

Everything stands on z = 0 and runs along +z until `put` moves it. Flat triangles are at most TOL from the true round surface.
"""
import math

import manifold3d
import numpy as np
from manifold3d import CrossSection, Manifold

TOL = 0.02
IN = 25.4


def around(r):
    """How many flats stand for a circle of radius r."""
    return 4 * math.ceil(math.pi / math.acos(1 - min(TOL / max(r, 0.05), 0.5)) / 4)


def put(m, at=(0, 0, 0), z=(0, 0, 1), x=None):
    """Move a shape so that its origin is at `at`, its z along `z` and its x towards `x`."""
    z = np.array(z, float) / np.linalg.norm(z)
    x = np.array(x if x is not None else ((1, 0, 0) if abs(z[0]) < 0.9 else (0, 1, 0)), float)
    x -= z * (x @ z)
    x /= np.linalg.norm(x)
    return m.transform(np.c_[x, np.cross(z, x), z, np.array(at, float)])


def union(*ms):
    return Manifold.batch_boolean(list(ms), manifold3d.OpType.Add)


def rod(r, a, b, r2=None):
    """A cylinder, or a cone from radius r to r2, from z = a to z = b."""
    return Manifold.cylinder(b - a, r, r if r2 is None else r2, around(max(r, r2 or 0))).translate((0, 0, a))


def tube(r, ri, a, b):
    return rod(r, a, b) - rod(ri, a - 1, b + 1)


def outline(points):
    """A flat shape from its corners, whichever way round they run."""
    p = np.array(points, float)
    if (p[:, 0] * np.roll(p[:, 1], -1) - p[:, 1] * np.roll(p[:, 0], -1)).sum() < 0:
        p = p[::-1]
    return CrossSection([p])


def turned(points):
    """A turned solid from its half outline [(radius, z), ...]."""
    c = outline(points)
    return Manifold.revolve(c, around(max(p[0] for p in points)))


def block(lo, hi):
    return Manifold.cube(np.subtract(hi, lo)).translate(lo)


def prism(points, a, b, holes=()):
    """A flat outline [(x, y), ...] pulled from z = a to z = b."""
    c = outline(points)
    for h in holes:
        c -= outline(h)
    return Manifold.extrude(c, b - a).translate((0, 0, a))


def ring_points(r, n=None, at=(0, 0), turn=0.0):
    n = n or around(r)
    return [(at[0] + r * math.cos(turn + 2 * math.pi * k / n), at[1] + r * math.sin(turn + 2 * math.pi * k / n)) for k in range(n)]


def rounded(w, h, r, at=(0, 0)):
    """The outline of a rectangle w by h with corners of radius r."""
    n = max(around(r) // 4, 2)
    out = []
    for k, (sx, sy) in enumerate(((1, 1), (-1, 1), (-1, -1), (1, -1))):
        for i in range(n + 1):
            t = math.pi / 2 * (k + i / n)
            out.append((at[0] + sx * (w / 2 - r) + r * math.cos(t), at[1] + sy * (h / 2 - r) + r * math.sin(t)))
    return out


def hull2(*circles):
    """The outline round circles (x, y, r)."""
    return CrossSection.batch_hull([CrossSection([np.array(ring_points(r, at=(x, y)))]) for x, y, r in circles])


def hexagon(flats, a, b, chamfer=(True, True)):
    """A hexagon bar with its corners turned off at 30 degrees at the ends, as nuts are."""
    r = flats / math.sqrt(3)
    m = Manifold.cylinder(b - a, r, r, 6).translate((0, 0, a))
    c, drop = flats / 2 * 0.95, (r - flats / 2 * 0.95) * math.tan(math.radians(30))
    line = [(0, a), (c, a), (r, a + drop)] if chamfer[0] else [(0, a), (r + 1, a), (r + 1, a + 0.01)]
    line += [(r, b - drop), (c, b), (0, b)] if chamfer[1] else [(r + 1, b - 0.01), (r + 1, b), (0, b)]
    return m ^ turned(line)


def thread(d, pitch, a, b, hole=False, lead=True, left=False):
    """A 60 degree screw thread (ISO 68-1, and UN, which has the same form) from z = a to b: the screw, or the tap that cuts its hole.

    d is the nominal diameter. The tap is 0.05 mm bigger in radius than the basic profile, and the screw 0.05 mm smaller, so that a pair
    of them never touch. The helix passes through z = 0 at the same angle every time, so a screw and a tap made in one frame fit together. `lead` turns off the ends at 45 degrees.
    """
    gap = 0.05 if hole else -0.05
    top = d / 2 + gap
    low = top - pitch * (0.5413 if hole else 0.6134)
    crest, root = pitch / 8, pitch * (0.25 if hole else 0.1667)
    flank = (pitch - crest - root) / 2
    mark = [(0, top), (crest, top), (crest + flank, low), (crest + flank + root, low)]
    n = max(32, around(top) // 2 * 2)
    low_z = math.floor(a / pitch) * pitch
    turns = math.ceil((b - low_z) / pitch) + 4
    rows = 4 * turns + 1
    v = []
    for i in range(n):
        t = 2 * math.pi * i / n
        for j in range(rows + 4):
            z, r = mark[j % 4]
            z += pitch * (j // 4) + pitch * i / n
            v.append((r * math.cos(t), r * math.sin(t), low_z - 2 * pitch + z))
    at = lambda i, j: (i % n) * (rows + 4) + j + 4 * (i // n)      # noqa: E731  one turn on is one pitch up
    f = []
    for i in range(n):
        for j in range(rows - 1):
            p, q, r, s = at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)
            f += [(p, q, r), (p, r, s)]
    low_end = [at(i, 0) for i in range(n)] + [at(0, 4 - k) for k in range(4)]
    high_end = [at(i, rows - 1) for i in range(n)] + [at(0, rows + 3 - k) for k in range(4)]
    v += [(0, 0, low_z - 4 * pitch), (0, 0, low_z + (turns + 2) * pitch)]
    for loop, tip, way in ((low_end, len(v) - 2, 1), (high_end, len(v) - 1, -1)):
        for p, q in zip(loop, loop[1:] + loop[:1]):
            f.append((tip, q, p)[::way])
    used, f = np.unique(np.array(f), return_inverse=True)
    m = Manifold(manifold3d.Mesh(np.array(v, np.float32)[used], f.reshape(-1, 3).astype(np.uint32)))
    assert m.volume() > 0, "thread does not close"
    if left:
        m = m.mirror((0, 1, 0))
    if not lead:
        return m ^ rod(top + 1, a, b)
    dip = top - low
    if hole:            # the mouth is opened
        return (m ^ rod(top + 1, a, b)) + rod(top, a, a + dip, low)
    return m ^ turned([(0, a), (low, a), (top, a + dip), (top, b - dip), (low, b), (0, b)])


def splined(d, teeth, a, b, hole=False):
    """A 45 degree serrated shaft of `teeth` teeth and outside diameter d, or the cutter for its hole."""
    step = math.pi * d / teeth
    top, low = d / 2 + (0.04 if hole else -0.04), d / 2 - step * 0.45 + (0.04 if hole else -0.04)
    p = []
    for k in range(teeth):
        for f, r in ((-0.42, low), (-0.10, top), (0.10, top), (0.42, low)):
            t = 2 * math.pi * (k + f) / teeth
            p.append((r * math.cos(t), r * math.sin(t)))
    return prism(p, a, b)


def involute_gear(module, teeth, a, b, angle=20.0):
    """A spur gear with involute flanks, thinned by 0.04 mm for play."""
    al = math.radians(angle)
    rp, rb = module * teeth / 2, module * teeth / 2 * math.cos(al)
    ra, rf = rp + module, rp - 1.25 * module
    inv = lambda x: math.tan(x) - x                                # noqa: E731
    half = math.pi / (2 * teeth) - 0.02 / rp + inv(al)
    flank = []
    for r in np.linspace(max(rb, rf), ra, 9):
        flank.append((half - inv(math.acos(min(1.0, rb / r))), r))
    p = []
    for k in range(teeth):
        t0 = 2 * math.pi * k / teeth
        side = [(-half, rf)] * (rb > rf) + [(-t, r) for t, r in flank] + [(t, r) for t, r in flank[::-1]] + [(half, rf)] * (rb > rf)
        p += [(r * math.cos(t0 + t), r * math.sin(t0 + t)) for t, r in side]
    return prism(p, a, b)


def swept(path, r, n=None):
    """A round bar of radius r along a list of points, without twist. The ends are flat."""
    path = np.array(path, float)
    n = n or around(r)
    way = np.gradient(path, axis=0)
    way /= np.linalg.norm(way, axis=1)[:, None]
    x = np.cross(way[0], [0, 0, 1] if abs(way[0][2]) < 0.9 else [1, 0, 0])
    v = []
    for p, w in zip(path, way):
        x = x - w * (x @ w)
        x /= np.linalg.norm(x)
        y = np.cross(w, x)
        t = 2 * np.pi * np.arange(n) / n
        v.append(p + r * (np.cos(t)[:, None] * x + np.sin(t)[:, None] * y))
    v = np.vstack(v + [path[:1], path[-1:]])
    f, k, last = [], len(path), len(v)
    for i in range(k - 1):
        for j in range(n):
            a, b = i * n + j, i * n + (j + 1) % n
            f += [(a, b, b + n), (a, b + n, a + n)]
    for j in range(n):
        f += [(last - 2, (j + 1) % n, j), (last - 1, (k - 1) * n + j, (k - 1) * n + (j + 1) % n)]
    m = Manifold(manifold3d.Mesh(v.astype(np.float32), np.array(f, np.uint32)))
    assert m.volume() > 0, "sweep does not close"
    return m


def spring(outside, wire, a, b, turns):
    """A coil spring with closed, ground ends, from z = a to b. `turns` counts the closed one at each end."""
    r, per = (outside - wire) / 2, 72
    t = np.linspace(0, turns, int(turns * per) + 1)
    # the wire climbs by its own thickness over the end turns, and evenly between them
    lo, hi = a + wire * 0.15, b - wire * 0.15
    climb = (hi - lo - 2 * wire * 1.02) / (turns - 2)
    z = np.interp(t, [0, 1, turns - 1, turns], [0, wire * 1.02, hi - lo - wire * 1.02, hi - lo]) + lo
    z = np.convolve(np.pad(z, 9, mode="reflect", reflect_type="odd"), np.ones(19) / 19, "valid")      # no kinks
    assert climb > wire, "coils touch"
    m = swept(np.c_[r * np.cos(2 * np.pi * t), r * np.sin(2 * np.pi * t), z], wire / 2, 20)
    return m ^ rod(outside, a, b)


def arc(centre, start, end, n=24):
    """Points on the shorter arc from start to end about centre."""
    c, p, q = (np.array(k, float) for k in (centre, start, end))
    u, w = p - c, q - c
    full = math.acos(np.clip(u @ w / np.linalg.norm(u) / np.linalg.norm(w), -1, 1))
    return [c + (math.sin(full * (1 - s)) * u + math.sin(full * s) * w) / math.sin(full) for s in np.linspace(0, 1, n + 1)]


def bolt_head(flats, high, socket=None):
    """A hexagon head, or a round socket head when `socket` (the key's size) is given."""
    if socket is None:
        return hexagon(flats, 0, high)
    return turned([(0, 0), (flats / 2, 0), (flats / 2, high - 0.5), (flats / 2 - 0.5, high), (0, high)]) - hexagon(socket, high * 0.45, high + 1, (False, False))


def from_cad(shape, tol=TOL):
    """A build123d shape as a manifold3d solid."""
    return Manifold(manifold3d.Mesh(*triangles(shape.wrapped, tol)))


def triangles(shape, tol):
    """(corners, triangles) of a closed CAD body."""
    import trimesh
    from OCP.BRep import BRep_Tool
    from OCP.BRepMesh import BRepMesh_IncrementalMesh
    from OCP.TopAbs import TopAbs_FACE, TopAbs_REVERSED
    from OCP.TopExp import TopExp_Explorer
    from OCP.TopLoc import TopLoc_Location
    from OCP.TopoDS import TopoDS
    BRepMesh_IncrementalMesh(shape, tol, False, 0.2, True)
    points, faces, n = [], [], 0
    e = TopExp_Explorer(shape, TopAbs_FACE)
    while e.More():
        at = TopLoc_Location()
        t = BRep_Tool.Triangulation_s(TopoDS.Face_s(e.Current()), at)
        move = at.Transformation()
        points += [(p.X(), p.Y(), p.Z()) for p in (t.Node(i).Transformed(move) for i in range(1, t.NbNodes() + 1))]
        f = np.array([t.Triangle(i).Get() for i in range(1, t.NbTriangles() + 1)]) - 1 + n
        faces.append(f[:, ::-1] if e.Current().Orientation() == TopAbs_REVERSED else f)
        n = len(points)
        e.Next()
    m = trimesh.Trimesh(np.array(points), np.vstack(faces), process=False)
    m.merge_vertices(digits_vertex=4)
    m.update_faces(m.nondegenerate_faces())
    m.remove_unreferenced_vertices()
    assert m.is_watertight, "a CAD body does not close"
    if m.volume < 0:
        m.invert()
    return np.asarray(m.vertices, np.float32), np.asarray(m.faces, np.uint32)
