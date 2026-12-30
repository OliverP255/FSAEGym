"""Build the whole car from ../car-assembly/parts.py and check how the parts fit.

    python3 build.py            # parts.json, fit.md and the pictures, next to this file (1-2 min)
    python3 build.py --again    # the same checks and pictures from the parts built last time
    python3 build.py --step     # also the whole car as one STEP file, in inputs/cad/car-assembly/

The STEP file holds makers' and community CAD that may not be passed on, so it stays out of the repository.

parts.json (format fsae-car-parts) is what the Lean checkers read: for every part, boxes in car axes that together
cover its real surface and everything it encloses, its exact extent, points on it, and boxes known to be solid. fit.md lists the parts that stick out of their layout box and the
parts that run into each other, at ride height with the wheels straight.
"""
import json
import math
import os
import pickle
import sys
import time
from concurrent.futures import ProcessPoolExecutor

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ.setdefault(_v, "1")          # the work is already split over processes
import numpy as np       # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
TOL = 0.5                       # mm: covers the mesh's deviation (0.3) and rounding
CELLS, FEW = 300, 40            # most boxes that may cover a part from a CAD file, and a plain or slender part
CONTACT = 0.5                   # mm: parts may touch this deep
WORK = "assembly"               # folder in the CAD cache
WORKERS = 4


def extent(shape, v):
    """The exact bounding box from the CAD kernel. On some curved pieces the kernel's is loose: where it is more than 0.3 mm outside the
    mesh `v` and the kernel finds nothing of the shape in between, the box ends 0.05 mm outside the mesh."""
    from OCP.Bnd import Bnd_Box
    from OCP.BRepBndLib import BRepBndLib
    from build123d import Box, Pos
    b = Bnd_Box()
    BRepBndLib.AddOptimal_s(shape.wrapped, b, False, False)
    c = np.array(b.Get())
    lo, hi = c[:3].copy(), c[3:].copy()
    near = v.min(0) - 0.05, v.max(0) + 0.05
    for k in range(3):
        for end in (0, 1):
            if (near[0][k] - lo[k] if end == 0 else hi[k] - near[1][k]) > 0.25:
                a, z = c[:3] - 1, c[3:] + 1
                (z if end == 0 else a)[k] = near[end][k]
                slab = Pos(*((a + z) / 2)) * Box(*(z - a))
                rest = shape & slab
                if rest is None or not rest.faces():
                    (lo if end == 0 else hi)[k] = near[end][k]
    return lo, hi


def surface_points(v, lo, hi):
    """The extreme mesh vertex in each direction and one vertex near the middle of each cover box."""
    from scipy.spatial import cKDTree
    k = np.r_[v.argmin(0), v.argmax(0), cKDTree(v).query((lo + hi) / 2)[1]]
    return v[np.unique(k)]


def make(job):
    import parts as P
    from OCP.BinTools import BinTools
    out, folder = {}, os.path.join(P.CACHE, WORK)
    os.makedirs(folder, exist_ok=True)
    for n, p in P.catalogue(job).items():
        v, t = P.mesh(p.shape)
        path = os.path.join(folder, n.replace("/", "_") + ".bin")
        BinTools.Write_s(p.shape.wrapped, path)            # with its triangles
        if n in ("FL tyre", "FR tyre"):
            lo, hi = cover_round(v, t, 200, 200.0, 40.0)
        elif n in ("FL rim inner half", "FR rim inner half"):
            lo, hi = cover_round(v, t, 240, 25.0, 12.0)
        elif n.startswith("link front lower"):
            lo, hi = cover_end(v, t, 3.0)
        elif moves(n, P.SYSTEMS):
            lo, hi = cover(v, t, 900, gap=1.0, least=3.0)
        else:
            lo, hi = cover(v, t, 1000 if p.group == "bodywork" else CELLS if p.geometry in ("makerCad", "communityCad") else FEW)      # a sloping panel needs many boxes too
        filled = p.filled
        if len(t) == 12 and all(len(np.unique(v[:, k].round(6))) == 2 for k in range(3)):
            filled = [(v.min(0), v.max(0))]                # a plain box
        elo, ehi = extent(p.shape, v)
        np.savez(path[:-4] + ".npz", v=v, t=t, lo=lo, hi=hi, elo=elo, ehi=ehi, points=surface_points(v, lo, hi),
                 filled=np.array(filled, float).reshape(-1, 2, 3))
        out[n] = dict(path=path, group=p.group, geometry=p.geometry, match=p.match, source=p.source, wheel=p.wheel, body=p.body, ends=p.ends)
    return out


# ------------------------------------------------------------------ covers
def points_on(v, t, step):
    """Points on every triangle, at most `step` apart along its longest edge and across it, including its corners."""
    p = v[t]
    e = np.linalg.norm(p[:, [1, 2, 0]] - p, axis=2)                       # edges 01, 12, 20
    first = e.argmax(1)
    p = np.take_along_axis(p, ((first[:, None] + np.arange(3)) % 3)[:, :, None], axis=1)      # longest edge first
    a, b, c = p[:, 0], p[:, 1], p[:, 2]
    length = e.max(1)
    height = np.linalg.norm(np.cross(b - a, c - a), axis=1) / np.maximum(length, 1e-9)
    along, across = np.maximum(1, np.ceil(length / step)).astype(int), np.maximum(1, np.ceil(height / step)).astype(int)
    out = [c]
    key = along * 100000 + across
    for k in np.unique(key):
        m = key == k
        n, h = k // 100000, k % 100000
        r, u = np.meshgrid(np.arange(h) / h, np.arange(n + 1) / n, indexing="ij")
        r, u = r.ravel()[None, :, None], u.ravel()[None, :, None]
        out.append((((a[m, None] * (1 - u) + b[m, None] * u) * (1 - r)) + c[m, None] * r).reshape(-1, 3))
    return np.vstack(out)


def cover(v, t, cells, gap=3.0, least=5.0):
    """Boxes that contain every point of the surface, grown by TOL, and the closed space inside it."""
    from scipy import ndimage
    if len(t) == 12 and all(len(np.unique(v[:, k].round(6))) == 2 for k in range(3)):
        return v.min(0)[None] - TOL, v.max(0)[None] + TOL          # the part is a plain box
    p = points_on(v, t, gap)
    slack = gap * 0.6                                   # a triangle can cross a cell between points this far apart
    lo, hi = v.min(0), v.max(0)
    size = hi - lo + 1e-6
    cell = max(least, (np.prod(np.maximum(size, 5.0)) / cells) ** (1 / 3))
    while True:
        n = np.maximum(1, np.ceil(size / cell).astype(int))
        step = size / n
        idx = np.minimum(((p - lo) / step).astype(int), n - 1)
        grid = np.zeros(n + 2, bool)
        grid[tuple((idx + 1).T)] = True
        if grid.sum() <= cells:
            break
        cell *= 1.12
    number = np.cumsum(grid.ravel()).reshape(grid.shape) - 1
    at, count = number[tuple((idx + 1).T)], int(grid.sum())
    a, b = np.full((count, 3), np.inf), np.full((count, 3), -np.inf)
    for k in range(3):
        np.minimum.at(a[:, k], at, p[:, k])
        np.maximum.at(b[:, k], at, p[:, k])
    a, b = np.maximum(a - slack, lo) - TOL, np.minimum(b + slack, hi) + TOL
    inner = np.argwhere(ndimage.binary_fill_holes(grid) & ~grid) - 1
    return np.vstack([a, lo + inner * step]), np.vstack([b, lo + (inner + 1) * step])


def cover_round(v, t, sectors, thick, deep):
    """The same for a front tyre or inner rim: short pieces of rings round the axle, so that the hollow the links end in shows (V.3.2.4.a).
    A piece is split where the surface points leave more than 15 mm free, the hollow of the tyre; the rubber and the rim are thinner."""
    gap, fine, lip = 1.0, 3.0, 24.0                    # rows of depth `deep`, and of `fine` over the inboard lip, where the wishbones pass closest
    p = points_on(v, t, gap)
    slack = gap * 0.6
    c = (v.min(0) + v.max(0)) / 2
    x, z = p[:, 0] - c[0], p[:, 2] - c[2]
    r = np.hypot(x, z)
    turn = ((np.arctan2(z, x) / (2 * math.pi) + 0.5) * sectors).astype(int) % sectors
    side = 1 if c[1] > 0 else -1
    y0, wide = (side * v[:, 1]).min(), np.ptp(v[:, 1])
    edges = np.r_[np.arange(0, lip, fine), np.linspace(lip, wide, math.ceil((wide - lip) / deep) + 1)[:-1]]
    row, n = np.maximum(np.searchsorted(edges, side * p[:, 1] - y0, side="right") - 1, 0), len(edges)
    cell = turn * n + row
    order = np.lexsort((r, cell))
    p, r, cell = p[order], r[order], cell[order]
    run = np.cumsum(np.r_[True, (cell[1:] != cell[:-1]) | (np.diff(r) > 15.0)])
    first = np.r_[True, run[1:] != run[:-1]]
    start = r[first][run - 1]
    last = np.r_[first[1:], True]
    parts = np.maximum(1, np.ceil((r[last] - r[first]) / thick)).astype(int)[run - 1]
    width = (r[last] - r[first])[run - 1] / parts + 1e-9
    piece = np.minimum(((r - start) / width).astype(int), parts - 1)
    new = np.r_[True, (run[1:] != run[:-1]) | (piece[1:] != piece[:-1])]
    at = np.flatnonzero(new)
    a, b = np.minimum.reduceat(p, at), np.maximum.reduceat(p, at)
    return np.maximum(a - slack, v.min(0)) - TOL, np.minimum(b + slack, v.max(0)) + TOL


def cover_end(v, t, fine, beyond=500.0):
    """The same for a wishbone's outer end, which passes the rim's lip by a few millimetres: cells of `fine` farther out than `beyond`."""
    from scipy import ndimage
    gap = 0.4
    p = points_on(v, t, gap)
    slack = gap * 0.6
    out = np.abs(p[:, 1]) > beyond
    los, his = [], []
    for q, cell in ((p[~out], 12.0), (p[out], fine)):
        if not len(q):
            continue
        lo = q.min(0)
        idx = ((q - lo) / cell).astype(int)
        grid = np.zeros(idx.max(0) + 3, bool)
        grid[tuple((idx + 1).T)] = True
        at = np.unique(idx, axis=0, return_inverse=True)[1].ravel()
        a, b = np.full((at.max() + 1, 3), np.inf), np.full((at.max() + 1, 3), -np.inf)
        for k in range(3):
            np.minimum.at(a[:, k], at, q[:, k])
            np.maximum.at(b[:, k], at, q[:, k])
        los.append(np.maximum(a - slack, v.min(0)) - TOL)
        his.append(np.minimum(b + slack, v.max(0)) + TOL)
        inner = np.argwhere(ndimage.binary_fill_holes(grid) & ~grid) - 1             # cells inside the metal, joined in runs along x
        if len(inner):
            inner = inner[np.lexsort((inner[:, 0], inner[:, 2], inner[:, 1]))]
            new = np.r_[True, (np.diff(inner[:, 0]) != 1) | (np.diff(inner[:, 1:], axis=0) != 0).any(1)]
            los.append(lo + inner[new] * cell)
            his.append(lo + (inner[np.r_[new[1:], True]] + 1) * cell)
    return np.vstack(los), np.vstack(his)


# ------------------------------------------------------------------ clashes
PANELS = ("bodywork", "panels", "crash structure")


def expected(a, b, A, B):
    """Why two parts are meant to touch, or None."""
    g = {A["group"], B["group"]}
    if g == {"frame"}:
        return "welded"
    if A["wheel"] and A["wheel"] == B["wheel"]:
        return "same corner"
    if g == {"suspension"} and a.startswith("damper") and b.startswith("damper") and a[-2:] == b[-2:]:
        return "one damper"
    names = {a, b}
    for x, y in (("engine mount", "engine CBR600RR"), ("engine mount", "frame"), ("fuel filler", "fuel filler"), ("fuel filler neck riser", "fuel tank"),
                 ("exhaust", "exhaust"), ("exhaust headers", "engine CBR600RR"), ("runners", "engine CBR600RR"), ("runners", "plenum"), ("restrictor", "throttle"),
                 ("throttle body", "air filter"), ("plenum", "restrictor"), ("steering column", "steering rack"), ("steering column", "steering wheel"),
                 ("half shaft", "differential"), ("half shaft", "outer joint"), ("output sprocket", "engine CBR600RR"),
                 ("differential sprocket", "differential"), ("pedal sled", "master cylinder"), ("pedal sled", "brake fluid reservoir"), ("pedal rails", "frame FBS_L"), ("steering rack beam", "frame FSD"), ("steering column support", "frame FH"), ("anti-intrusion", "impact attenuator"),
                 ("anti-intrusion", "frame FB"), ("steering rack", "link front tie rod"),
                 ("manifold", "engine CBR600RR"), ("manifold", "runners"), ("fuel tank", "fuel tank"), ("fuel tank saddles", "frame MH"), ("fuel pump", "fuel pump"), ("fuel pump", "fuel tank"), ("fuel pump bracket", "frame SIL_L"),
                 ("battery box", "frame SIL_R"), ("ECU plate", "frame MH"), ("ECU plate", "frame SIW_M_L"), ("radiator brackets", "frame MHBS"),
                 ("seat brackets", "frame SIL"), ("seat brackets", "frame SHB"), ("hand levers", "steering column support"), ("switch panel", "frame FH"), ("head restraint", "frame HRS"),
                 ("catch can brackets", "catch can"), ("catch can brackets", "frame MHBS_U"), ("exhaust silencer hangers", "frame MHB_R"), ("tripod", "differential TRE"), ("boot", "differential TRE"), ("tripod", "outer joint"), ("boot", "outer joint"),
                 ("chain guard", "chain guard"), ("finger guard", "chain guard"), ("engine bolt", "engine CBR600RR"),      # welded; the engine model's bosses have no bolt holes
                 ("steering rack", "steering rack"), ("quick release", "steering"), ("balance bar", "pedal box"), ("balance bar", "master cylinder")):
        if any(p.startswith(x) and (q.startswith(y) or y in q) for p, q in ((a, b), (b, a))):
            return "joined"
    return None


def inside(p, v, t):
    """Which points are inside the surface, by winding number."""
    out, v, p = np.zeros(len(p)), v.astype(np.float32), p.astype(np.float32)
    a, b, c = v[t[:, 0]], v[t[:, 1]], v[t[:, 2]]
    for i in range(0, len(p), 20):
        q = p[i:i + 20, None]
        A, B, C = a - q, b - q, c - q
        la, lb, lc = (np.linalg.norm(x, axis=2) for x in (A, B, C))
        num = np.einsum("ijk,ijk->ij", A, np.cross(B, C))
        den = la * lb * lc + np.einsum("ijk,ijk->ij", A, B) * lc + np.einsum("ijk,ijk->ij", B, C) * la + np.einsum("ijk,ijk->ij", C, A) * lb
        out[i:i + 20] = 2 * np.arctan2(num, den).sum(1) / (4 * math.pi)
    return np.abs(out) > 0.5


def load(path):
    with np.load(path[:-4] + ".npz") as z:
        return {k: z[k] for k in z.files}


def in_boxes(p, lo, hi):
    out = np.zeros(len(p), bool)
    for a, b in zip(lo, hi):
        out |= np.all((p >= a) & (p <= b), axis=1)
    return out


def depth(A, B):
    """How far A's surface goes into B, from sampled points; and where."""
    from scipy.spatial import cKDTree
    from trimesh.triangles import closest_point
    lo, hi = np.maximum(A["v"].min(0), B["v"].min(0)) - 0.1, np.minimum(A["v"].max(0), B["v"].max(0)) + 0.1
    ta = A["v"][A["t"]]
    near = np.all((ta.max(1) >= lo) & (ta.min(1) <= hi), axis=1)
    if not near.any():
        return 0.0, None
    p = points_on(A["v"], A["t"][near], 3.0)
    p = p[np.all((p >= lo) & (p <= hi), axis=1)]
    p = p[in_boxes(p, B["lo"], B["hi"])]                   # the boxes contain all of B
    if not len(p):
        return 0.0, None
    p = p[np.random.default_rng(0).permutation(len(p))[:500]]
    p = p[inside(p, B["v"], B["t"])]
    if not len(p):
        return 0.0, None
    tb = B["v"][B["t"]]
    near = np.all((tb.max(1) >= lo - 30) & (tb.min(1) <= hi + 30), axis=1)
    rough = cKDTree(points_on(B["v"], B["t"][near] if near.any() else B["t"], 2.0)).query(p)[0]      # never below the true distance
    best, where = 0.0, None
    for k in np.argsort(-rough):
        if rough[k] <= max(best, CONTACT):
            break
        close = np.all((tb.min(1) <= p[k] + rough[k]) & (tb.max(1) >= p[k] - rough[k]), axis=1)
        d = np.linalg.norm(closest_point(tb[close], np.repeat(p[k][None], close.sum(), 0)) - p[k], axis=1).min()
        if d > best:
            best, where = float(d), p[k].round(0).tolist()
    return best, where


def touch(pairs):
    """[(a, b, depth, where)] for pairs (a, its file, b, its file) where one surface goes into the other."""
    meshes, out = {}, []

    def get(path):
        if path not in meshes:
            meshes[path] = load(path)
        return meshes[path]
    for a, pa, b, pb in pairs:
        ma, mb = get(pa), get(pb)
        d, where = max(depth(ma, mb), depth(mb, ma), key=lambda r: r[0])
        if d > CONTACT:
            out.append((a, b, d, where))
    return out


def joint(M, a, b, where):
    """A line's end at its fitting, or two sheets that meet at an edge: contact that the design intends."""
    if M[a]["group"] in PANELS and M[b]["group"] in PANELS:
        return True
    return any(math.dist(where, e) < 40.0 for n in (a, b) for e in M[n]["ends"])


def clashes(M):
    names, pairs = list(M), []
    for i, a in enumerate(names):
        A = M[a]
        for b in names[i + 1:]:
            B = M[b]
            if not (np.all(A["lo"].min(0) < B["hi"].max(0)) and np.all(B["lo"].min(0) < A["hi"].max(0))) or expected(a, b, A, B):
                continue
            if any(np.any(np.all((B["lo"] < h) & (B["hi"] > l), axis=1)) for l, h in zip(A["lo"], A["hi"])):
                pairs.append((a, A["path"], b, B["path"]))
    pairs.sort(key=lambda p: -len(M[p[0]]["t"]) - len(M[p[2]]["t"]))
    with ProcessPoolExecutor(WORKERS) as pool:
        return len(pairs), sorted((r for rows in pool.map(touch, [pairs[k::WORKERS] for k in range(WORKERS)]) for r in rows if not joint(M, r[0], r[1], r[3])), key=lambda r: -r[2])


# ------------------------------------------------------------------ pictures
COLOURS = {"frame": (45, 45, 50), "engine": (150, 152, 158), "bodywork": (60, 110, 200), "panels": (195, 197, 202), "exhaust": (170, 105, 55),
           "intake": (75, 75, 80), "fuel": (200, 60, 50), "drivetrain": (215, 165, 40), "cockpit": (70, 90, 120), "crash structure": (225, 200, 100),
           "controls": (60, 150, 130), "cooling": (70, 140, 200), "electrical": (120, 80, 160), "suspension": (190, 70, 60), "corners": (110, 125, 140),
           "wheels": (170, 172, 178), "tyres": (35, 35, 38), "lines": (220, 110, 30), "mounts": (95, 160, 90)}


def picture(M, path, azim, elev, hide=(), size=1700):
    """Orthographic picture: points on every surface, nearest one wins."""
    a, e = math.radians(azim), math.radians(elev)
    right, view = np.array([-math.sin(a), math.cos(a), 0]), np.array([math.cos(e) * math.cos(a), math.cos(e) * math.sin(a), math.sin(e)])
    up = np.cross(view, right)
    shown = [p for n, p in M.items() if p["group"] not in hide]
    c = np.vstack([p["v"][:: max(1, len(p["v"]) // 500)] for p in shown])
    u, w = c @ right, c @ up
    scale = size / (u.max() - u.min() + 80)
    W, H = size, int((w.max() - w.min() + 80) * scale)
    u0, w1 = u.min() - 40, w.max() + 40
    z, img = np.full(W * H, -np.inf), np.full((W * H, 3), 255.0)
    light = view * 0.75 + up * 0.55 + right * -0.35
    light /= np.linalg.norm(light)
    for p in shown:
        tri = p["v"][p["t"]]
        nrm = np.cross(tri[:, 1] - tri[:, 0], tri[:, 2] - tri[:, 0])
        area = np.linalg.norm(nrm, axis=1)
        ok = area > 1e-9
        tri, nrm, area = tri[ok], nrm[ok] / area[ok, None], area[ok] / 2
        seen = nrm @ view
        nrm = np.where(seen[:, None] < 0, -nrm, nrm)
        k = np.maximum(3, np.ceil(area * np.abs(seen) * scale ** 2 * 3.5).astype(int))
        for i in range(0, len(tri), 20000):
            rep = np.repeat(np.arange(i, min(i + 20000, len(tri))), k[i:i + 20000])
            r = np.random.default_rng(i).random((len(rep), 2))
            f = r.sum(1) > 1
            r[f] = 1 - r[f]
            q = tri[rep, 0] + r[:, :1] * (tri[rep, 1] - tri[rep, 0]) + r[:, 1:] * (tri[rep, 2] - tri[rep, 0])
            x, y = ((q @ right - u0) * scale).astype(int), ((w1 - q @ up) * scale).astype(int)
            in_ = (x >= 0) & (x < W) & (y >= 0) & (y < H)
            px, d = (y * W + x)[in_], (q @ view)[in_]
            shade = (0.42 + 0.58 * np.clip(nrm[rep][in_] @ light, 0, 1))[:, None] * np.array(COLOURS[p["group"]])
            order = np.argsort(d)
            px, d, shade = px[order], d[order], shade[order]
            last = np.r_[px[1:] != px[:-1], True] if len(px) else np.array([], bool)
            best = np.full(W * H, -1)
            best[px] = np.arange(len(px))
            m = np.flatnonzero(best >= 0)
            m = m[d[best[m]] > z[m]]
            z[m], img[m] = d[best[m]], shade[best[m]]
    from PIL import Image
    Image.fromarray(np.clip(img, 0, 255).astype(np.uint8).reshape(H, W, 3)).save(path, optimize=True)


def moves(name, systems):
    """How a link or hose at a front wheel moves with it, from its two ends in systems.json (V.3.2.4.a); None for any other part."""
    ends = {k["id"]: (k["from"], k["to"]) for k in systems["links"]} | {k["id"]: (k["path"][0], k["path"][-1]) for k in systems["lines"]}
    kind, _, rest = name.partition(" ")
    side = next((s for s in ("L", "R") if s in rest.split()), None)
    if kind == "line" and rest == f"brake front {side} hose":
        return {"body": [ends[rest][0]], "wheel": ends[rest][1], "steers": True}             # to the caliper, which turns with the wheel
    if kind != "link" or not rest.startswith("front "):
        return None
    if "tie rod" in rest:
        return {"body": [ends[rest][0]], "wheel": ends[rest][1], "steers": True, "rack": True}
    if "pushrod" in rest:                                  # from the lower wishbone up to the rocker
        return {"body": [ends[rest][1]], "wheel": ends[rest][0], "steers": False}
    level = rest.split()[1]                                # a wishbone and its pieces swing about the line through its two pivots
    fore, aft = ends[f"front {level} fore {side}"], ends[f"front {level} aft {side}"]
    return {"body": [fore[0], aft[0]], "wheel": fore[1], "steers": False}


def write(M, path):
    """parts.json: every part as the Lean checkers read it (../../docs/real-parts.md)."""
    import parts as P
    doc = {"format": "fsae-car-parts", "formatVersion": 1, "units": "mm", "source": "car-assembly/build.py", "parts": {}}
    down, up, at = (lambda a: (np.floor(a * 1000 + 1e-6) / 1000).tolist()), (lambda a: (np.ceil(a * 1000 - 1e-6) / 1000).tolist()), (lambda a: np.round(a, 3).tolist())
    for n, p in M.items():
        d = {"tyre": p["wheel"]} if n.endswith(" tyre") else {"wheel": p["wheel"]} if p["wheel"] else {}
        if p["body"]:
            d["body"] = True
        if "wheel" in d and " rim " in n or n.endswith(" wheel centre"):
            d["rim"] = True
        if (way := moves(n, P.SYSTEMS)) is not None:
            d["moves"] = way
        if n in ("steering wheel", "quick release"):
            d["role"] = "steeringWheel"                    # comes off with the wheel for the two templates (T.1.1.4.a, T.1.2.3.b)
        lo, hi = down(p["elo"]), up(p["ehi"])
        d.update(geometry=p["geometry"], match=p["match"], coverToleranceMm=TOL, extent={"min": lo, "max": hi},
                 cover=[{"min": (np.floor(a * 10) / 10).tolist(), "max": (np.ceil(b * 10) / 10).tolist()} for a, b in zip(p["lo"], p["hi"])],
                 points=[at(np.clip(q, lo, hi)) for q in p["points"]])
        if len(p["filled"]):
            d["filled"] = [{"min": at(a), "max": at(b)} for a, b in p["filled"]]
        if n in P.BD.FIREWALLS:                            # holes closed round a line or tube by a grommet or sealant
            holes = P.BD.solid_cells(n)[1]
            if holes:
                d["sealed"] = [{"box": {"min": at(np.array(a)), "max": at(np.array(b))}, "by": by} for (a, b), by in holes]
        if p["source"]:
            d["note"] = p["source"]
        doc["parts"][n] = d
    with open(path, "w") as f:
        json.dump(doc, f, separators=(",", ":"))


# g/cm3 by the start of a made part's name; steel where none fits. Parts of two materials have a mean by volume (ESTIMATE).
DENSITY = (("differential carrier", 2.81), ("rocker", 4.4), ("runners", 2.7), ("plenum", 2.7), ("restrictor", 2.7), ("manifold gaskets", 1.8),
           ("exhaust silencer packing", 0.12), ("fuel tank rubber", 1.2), ("fuel tank straps", 7.85), ("fuel tank saddles", 7.85), ("fuel tank", 2.7),
           ("fuel filler", 2.7), ("catch can brackets", 7.85), ("catch can", 2.7), ("fuel pump bracket", 7.85), ("fuel pump", 2.85),
           ("firewall grommets", 1.2), ("firewall", 2.7), ("floor", 2.7), ("head restraint plate", 2.9), ("head restraint", 0.1),
           ("nose", 1.8), ("side pod", 1.8), ("cockpit side", 1.8), ("front body", 1.8), ("battery box", 3.2), ("switch panel", 4.5), ("hand levers", 3.5))


def masses(M):
    """masses.json: mass and centre of every made part but the frame and the corners, from its solid. ../car-frame/mass.py reads it."""
    out = {}
    for n, p in M.items():
        if p["geometry"] != "teamCad" or p["group"] in ("frame", "corners", "lines") or n.startswith("frame "):
            continue
        a, b, c = (p["v"].astype(float)[p["t"][:, k]] for k in range(3))
        w = np.einsum("ij,ij->i", a, np.cross(b, c)) / 6
        rho = next((d for q, d in DENSITY if n.startswith(q)), 7.85)
        out[n] = {"kg": round(float(w.sum()) * rho / 1e6, 4), "at": ((a + b + c) * w[:, None] / 4).sum(0).__truediv__(w.sum()).round(1).tolist()}
    with open(os.path.join(HERE, "masses.json"), "w") as f:
        f.write("{\n" + ",\n".join(f" {json.dumps(n)}: {json.dumps(d)}" for n, d in sorted(out.items())) + "\n}\n")


def main():
    import parts as P
    t0 = time.time()
    M, kept = {}, os.path.join(P.CACHE, WORK, "parts.pickle")
    if "--again" in sys.argv:                           # the parts have not changed: only repeat the checks
        M = pickle.load(open(kept, "rb"))
    else:
        with ProcessPoolExecutor(WORKERS) as pool:
            for part in pool.map(make, [j[0] for j in P.JOBS]):
                M.update(part)
        pickle.dump(M, open(kept, "wb"))
    for p in M.values():
        p.update(load(p["path"]))
    print(f"{len(M)} parts, {sum(len(p['t']) for p in M.values())} triangles, {sum(len(p['lo']) for p in M.values())} boxes, "
          f"{time.time() - t0:.0f} s", flush=True)
    write(M, os.path.join(HERE, "parts.json"))
    masses(M)
    out = []
    for n, p in M.items():
        if n in P.BOX:
            b, lo, hi = P.BOX[n], p["v"].min(0), p["v"].max(0)
            for k in range(3):
                for side, d in (("-", b["min"][k] - lo[k]), ("+", hi[k] - b["max"][k])):
                    if d > 0.05:
                        out.append((n, side + "xyz"[k], float(d)))
    count, hits = clashes(M)
    print(f"{count} pairs checked for clashes, {time.time() - t0:.0f} s", flush=True)
    solid = [h for h in hits if M[h[0]]["group"] not in PANELS and M[h[1]]["group"] not in PANELS and "lines" not in (M[h[0]]["group"], M[h[1]]["group"])]
    lines = [h for h in hits if "lines" in (M[h[0]]["group"], M[h[1]]["group"])]
    panels = [h for h in hits if h not in solid and h not in lines]
    with open(os.path.join(HERE, "fit.md"), "w") as f:
        f.write("# How the parts fit\n\nWritten by `build.py`. Ride height, wheels straight. Found from points up to 3 mm apart on each surface (at most 500 for a pair), so a true depth can be a little more and a very small overlap can be missed.\n")
        f.write("\n## Outside the layout box\n\n" + ("| part | side | mm |\n|---|---|---|\n" + "".join(f"| {n} | {s} | {d:.1f} |\n" for n, s, d in out) if out else "None.\n"))
        for title, rows in (("Parts that run into each other", solid), ("Lines through parts", lines), ("Panels and bodywork that need a cut-out", panels)):
            f.write(f"\n## {title}\n\n" + ("| part | part | depth mm | near (x, y, z) |\n|---|---|---|---|\n" + "".join(
                f"| {a} | {b} | {d:.1f} | {', '.join('%.0f' % c for c in w) if w else ''} |\n" for a, b, d, w in rows) if rows else "None.\n"))
    print(f"outside their box: {len(out)}; clashes: {len(solid)} solid, {len(lines)} lines, {len(panels)} panels")
    for name, az, el, hide in (("car-cad.png", 40, 22, ("bodywork", "panels")), ("car-cad-body.png", 40, 22, ()), ("car-cad-side.png", 90, 0, ("bodywork", "panels"))):
        picture(M, os.path.join(HERE, name), az, el, hide)
    print(f"pictures, {time.time() - t0:.0f} s")
    if "--step" in sys.argv:
        step(M, P)
        print(f"STEP, {time.time() - t0:.0f} s")


def step(M, P):
    """One STEP file: a component per group, a named, coloured part in each."""
    from build123d import Color, Compound, export_step
    from OCP.BinTools import BinTools
    from OCP.TopoDS import TopoDS_Shape
    groups = {}
    for n, p in M.items():
        s = TopoDS_Shape()
        BinTools.Read_s(s, p["path"])
        c = Compound(s)
        c.label, c.color = n, Color(*(x / 255 for x in COLOURS[p["group"]]))
        groups.setdefault(p["group"], []).append(c)
    top = Compound(label="FSAE car", children=[Compound(label=g, children=cs) for g, cs in groups.items()])
    folder = os.path.join(P.CAD, "car-assembly")
    os.makedirs(folder, exist_ok=True)
    export_step(top, os.path.join(folder, "car.step"))


if __name__ == "__main__":
    main()
