#!/usr/bin/env python3
"""Clean the scans, read the makers' CAD and draw our own parts, as sources.json says, and write parts/*.stl, library.json, CREDITS.md and preview.png.

    python3 cad-library/build.py [part ...]

Needs numpy, scipy, trimesh, scikit-image, fast-simplification, manifold3d, pymeshlab, pymeshfix and Pillow,
cadquery-ocp for makers' CAD, and build123d for our own parts. The downloads are kept in raw/ (not committed). A source that needs a login is put there by hand, as raw/<part>.<ext>.
"""
import concurrent.futures as cf
import hashlib
import importlib
import json
import sys
import urllib.request
import zipfile
from pathlib import Path

import fast_simplification
import manifold3d
import numpy as np
import pymeshfix
import pymeshlab
import trimesh
from scipy import ndimage
from scipy.optimize import least_squares
from scipy.spatial import cKDTree

import check

HERE = Path(__file__).resolve().parent
RAW = HERE / "raw"
FACES = 60_000        # triangles to aim for, unless the source gives its own
PATCH_FACES = 400_000  # an open scan is thinned to this before its holes are patched, which is slow
MAX_ERROR_MM = 1.0    # farthest the simplified surface may be from the full one; beyond it the build stops.
                      # A source may give its own
CAD_MM = 0.05         # farthest a flat triangle may be from the curved face of a maker's CAD it stands for


def fetch(part, src):
    """The scan's file, downloaded once."""
    found = sorted(RAW.glob(part + ".*"))
    if not found:
        if "download" not in src:
            sys.exit(f"{part}: download it by hand from {src['license']['source']} to {RAW}/{part}.<ext>")
        path = RAW / (part + Path(src["download"]).suffix)
        with urllib.request.urlopen(src["download"], timeout=120) as r:
            path.write_bytes(r.read())
        found = [path]
    return found[0]


def load(path, member=None):
    """One mesh with shared corners, and its largest connected piece alone."""
    if path.suffix == ".zip":
        with zipfile.ZipFile(path) as z:
            names = [n for n in z.namelist() if n.endswith(member) and not n.startswith("__MACOSX")]
            m = trimesh.load(z.open(names[0]), file_type=Path(member).suffix[1:], process=False)
    else:
        m = trimesh.load(path, process=False)
    if isinstance(m, trimesh.Scene):
        m = m.to_geometry()
    m = trimesh.Trimesh(m.vertices, m.faces, process=False)
    m.merge_vertices(merge_tex=True, merge_norm=True)
    m.update_faces(m.nondegenerate_faces())
    return m


def largest_piece(m):
    label = trimesh.graph.connected_component_labels(m.face_adjacency, node_count=len(m.faces))
    m.update_faces(label == np.bincount(label).argmax())
    m.remove_unreferenced_vertices()
    return m


def maker_cad(path, drop_loose):
    """Every body of a STEP or IGES file, joined where they touch, as one mesh.

    An IGES file can hold faces that belong to no solid. If it has no solids at all, they are the part: they are sewn into
    bodies, and each must close. If it has solids too, the source must say that the rest is to be dropped.
    """
    from OCP.BRep import BRep_Tool
    from OCP.BRepBuilderAPI import BRepBuilderAPI_Sewing
    from OCP.BRepMesh import BRepMesh_IncrementalMesh
    from OCP.IGESControl import IGESControl_Reader
    from OCP.STEPControl import STEPControl_Reader
    from OCP.TopAbs import TopAbs_FACE, TopAbs_REVERSED, TopAbs_SHELL, TopAbs_SOLID
    from OCP.TopExp import TopExp_Explorer
    from OCP.TopLoc import TopLoc_Location
    from OCP.TopoDS import TopoDS

    def each(shape, kind, outside=None):
        e = TopExp_Explorer(shape, kind) if outside is None else TopExp_Explorer(shape, kind, outside)
        while e.More():
            yield e.Current()
            e.Next()

    def mesh(shape):
        points, faces, n = [], [], 0
        for face in each(shape, TopAbs_FACE):
            at = TopLoc_Location()
            t = BRep_Tool.Triangulation_s(TopoDS.Face_s(face), at)
            if t is None:
                sys.exit(f"{path.name}: a face has no triangles")
            move = at.Transformation()
            points += [(p.X(), p.Y(), p.Z()) for p in (t.Node(i).Transformed(move) for i in range(1, t.NbNodes() + 1))]
            f = np.array([t.Triangle(i).Get() for i in range(1, t.NbTriangles() + 1)]) - 1 + n
            faces.append(f[:, ::-1] if face.Orientation() == TopAbs_REVERSED else f)
            n = len(points)
        m = trimesh.Trimesh(np.array(points), np.vstack(faces), process=False)
        m.merge_vertices(digits_vertex=4)
        m.update_faces(m.nondegenerate_faces())
        m.update_faces(m.unique_faces())
        if not m.is_watertight:
            fix = pymeshfix.MeshFix(np.asarray(m.vertices, float), np.asarray(m.faces, np.int32))
            fix.repair()
            m = trimesh.Trimesh(np.asarray(fix.points), np.asarray(fix.faces), process=False)
        if m.volume < 0:
            m.invert()
        return m

    reader = STEPControl_Reader() if path.suffix.lower() in (".step", ".stp") else IGESControl_Reader()
    reader.ReadFile(str(path))
    reader.TransferRoots()
    whole = reader.OneShape()
    bodies = list(each(whole, TopAbs_SOLID))
    loose = list(each(whole, TopAbs_FACE, TopAbs_SOLID))
    if loose and bodies and not drop_loose:
        sys.exit(f"{path.name}: {len(loose)} faces belong to no solid. Look at them, and set dropLoose if they are not the part")
    if not bodies:
        sew = BRepBuilderAPI_Sewing(0.01)
        for face in loose:
            sew.Add(face)
        sew.Perform()
        if sew.NbFreeEdges():
            sys.exit(f"{path.name}: {sew.NbFreeEdges()} open edges")
        bodies = list(each(sew.SewedShape(), TopAbs_SHELL))
    out = manifold3d.Manifold()
    for body in bodies:
        BRepMesh_IncrementalMesh(body, CAD_MM, False, 0.3, True)
        s = solid_of(mesh(body))
        if s is None:
            sys.exit(f"{path.name}: a body does not close")
        out += s
    return as_mesh(out), len(bodies)


def principal(m):
    """Directions of the surface's spread, narrowest first, as the rows of a rotation."""
    a, c = m.area_faces, m.triangles_center
    c = c - np.average(c, axis=0, weights=a)
    _, e = np.linalg.eigh((c * a[:, None]).T @ c)
    e = e.T
    if np.linalg.det(e) < 0:
        e[2] = -e[2]
    return e


def rotate(m, r):
    t = np.eye(4)
    t[:3, :3] = r
    m.apply_transform(t)


def circle(p):
    """Centre and radius of the circle through 2D points."""
    s = np.linalg.lstsq(np.c_[2 * p, np.ones(len(p))], (p ** 2).sum(1), rcond=None)[0]
    f = least_squares(lambda q: np.hypot(*(p - q[:2]).T) - q[2], [s[0], s[1], np.sqrt(s[2] + s[0] ** 2 + s[1] ** 2)], loss="soft_l1")
    return f.x


# One recipe for each kind of part: turn it to the library's axes (x forward, y left, z up) and put the origin on it.

def seat(m):
    rotate(m, np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]]))
    lo, hi = m.bounds
    m.apply_translation([-lo[0], -(lo[1] + hi[1]) / 2, -lo[2]])
    return m


def steering_wheel(m):
    rotate(m, np.array([[1, 0, 0], [0, 0, -1], [0, 1, 0]]))
    # the rim's own plane gives the axis
    v = m.vertices - m.vertices.mean(0)
    rim = v[np.hypot(v[:, 1], v[:, 2]) > 0.9 * np.ptp(v[:, 2]) / 2]
    axis = np.linalg.svd(rim - rim.mean(0), full_matrices=False)[2][2]
    axis *= np.sign(axis[0])
    m.apply_transform(trimesh.geometry.align_vectors(axis, [1, 0, 0]))
    v = m.vertices
    mid = (v[:, 1:].min(0) + v[:, 1:].max(0)) / 2
    far = np.hypot(*(v[:, 1:] - mid).T)
    y, z, _ = circle(v[far > 0.98 * far.max()][:, 1:])
    m.apply_translation([-v[:, 0].max(), -y, -z])
    return m


def half_shaft(m):
    rotate(m, np.array([[0, 0, 1], [-1, 0, 0], [0, -1, 0]]))   # scanned along x with the splined wheel end at -x
    e = principal(m)[2]
    m.apply_transform(trimesh.geometry.align_vectors(e * np.sign(e[1]), [0, 1, 0]))
    v = m.vertices
    bar = v[(v[:, 1] > v[:, 1].min() + 200) & (v[:, 1] < v[:, 1].min() + 380)]
    x, z, _ = circle(bar[:, [0, 2]])
    m.apply_translation([-x, -v[:, 1].min(), -z])
    return m


def wheel(m):
    e = principal(m)
    rotate(m, np.array([e[1], e[0], -e[2]]))
    v = m.vertices
    mid = (v.min(0) + v.max(0)) / 2
    far = np.hypot(v[:, 0] - mid[0], v[:, 2] - mid[2])
    x, z, _ = circle(v[far > 0.985 * far.max()][:, [0, 2]])
    tyre = v[far > 0.85 * far.max()][:, 1]
    m.apply_translation([-x, -(tyre.min() + tyre.max()) / 2, -z])
    # the bolt heads are on the outboard face: the hub reaches farther from the middle there
    r = np.hypot(m.vertices[:, 0], m.vertices[:, 2])
    hub = m.vertices[r < max(60, 1.3 * r.min())][:, 1]
    if hub.max() < -hub.min():
        rotate(m, np.diag([-1.0, -1.0, 1.0]))
    return m


def panel_filter(m):
    rotate(m, np.linalg.inv(m.bounding_box_oriented.transform)[:3, :3])
    r = np.eye(3)[np.argsort(m.extents)[::-1]]
    if np.linalg.det(r) < 0:
        r[1] = -r[1]
    rotate(m, r)
    m = solid(m, max(m.extents) / 250)
    # after `solid`, so that loose specks beside the part do not count in its size
    m.apply_scale(np.sqrt((199 / m.extents[0]) * (189 / m.extents[1])))
    lo, hi = m.bounds
    m.apply_translation([-(lo[0] + hi[0]) / 2, -(lo[1] + hi[1]) / 2, -lo[2]])
    return m


def solid(m, step):
    """A closed solid from an open scan: a grid of `step` mm, its small gaps closed, its inside filled."""
    from skimage.measure import marching_cubes
    pts = trimesh.sample.sample_surface(m, int(m.area / step ** 2 * 12), seed=0)[0]
    lo, pad = m.bounds[0], 6
    n = np.ceil(m.extents / step).astype(int) + 2 * pad + 1
    g = np.zeros(n, bool)
    g[tuple((np.round((pts - lo) / step).astype(int) + pad).T)] = True
    ball = ndimage.iterate_structure(ndimage.generate_binary_structure(3, 1), 4)
    g = ndimage.binary_fill_holes(ndimage.binary_closing(g, ball))
    # the grid's skin is centred on the surface, so its outer half is taken off with the level
    d = ndimage.distance_transform_edt(g) - ndimage.distance_transform_edt(~g)
    v, f, _, _ = marching_cubes(ndimage.gaussian_filter(d.astype(np.float32), 0.6), 0.5)
    out = trimesh.Trimesh((v - pad) * step + lo, f[:, ::-1], process=True)
    if out.volume < 0:
        out.invert()
    return largest_piece(out)


def repair(m, pieces):
    """A closed solid from an open scan by patching its holes only, the share of its surface that is patch in %, and the
    farthest and mean distance in mm that thinning the scan first moved it.

    The scan's `pieces` largest pieces are patched one by one, then joined.
    """
    label = trimesh.graph.connected_component_labels(m.face_adjacency, node_count=len(m.faces))
    whole, moved = manifold3d.Manifold(), (0.0, 0.0)
    for i in np.argsort(np.bincount(label))[::-1][:pieces]:
        one = m.submesh([np.flatnonzero(label == i)], append=True, repair=False)
        if len(one.faces) > PATCH_FACES:
            thin = trimesh.Trimesh(*fast_simplification.simplify(np.asarray(one.vertices, np.float32), np.asarray(one.faces),
                                                                 target_count=PATCH_FACES), process=False)
            moved = tuple(map(max, moved, distance(one, thin)))
            one = thin
        fix = pymeshfix.MeshFix(np.asarray(one.vertices, float), np.asarray(one.faces, np.int32))
        fix.repair()
        whole += solid_of(trimesh.Trimesh(np.asarray(fix.points), np.asarray(fix.faces), process=False))
    out = largest_piece(as_mesh(whole))   # without the bubbles that patching and joining leave inside
    scanned = cKDTree(trimesh.sample.sample_surface(m, 1_000_000, seed=0)[0])
    far = scanned.query(trimesh.sample.sample_surface(out, 100_000, seed=0)[0])[0]
    return out, round(100 * float((far > 1.2).mean()), 1), moved


def cut(m, src):
    """Take off what is not the part. `keep` holds planes [nx, ny, nz, d]: what has n.p >= d stays.
    `bore` holds rods [x1, y1, z1, x2, y2, z2, radius] to take away. Both in the scan's own axes, in mm."""
    s = solid_of(m)
    for *n, d in src.get("keep", []):
        s = s.trim_by_plane(n, d / np.linalg.norm(n))
    for rod in src.get("bore", []):
        a, b = np.array(rod[:3], float), np.array(rod[3:6], float)
        t = trimesh.geometry.align_vectors([0, 0, 1], b - a)
        t[:3, 3] = a
        s -= manifold3d.Manifold.cylinder(np.linalg.norm(b - a), rod[6], quality=96).transform(t[:3])
    return largest_piece(as_mesh(s))


def turned(m, src):
    """The source's own `turn` (the library's axes as rows, in the scan's axes) and `origin` (in the turned axes)."""
    r = np.array(src["turn"], float)
    r[0] /= np.linalg.norm(r[0])
    r[1] -= (r[1] @ r[0]) * r[0]
    r[1] /= np.linalg.norm(r[1])
    side = np.cross(r[0], r[1])
    if side @ r[2] < 0.99:
        sys.exit("turn is not a rotation")
    r[2] = side
    rotate(m, r)
    m.apply_translation(-np.array(src["origin"], float))
    return m


RECIPES = {"seat": seat, "steeringWheel": steering_wheel, "halfShaft": half_shaft, "wheel": wheel, "panelFilter": panel_filter}


def solid_of(m):
    """The mesh as a manifold3d solid, or None if it does not close."""
    try:
        s = manifold3d.Manifold(manifold3d.Mesh(np.asarray(m.vertices, np.float32), np.asarray(m.faces, np.uint32)))
    except manifold3d.ManifoldError:
        return None
    return s if s.num_tri() and s.volume() > 0 else None


def is_closed(m, bodies=1):
    """So many pieces, and every edge has exactly two triangles, with corners at one place counted as one, as an STL reader sees them."""
    m = trimesh.Trimesh(np.asarray(m.vertices, np.float32), m.faces, process=True)
    return m.is_watertight and m.is_winding_consistent and m.volume > 0 and m.body_count == bodies


def as_mesh(s):
    got = s.to_mesh()
    return trimesh.Trimesh(np.array(got.vert_properties[:, :3], float), got.tri_verts, process=False)


def part_sheets(s):
    """The solid as a mesh, with sheets that only touch moved 0.01 mm apart."""
    m = as_mesh(s)
    for _ in range(5):
        _, place, count = np.unique(np.asarray(m.vertices, np.float32), axis=0, return_inverse=True, return_counts=True)
        same = count[place.ravel()] > 1
        if not same.any():
            break
        m.vertices[same] -= 0.01 * m.vertex_normals[same]
    return largest_piece(m)   # without the bubbles inside it


def distance(a, b):
    """The farthest and mean distance between two surfaces in mm, over both ways."""
    ms = pymeshlab.MeshSet(verbose=False)
    for x in (a, b):
        ms.add_mesh(pymeshlab.Mesh(x.vertices, x.faces))
    ways = [ms.get_hausdorff_distance(sampledmesh=i, targetmesh=1 - i, samplenum=200_000) for i in (0, 1)]
    return max(w["max"] for w in ways), max(w["mean"] for w in ways)


def simplify(m, faces, limit):
    """Fewer triangles, and the distance to the full surface."""
    def finish(s):
        out = part_sheets(max(s.decompose(), key=lambda piece: piece.volume()))
        return out, *distance(m, out)

    v, f = fast_simplification.simplify(np.asarray(m.vertices, np.float32), np.asarray(m.faces), target_count=min(faces, len(m.faces)))
    s = solid_of(trimesh.Trimesh(v, f, process=True))
    if s is not None:
        got = finish(s)
        if got[1] <= limit:
            return got
    return finish(solid_of(m).simplify(MAX_ERROR_MM / 4))   # more triangles, but it stays close and closed


def build_cad(part, src, raw):
    """A maker's CAD as a mesh, with every body kept. Its error is at most the triangles' distance from the curved faces plus
    the simplifying."""
    m, bodies = maker_cad(raw, src.get("dropLoose", False))
    m = turned(m, src)
    limit = src.get("maxErrorMm", MAX_ERROR_MM)
    # a sealed space inside a body is filled: nothing can reach it, and it costs triangles
    pieces = [largest_piece(as_mesh(s)) for s in solid_of(m).decompose()]
    volume = sum(p.volume for p in pieces)
    filled = (volume - m.volume) / 1000
    done = [simplify(p, round(src.get("triangles", FACES) * len(p.faces) / len(m.faces)), limit) for p in pieces]
    out = trimesh.util.concatenate([d[0] for d in done])
    worst, mean = max(d[1] for d in done) + CAD_MM, max(d[2] for d in done) + CAD_MM
    lost = abs(out.volume / volume - 1)
    if not is_closed(out, len(pieces)) or worst > limit or lost > 0.002:
        sys.exit(f"{part}: closed {is_closed(out, len(pieces))}, {worst:.2f} mm from the CAD, volume off by {100 * lost:.2f} %")
    did = "Curved faces turned into triangles, " + ("bodies that touch joined, " if bodies > 1 else "") + "turned to the library's axes"
    if filled > 0.05:
        did += f", sealed spaces inside filled ({filled:.1f} cm3)"
    if "cutText" in src:
        did += ", " + src["cutText"]
    return out, worst, mean, {"bodies": len(pieces)}, f"{did}. Bodies: {bodies} in the maker's file, {len(pieces)} here. {len(out.faces):,} triangles."


def build(part):
    src = json.loads((HERE / "sources.json").read_text())[part]
    if "draw" in src:
        return part, write(part, src, *draw(part, src))
    raw = fetch(part, src)
    made = build_cad(part, src, raw) if src.get("cad") else build_scan(part, src, raw)
    return part, write(part, src, raw.read_bytes(), *made)


def draw(part, src):
    """One of our own parts, from the function in drawn/ that draws it. Its source file is the script."""
    sys.path.insert(0, str(HERE / "drawn"))
    import kit
    module, function = src["draw"].split(".")
    bodies = getattr(importlib.import_module(module), function)()
    for i, a in enumerate(bodies):
        if len(a.decompose()) != 1:
            sys.exit(f"{part}: body {i} is in {len(a.decompose())} pieces")
        for j, b in enumerate(bodies[:i]):
            if (a ^ b).volume() > 0.05:
                sys.exit(f"{part}: bodies {j} and {i} share {(a ^ b).volume():.2f} mm3")
    out = trimesh.util.concatenate([as_mesh(b) for b in bodies])
    if not is_closed(out, len(bodies)):
        sys.exit(f"{part}: not closed")
    code = b"".join((HERE / "drawn" / f"{m}.py").read_bytes() for m in ("kit", module))
    return code, out, kit.TOL, kit.TOL, {"bodies": len(bodies), "sizes": src["sizes"], "estimated": src["estimated"]}, \
        f"Drawn by `drawn/{module}.py`. {len(out.faces):,} triangles."


def build_scan(part, src, raw):
    m = load(raw, src.get("member"))
    before = len(m.faces)
    m.apply_scale(src.get("unitMm", 1))
    did, patched, moved = ["Turned to the library's axes"], None, (0.0, 0.0)
    if src["recipe"] == "panelFilter":
        did = ["Scaled", "gaps closed and filled to one solid", "turned to the library's axes"]
    elif src.get("patch"):
        m, patched, moved = repair(m, src["patch"])
        did.append("holes in the scan patched")
    else:
        m = largest_piece(m)
    if "keep" in src or "bore" in src:
        m = cut(m, src)
        did.append(src["cutText"])
    m = turned(m, src) if src["recipe"] == "turned" else RECIPES[src["recipe"]](m)
    limit = src.get("maxErrorMm", MAX_ERROR_MM)
    out, worst, mean = simplify(m, src.get("triangles", FACES), limit)
    worst, mean = worst + moved[0], mean + moved[1]   # no point can be farther than both steps together
    if not is_closed(out) or worst > limit:
        sys.exit(f"{part}: closed {is_closed(out)}, {worst:.2f} mm from the full surface")
    return (out, worst, mean, {} if patched is None else {"patchedPercent": patched},
            f"{', '.join(did)}, simplified from {before:,} to {len(out.faces):,} triangles.")


def write(part, src, raw, out, worst, mean, more, changes):
    """parts/<part>.stl and the part's entry in library.json."""
    path = HERE / "parts" / (part + ".stl")
    out.export(path)
    entry = {k: src[k] for k in ("kind", "name", "scan", "frame", "scale", "limits")}
    entry["file"] = f"parts/{part}.stl"
    entry["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    entry["triangles"] = len(out.faces)
    entry["extent"] = {"min": [round(float(x), 2) for x in out.bounds[0]], "max": [round(float(x), 2) for x in out.bounds[1]]}
    entry["volumeCm3"] = round(float(out.volume) / 1000, 1)
    entry["errorMm"] = {"max": round(worst, 3), "mean": round(mean, 3)}
    entry.update(more)
    entry["license"] = {**src["license"], "changes": changes}
    entry["rawSha256"] = hashlib.sha256(raw).hexdigest()
    print(part, entry["extent"], "triangles", len(out.faces), "holes through", 1 - out.euler_number // 2, "error", entry["errorMm"], {k: v for k, v in more.items() if k not in ("sizes", "estimated")}, flush=True)
    return entry


def picture(parts):
    """preview.png: each part from its front, side and top, three parts to a row."""
    from PIL import Image, ImageDraw
    size, sheet = 300, Image.new("L", (3 * 950, -(-len(parts) // 3) * 325), 255)
    draw = ImageDraw.Draw(sheet)
    for k, (part, e) in enumerate(parts.items()):
        left, high = k % 3 * 950, k // 3 * 325
        m = trimesh.load(HERE / e["file"])
        p, face = trimesh.sample.sample_surface(m, 300_000, seed=0)
        n = m.face_normals[face]
        for col, (depth, across, up, way) in enumerate(((0, 1, 2, 1), (1, 0, 2, -1), (2, 1, 0, -1))):
            s = (size - 10) / max(np.ptp(p[:, across]), np.ptp(p[:, up]))
            i = np.argsort(p[:, depth])
            x = ((p[:, across] - (p[:, across].min() + p[:, across].max()) / 2) * way * s + size / 2).astype(int)
            y = (size / 2 - (p[:, up] - (p[:, up].min() + p[:, up].max()) / 2) * s).astype(int)
            im = np.full((size, size), 255, np.uint8)
            im[y[i], x[i]] = np.clip(np.abs(n[i] @ np.eye(3)[[depth, up, across]].T @ [0.75, 0.55, 0.35]) * 190 + 40, 0, 235)
            sheet.paste(Image.fromarray(im), (left + col * 310, high + 22))
        draw.text((left + 6, high + 6), f"{part}   front / side / top", fill=0)
    sheet.save(HERE / "preview.png", optimize=True)


def main():
    RAW.mkdir(exist_ok=True)
    (HERE / "parts").mkdir(exist_ok=True)
    wanted = sys.argv[1:] or list(json.loads((HERE / "sources.json").read_text()))
    index = HERE / "library.json"
    lib = json.loads(index.read_text()) if index.exists() else {"format": "fsae-cad-library", "formatVersion": 1, "units": "mm",
                                                                 "axes": "x forward, y left, z up", "parts": {}}
    with cf.ProcessPoolExecutor(4) as ex:
        lib["parts"].update(dict(ex.map(build, wanted)))
    lib["parts"] = dict(sorted(lib["parts"].items()))
    index.write_text(json.dumps(lib, indent=1, ensure_ascii=False) + "\n")
    (HERE / "CREDITS.md").write_text(check.credits(lib))
    picture(lib["parts"])
    sys.exit("\n".join(check.problems(HERE)) or 0)


if __name__ == "__main__":
    main()
