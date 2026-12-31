#!/usr/bin/env python3
"""Clean the scans in sources.json and write parts/*.stl, library.json, CREDITS.md and preview.png.

    python3 cad-library/build.py [part ...]

Needs numpy, scipy, trimesh, scikit-image, fast-simplification, manifold3d, pymeshlab and Pillow. The downloads are kept in raw/ (not
committed). A source that needs a login is put there by hand, as raw/<part>.<ext>.
"""
import concurrent.futures as cf
import hashlib
import json
import sys
import urllib.request
import zipfile
from pathlib import Path

import fast_simplification
import manifold3d
import numpy as np
import pymeshlab
import trimesh
from scipy import ndimage
from scipy.optimize import least_squares

import check

HERE = Path(__file__).resolve().parent
RAW = HERE / "raw"
FACES = 60_000        # triangles to aim for, unless the source gives its own
MAX_ERROR_MM = 1.0    # farthest the simplified surface may be from the full one; beyond it the build stops.
                      # A source may give its own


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
    hub = m.vertices[np.hypot(m.vertices[:, 0], m.vertices[:, 2]) < 60][:, 1]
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


RECIPES = {"seat": seat, "steeringWheel": steering_wheel, "halfShaft": half_shaft, "wheel": wheel, "panelFilter": panel_filter}


def solid_of(m):
    """The mesh as a manifold3d solid, or None if it does not close."""
    try:
        s = manifold3d.Manifold(manifold3d.Mesh(np.asarray(m.vertices, np.float32), np.asarray(m.faces, np.uint32)))
    except manifold3d.ManifoldError:
        return None
    return s if s.num_tri() and s.volume() > 0 else None


def is_closed(m):
    """One piece, and every edge has exactly two triangles, with corners at one place counted as one, as an STL reader sees them."""
    m = trimesh.Trimesh(np.asarray(m.vertices, np.float32), m.faces, process=True)
    return m.is_watertight and m.is_winding_consistent and m.volume > 0 and m.body_count == 1


def part_sheets(s):
    """The solid as a mesh, with sheets that only touch moved 0.01 mm apart."""
    got = s.to_mesh()
    m = trimesh.Trimesh(np.array(got.vert_properties[:, :3], float), got.tri_verts, process=False)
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


def build(part):
    src = json.loads((HERE / "sources.json").read_text())[part]
    raw = fetch(part, src)
    m = load(raw, src.get("member"))
    before = len(m.faces)
    if src["recipe"] != "panelFilter":
        m = largest_piece(m)
    m = RECIPES[src["recipe"]](m)
    limit = src.get("maxErrorMm", MAX_ERROR_MM)
    out, worst, mean = simplify(m, src.get("triangles", FACES), limit)
    if not is_closed(out) or worst > limit:
        sys.exit(f"{part}: closed {is_closed(out)}, {worst:.2f} mm from the full surface")
    path = HERE / "parts" / (part + ".stl")
    out.export(path)
    done = "Turned to the library's axes, simplified"
    if src["recipe"] == "panelFilter":
        done = "Scaled, gaps closed and filled to one solid, turned to the library's axes, simplified"
    entry = {k: src[k] for k in ("kind", "name", "scan", "frame", "scale", "limits")}
    entry["file"] = f"parts/{part}.stl"
    entry["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    entry["triangles"] = len(out.faces)
    entry["extent"] = {"min": [round(float(x), 2) for x in out.bounds[0]], "max": [round(float(x), 2) for x in out.bounds[1]]}
    entry["volumeCm3"] = round(float(out.volume) / 1000, 1)
    entry["errorMm"] = {"max": round(worst, 3), "mean": round(mean, 3)}
    entry["license"] = {**src["license"], "changes": f"{done} from {before:,} to {len(out.faces):,} triangles."}
    entry["rawSha256"] = hashlib.sha256(raw.read_bytes()).hexdigest()
    print(part, entry["extent"], "triangles", len(out.faces), "holes through", 1 - out.euler_number // 2, "error", entry["errorMm"], flush=True)
    return part, entry


def picture(parts):
    """preview.png: each part from its front, side and top."""
    from PIL import Image, ImageDraw
    size, sheet = 300, Image.new("L", (3 * 310, len(parts) * 325), 255)
    draw = ImageDraw.Draw(sheet)
    rng = np.random.default_rng(0)
    for row, (part, e) in enumerate(parts.items()):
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
            sheet.paste(Image.fromarray(im), (col * 310, row * 325 + 22))
        draw.text((6, row * 325 + 6), f"{part}   front / side / top", fill=0)
    sheet.save(HERE / "preview.png", optimize=True)


def main():
    RAW.mkdir(exist_ok=True)
    (HERE / "parts").mkdir(exist_ok=True)
    wanted = sys.argv[1:] or list(json.loads((HERE / "sources.json").read_text()))
    index = HERE / "library.json"
    lib = json.loads(index.read_text()) if index.exists() else {"format": "fsae-cad-library", "formatVersion": 1, "units": "mm",
                                                                 "axes": "x forward, y left, z up", "parts": {}}
    with cf.ProcessPoolExecutor(3) as ex:
        lib["parts"].update(dict(ex.map(build, wanted)))
    lib["parts"] = dict(sorted(lib["parts"].items()))
    index.write_text(json.dumps(lib, indent=1, ensure_ascii=False) + "\n")
    (HERE / "CREDITS.md").write_text(check.credits(lib))
    picture(lib["parts"])
    sys.exit("\n".join(check.problems(HERE)) or 0)


if __name__ == "__main__":
    main()
