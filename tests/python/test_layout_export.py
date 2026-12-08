"""The Fusion layout exporter (fsae_export.layout_export): bodies drawn by
examples/car-layout/layout.py build() read back into layout.json, and a CAD
edit reaching the checker.

Fusion is simulated: each body is what build() draws, as a bounding box in
centimetres (with the float noise of the mm -> cm conversion), carrying the
attributes build() writes (layout.body_tags()).
"""

import copy
import importlib.util
import json
import os
import subprocess
import tempfile

import pytest

from fsae_export import layout_export as LE

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CHECK = os.path.join(ROOT, ".lake", "build", "bin", "layout-check")


def load_layout_py():
    spec = importlib.util.spec_from_file_location("car_layout", os.path.join(ROOT, "examples", "car-layout", "layout.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


L = load_layout_py()


def drawn_records(L=L):
    """What build() puts in Fusion, as the exporter sees it."""
    tags = L.body_tags()
    cm = lambda v: v / 10
    recs = []
    for k, v in L.BOXES.items():
        x0, x1, y0, y1, z0, z1 = v[:6]
        recs.append(LE.BodyRecord(k, (cm(x0), cm(y0), cm(z0)), (cm(x1), cm(y1), cm(z1)), tags[k]))
    for k, (x, y, z, _) in L.POINTS.items():
        r = 1.5
        recs.append(LE.BodyRecord(k, (cm(x) - r, cm(y) - r, cm(z) - r), (cm(x) + r, cm(y) + r, cm(z) + r), tags[k]))
    for k, (x, y, z, rad) in L.SPHERES.items():
        r = cm(rad)
        recs.append(LE.BodyRecord(k, (cm(x) - r, cm(y) - r, cm(z) - r), (cm(x) + r, cm(y) + r, cm(z) + r), tags[k]))
    for k, (x, y, z) in L.WHEELS.items():
        R, W = cm(L.TYRE_R), cm(L.TYRE_W) / 2
        recs.append(LE.BodyRecord(f"tyre {k}", (cm(x) - R, cm(y) - W, cm(z) - R), (cm(x) + R, cm(y) + W, cm(z) + R),
                                  tags[f"tyre {k}"]))
    recs.append(LE.BodyRecord("untagged sketch body", (0, 0, 0), (1, 1, 1), {}))
    return recs


def check(layout):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(layout, f)
        path = f.name
    try:
        p = subprocess.run([CHECK, path, "--json"], capture_output=True, text=True, timeout=120)
        return p.returncode, json.loads(p.stdout) if p.stdout.strip() else None, p.stderr
    finally:
        os.unlink(path)


def statuses(obj):
    return {r["id"]: r["status"] for r in obj["rules"]}


def close(a, b, tol=1e-6):
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(close(a[k], b[k], tol) for k in a)
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(close(x, y, tol) for x, y in zip(a, b))
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        return abs(a - b) <= tol
    return a == b


@pytest.fixture(scope="session", autouse=True)
def built():
    subprocess.run(["lake", "build", "layout-check"], cwd=ROOT, check=True, capture_output=True)


def test_export_reproduces_the_script():
    """Reading build()'s bodies back gives the script's layout to 1e-6 mm (exactly, for every box)."""
    out = LE.layout_from_records(drawn_records())
    ref = L.to_json()
    assert out["source"] == "fusion"
    for k in ("wheels", "points"):
        assert close(out[k], ref[k]), k
    assert out["boxes"] == ref["boxes"]          # box coordinates are decimals that survive mm -> cm -> mm
    assert close(out["driver95"], {p: list(ref["driver95"][p]) for p in ("hips", "shoulder", "head")})


def test_exported_layout_checks_the_same():
    code_s, from_script, _ = check(L.to_json())
    code_f, from_fusion, err = check(LE.layout_from_records(drawn_records()))
    assert from_fusion is not None, err
    assert statuses(from_fusion) == statuses(from_script) and code_f == code_s == 0


def test_a_cad_edit_reaches_the_checker():
    """Drag the brake light body up to 900 mm in Fusion: the export fails T.3.4.2.c."""
    recs = drawn_records()
    light = next(r for r in recs if r.name == "brake light")
    dz = 90.0 - (light.lo_cm[2] + light.hi_cm[2]) / 2
    light.lo_cm = (light.lo_cm[0], light.lo_cm[1], light.lo_cm[2] + dz)
    light.hi_cm = (light.hi_cm[0], light.hi_cm[1], light.hi_cm[2] + dz)
    out = LE.layout_from_records(recs)
    assert out["points"]["brake light"]["at"] == [-60, 0, 900]
    code, obj, _ = check(out)
    assert code == 1 and statuses(obj)["T.3.4.2.c"] == "fail"


def test_a_resized_plate_reaches_the_checker():
    recs = drawn_records()
    plate = next(r for r in recs if r.attrs.get("role") == "antiIntrusionPlate")
    plate.hi_cm = (plate.lo_cm[0] + 0.14, plate.hi_cm[1], plate.hi_cm[2])     # 1.4 mm thick
    code, obj, _ = check(LE.layout_from_records(recs))
    assert code == 1 and statuses(obj)["F.8.2.1"] == "fail"


def edited(f):
    recs = drawn_records()
    f(recs)
    return recs


def by(recs, name):
    return next(r for r in recs if r.name == name)


@pytest.mark.parametrize("change, message", [
    (lambda rs: by(rs, "pedal box").attrs.__setitem__("role", "pedals"), "role must be one of"),
    (lambda rs: by(rs, "brake light").attrs.__setitem__("role", "light"), "role must be one of"),
    (lambda rs: by(rs, "tyre RR").attrs.__setitem__("wheel", "FL"), "each once"),
    (lambda rs: rs.remove(next(r for r in rs if r.attrs.get("part") == "head")), "missing head"),
    (lambda rs: by(rs, "battery").attrs.__setitem__("layout", "blob"), "unknown layout kind 'blob'"),
])
def test_export_errors(change, message):
    with pytest.raises(LE.LayoutExportError, match=message):
        LE.layout_from_records(edited(change))


# ---- the Fusion API walk, on a minimal stand-in

class _Attr:
    def __init__(self, g, n, v):
        self.groupName, self.name, self.value = g, n, v
        self.deleted = False

    def deleteMe(self):
        self.deleted = True


class _Attrs:
    def __init__(self):
        self.items = []

    def add(self, g, n, v):
        self.items.append(_Attr(g, n, v))

    def itemsByGroup(self, g):
        self.items = [a for a in self.items if not a.deleted]
        return [a for a in self.items if a.groupName == g]


class _P:
    def __init__(self, x, y, z):
        self.x, self.y, self.z = x, y, z


class _Body:
    def __init__(self, rec):
        self.name = rec.name
        self.attributes = _Attrs()
        self.boundingBox = type("BB", (), {"minPoint": _P(*rec.lo_cm), "maxPoint": _P(*rec.hi_cm)})()
        self.nativeObject = None


class _Proxy:
    """An occurrence's body as Fusion returns it: model-space geometry, but no attributes of its own."""
    def __init__(self, native):
        self.name, self.boundingBox, self.nativeObject = native.name, native.boundingBox, native
        self.attributes = _Attrs()


class _Bodies:
    def __init__(self, bodies):
        self.bodies = bodies
        self.count = len(bodies)

    def item(self, i):
        return self.bodies[i]


def test_export_layout_walks_the_occurrences(tmp_path):
    recs = drawn_records()
    bodies = [_Body(r) for r in recs]
    for b, r in zip(bodies, recs):
        LE.tag_body(b, {"layout": "stale"})
        LE.tag_body(b, r.attrs)                       # replaces earlier tags (none, for the untagged body)
    occs = [type("Occ", (), {"bRepBodies": _Bodies([_Proxy(b) for b in bodies[i::2]])})() for i in range(2)]
    root = type("Root", (), {"bRepBodies": _Bodies([]), "allOccurrences": occs})()
    design = type("Design", (), {"rootComponent": root})()
    path = tmp_path / "layout.json"
    out = LE.export_layout(design, str(path))
    assert json.loads(path.read_text()) == out == LE.layout_from_records(recs)
