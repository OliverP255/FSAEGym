"""The CAD library's gate: the library passes it, and each way a part could get in wrongly is caught."""
import hashlib
import importlib.util
import json
import shutil
from pathlib import Path

import pytest

LIB = Path(__file__).resolve().parents[2] / "cad-library"
spec = importlib.util.spec_from_file_location("cad_library_check", LIB / "check.py")
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)
PART = "steering-wheel-peel3d"


def test_library_has_no_problems():
    assert list(check.problems(LIB)) == []


def test_every_drawn_part_is_ours_and_says_where_its_sizes_come_from():
    sources = json.loads((LIB / "sources.json").read_text())
    parts = json.loads((LIB / "library.json").read_text())["parts"]
    assert set(sources) == set(parts)
    for name, s in sources.items():
        assert ("draw" in s) == (parts[name]["license"]["id"] == "MIT") == ("sizes" in parts[name]), name
        if "draw" in s:
            module = s["draw"].split(".")[0]
            code = b"".join((LIB / "drawn" / f"{m}.py").read_bytes() for m in ("kit", module))
            assert hashlib.sha256(code).hexdigest() == parts[name]["rawSha256"], f"{name}: its script changed, so build it again"


@pytest.fixture
def one(tmp_path):
    """A library of one part, and a function that changes its entry and gives the problems."""
    (tmp_path / "parts").mkdir()
    shutil.copy(LIB / "parts" / f"{PART}.stl", tmp_path / "parts")
    entry = json.loads((LIB / "library.json").read_text())["parts"][PART]

    def run(change=lambda e: None):
        change(entry)
        lib = {"parts": {PART: entry}}
        (tmp_path / "library.json").write_text(json.dumps(lib))
        (tmp_path / "CREDITS.md").write_text(check.credits(lib))
        return list(check.problems(tmp_path))
    run.root = tmp_path
    return run


def test_one_part_passes(one):
    assert one() == []


@pytest.mark.parametrize("licence", ["CC-BY-NC-4.0", "CC-BY-ND-4.0", "CC-BY-NC-SA-4.0", "GrabCAD", "Sketchfab Standard", "", None])
def test_other_licences_are_refused(one, licence):
    assert any("not one the library takes" in p for p in one(lambda e: e["license"].update(id=licence)))


def test_licence_link_must_be_the_licence(one):
    assert any("licence link" in p for p in one(lambda e: e["license"].update(url="https://creativecommons.org/licenses/by-nc/4.0/")))


@pytest.mark.parametrize("field", check.LICENSE_TEXTS)
def test_credit_must_be_complete(one, field):
    assert any(f"licence has no {field}" in p for p in one(lambda e: e["license"].update({field: " "})))


def test_unlisted_file_is_refused(one):
    (one.root / "parts" / "from-grabcad.step").write_text("x")
    assert any("from-grabcad.step: not in library.json" in p for p in one())


def test_swapped_file_is_refused(one):
    f = one.root / "parts" / f"{PART}.stl"
    f.write_bytes(f.read_bytes()[:-1] + b"\x01")
    assert any("not the one in library.json" in p for p in one())


def test_open_surface_is_refused(one):
    f = one.root / "parts" / f"{PART}.stl"
    d = f.read_bytes()
    n = int.from_bytes(d[80:84], "little") - 1
    f.write_bytes(d[:80] + n.to_bytes(4, "little") + d[84:-50])
    found = one(lambda e: e.update(sha256=hashlib.sha256(f.read_bytes()).hexdigest(), triangles=n))
    assert any("not closed" in p for p in found)


def test_wrong_size_is_refused(one):
    assert any("extent along y" in p for p in one(lambda e: e["extent"]["max"].__setitem__(1, 200)))


SIZE = {"what": "across", "mm": 344.6, "from": "a drawing", "axis": "y"}


def test_drawn_part_with_its_sizes_passes(one):
    assert one(lambda e: e.update(sizes=[SIZE], estimated="the rest")) == []


@pytest.mark.parametrize("change, problem", [
    ({"sizes": [{**SIZE, "mm": 345.0}], "estimated": "the rest"}, "not 345.0"),
    ({"sizes": [{**SIZE, "from": " "}], "estimated": "the rest"}, "where it comes from"),
    ({"sizes": [], "estimated": "the rest"}, "needs its sizes"),
    ({"sizes": [SIZE]}, "what was estimated"),
])
def test_drawn_part_must_back_its_sizes(one, change, problem):
    assert any(problem in p for p in one(lambda e: e.update(change)))


def test_missing_credits_are_refused(one):
    one()
    (one.root / "CREDITS.md").unlink()
    assert "CREDITS.md does not match library.json" in list(check.problems(one.root))
