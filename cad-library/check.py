#!/usr/bin/env python3
"""Check the CAD library: every part may be published, is credited, and is a closed solid as library.json says.

    python3 cad-library/check.py [library folder]

Prints each problem and exits with 1 if there is one. Standard library only.
"""
import hashlib
import json
import struct
import sys
from collections import Counter
from pathlib import Path

# The only licences a part may have: each lets anyone publish copies and changed copies, also for money.
LICENSES = {
    "CC0-1.0": "https://creativecommons.org/publicdomain/zero/1.0/",
    "CC-BY-3.0": "https://creativecommons.org/licenses/by/3.0/",
    "CC-BY-4.0": "https://creativecommons.org/licenses/by/4.0/",
    "CC-BY-SA-4.0": "https://creativecommons.org/licenses/by-sa/4.0/",
    "MIT": "https://opensource.org/license/mit",
}
TEXTS = ("kind", "name", "frame", "scale", "limits", "file", "sha256")
NEAR_MM = 0.1         # how close a drawn part must be to an overall size that its maker or a standard gives
LICENSE_TEXTS = ("title", "author", "source", "rights", "changes")


def read_stl(data):
    """Triangles of a binary STL, each three corners."""
    n = struct.unpack_from("<I", data, 80)[0]
    if len(data) != 84 + 50 * n:
        raise ValueError("not a binary STL")
    return [(t[3:6], t[6:9], t[9:12]) for t in struct.iter_unpack("<12fxx", data[84:])]


def solid_problems(tris, entry):
    edges = Counter()
    for a, b, c in tris:
        edges[a, b] += 1
        edges[b, c] += 1
        edges[c, a] += 1
    if any(n != 1 or edges.get((b, a)) != 1 for (a, b), n in edges.items()):
        yield "the surface is not closed"
    volume = sum(a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])
                 for a, b, c in tris) / 6000
    if not volume > 0 or abs(volume - entry["volumeCm3"]) > 0.1:
        yield f"its volume is {volume:.1f} cm3, not {entry['volumeCm3']}"
    if len(tris) != entry["triangles"]:
        yield f"it has {len(tris)} triangles, not {entry['triangles']}"
    for i in range(3):
        v = [p[i] for t in tris for p in t]
        if abs(min(v) - entry["extent"]["min"][i]) > 0.01 or abs(max(v) - entry["extent"]["max"][i]) > 0.01:
            yield f"its extent along {'xyz'[i]} is {min(v):.2f} to {max(v):.2f}"


def size_problems(entry):
    """A part we drew ourselves says where its sizes come from and what was estimated, and has the overall sizes it claims."""
    if not entry["sizes"] or not str(entry.get("estimated") or "").strip():
        yield "a drawn part needs its sizes, and what was estimated"
    for s in entry["sizes"]:
        if not (str(s.get("what") or "").strip() and str(s.get("from") or "").strip() and s.get("mm", 0) > 0):
            yield f"size {s.get('what')} needs what it is, its mm, and where it comes from"
        elif "axis" in s:
            i = "xyz".index(s["axis"])
            got = entry["extent"]["max"][i] - entry["extent"]["min"][i]
            if abs(got - s["mm"]) > NEAR_MM:
                yield f"its {s['what']} is {got:.2f} mm, not {s['mm']}"


def part_problems(root, name, entry):
    for k in TEXTS:
        if not str(entry.get(k) or "").strip():
            yield f"no {k}"
    lic = entry.get("license") or {}
    if lic.get("id") not in LICENSES:
        yield f"licence {lic.get('id')} is not one the library takes"
    elif lic.get("url") != LICENSES[lic["id"]]:
        yield f"licence link is not {LICENSES[lic['id']]}"
    for k in LICENSE_TEXTS:
        if not str(lic.get(k) or "").strip():
            yield f"licence has no {k}"
    if "sizes" in entry:
        yield from size_problems(entry)
    if entry.get("file") != f"parts/{name}.stl":
        yield f"its file must be parts/{name}.stl"
        return
    path = root / entry["file"]
    if not path.is_file():
        yield "its file is missing"
        return
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != entry.get("sha256"):
        yield "its file is not the one in library.json"
        return
    try:
        yield from solid_problems(read_stl(data), entry)
    except (ValueError, struct.error, KeyError) as e:
        yield f"cannot be read: {e}"


def credits(lib):
    """The text of CREDITS.md."""
    out = ["# Credits", "", "Made by `build.py`. Each part has its own licence, below. This repository's MIT licence covers only the parts marked MIT, which we drew.", ""]
    for name, e in lib["parts"].items():
        x = e["license"]
        out += [f"- **{name}**: \"{x['title']}\" by {x['author']}, <{x['source']}>, licensed under [{x['id']}]({x['url']}). Changes: {x['changes']}"]
    return "\n".join(out) + "\n"


def problems(root):
    root = Path(root)
    lib = json.loads((root / "library.json").read_text())
    for name, entry in lib["parts"].items():
        for p in part_problems(root, name, entry):
            yield f"{name}: {p}"
    listed = {e.get("file") for e in lib["parts"].values()}
    for f in sorted((root / "parts").iterdir()):
        if f"parts/{f.name}" not in listed and f.name != ".DS_Store":
            yield f"parts/{f.name}: not in library.json, so nothing says it may be published"
    try:
        same = (root / "CREDITS.md").read_text() == credits(lib)
    except (OSError, KeyError):
        same = False
    if not same:
        yield "CREDITS.md does not match library.json"


def main():
    root = Path(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).resolve().parent)
    found = list(problems(root))
    print("\n".join(found) or f"{len(json.loads((root / 'library.json').read_text())['parts'])} parts, no problems")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
