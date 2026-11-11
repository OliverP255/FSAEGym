"""Shared test helpers."""

import json
from fractions import Fraction

from fsae_export import fusion_adapter
from fsae_export.core import export_text

STAMP = "2026-11-09T00:00:00+00:00"


def export(fb, certificates=None):
    """Export a FrameBuilder's fake design to design.json text."""
    text, warnings = export_text(fusion_adapter.collect(fb.design), certificates, exported_at=STAMP)
    return text


def q(x) -> str:
    """Exact rational as Lean prints it (Fraction prints the same way)."""
    return str(Fraction(x))


def pt(p) -> dict:
    return {"x": q(p[0]), "y": q(p[1]), "z": q(p[2])}


def expected_canonical(d) -> dict:
    """What `chassis-parse --canonical` must print for the Python model `d`."""
    names = [n.id for n in d.nodes]
    out = {
        "format": "fsae-chassis-design-canonical",
        "formatVersion": 1,
        "source": {"tool": d.source.tool, "document": d.source.document,
                   "exporter": d.source.exporter, "exportedAt": d.source.exported_at},
        "vehicle": {"powertrain": d.powertrain, "construction": d.construction},
        "nodes": [{"id": n.id, "x": q(n.pos[0]), "y": q(n.pos[1]), "z": q(n.pos[2])} for n in d.nodes],
        "members": [{
            "id": m.id, "role": m.role, "material": m.material,
            "section": {"shape": m.shape, "od": q(m.od), "wall": q(m.wall)},
            "segments": [({"kind": "line", "from": names[s.start], "to": names[s.stop]} if s.kind == "line"
                          else {"kind": "arc", "from": names[s.start], "via": pt(s.via), "to": names[s.stop]})
                         for s in m.segments],
            "sourceIds": list(m.source_ids)} for m in d.members],
        "wheels": [{"position": w.position, "center": pt(w.center), "axis": pt(w.axis),
                    "radius": q(w.radius), "width": q(w.width)} for w in d.wheels],
        "certificates": [dict({"rule": c.rule, "quantity": c.quantity, "value": q(c.value), "unit": c.unit,
                               "source": c.source}, **({"subject": c.subject} if c.subject is not None else {}))
                         for c in d.certificates],
    }
    if d.steering_wheel is not None:
        s = d.steering_wheel
        out["steeringWheel"] = {"center": pt(s.center), "normal": pt(s.normal), "outerRadius": q(s.outer_radius)}
    return out


def lean_canonical(lean, text):
    code, out, err = lean(text, canonical=True)
    assert code == 0, err
    return json.loads(out)
