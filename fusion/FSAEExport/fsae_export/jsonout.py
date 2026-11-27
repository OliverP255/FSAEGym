"""Serialise a `Design` to design.json text with exact decimal numbers."""

from __future__ import annotations

import json
from decimal import Decimal
from typing import Any, List

from . import contract
from .model import Design, Point
from .numbers import format_decimal


class _Num:
    """Marks a Decimal so the writer emits it as a bare JSON number."""

    __slots__ = ("text",)

    def __init__(self, d: Decimal):
        self.text = format_decimal(d)


def _pt(p: Point) -> dict:
    return {"x": _Num(p[0]), "y": _Num(p[1]), "z": _Num(p[2])}


def to_obj(d: Design) -> dict:
    """The design.json object, with numbers wrapped in `_Num`."""
    names = [n.id for n in d.nodes]
    members = []
    for m in d.members:
        segs = []
        for s in m.segments:
            if s.kind == "line":
                segs.append({"kind": "line", "from": names[s.start], "to": names[s.stop]})
            else:
                segs.append({"kind": "arc", "from": names[s.start], "via": _pt(s.via), "to": names[s.stop]})
        obj = {
            "id": m.id,
            "role": m.role,
            "material": m.material,
            "section": {"shape": m.shape, "od": _Num(m.od), "wall": _Num(m.wall)},
            "segments": segs,
        }
        if m.source_ids:
            obj["sourceIds"] = list(m.source_ids)
        members.append(obj)
    out = {
        "format": contract.FORMAT,
        "formatVersion": contract.FORMAT_VERSION,
        "units": {"length": "mm"},
        "source": {
            "tool": d.source.tool,
            "document": d.source.document,
            "exporter": d.source.exporter,
            "exportedAt": d.source.exported_at,
        },
        "vehicle": {"powertrain": d.powertrain, "construction": d.construction},
        "nodes": [{"id": n.id, "x": _Num(n.pos[0]), "y": _Num(n.pos[1]), "z": _Num(n.pos[2])} for n in d.nodes],
        "members": members,
    }
    if d.steering_wheel is not None:
        s = d.steering_wheel
        out["steeringWheel"] = {"center": _pt(s.center), "normal": _pt(s.normal), "outerRadius": _Num(s.outer_radius)}
    if d.driver_template is not None:
        t = d.driver_template
        out["driverTemplate"] = {"hip": _pt(t.hip), "shoulder": _pt(t.shoulder), "head": _pt(t.head)}
    if d.wheels:
        out["wheels"] = [
            {"position": w.position, "center": _pt(w.center), "axis": _pt(w.axis),
             "radius": _Num(w.radius), "width": _Num(w.width)}
            for w in d.wheels
        ]
    if d.certificates:
        certs = []
        for c in d.certificates:
            o = {"rule": c.rule, "quantity": c.quantity, "value": _Num(c.value), "unit": c.unit, "source": c.source}
            if c.subject is not None:
                o["subject"] = c.subject
            certs.append(o)
        out["certificates"] = certs
    return out


def _write(v: Any, indent: int, level: int, out: List[str]) -> None:
    pad = " " * (indent * (level + 1))
    end_pad = " " * (indent * level)
    if isinstance(v, _Num):
        out.append(v.text)
    elif isinstance(v, bool) or v is None:
        out.append(json.dumps(v))
    elif isinstance(v, int):
        out.append(str(v))
    elif isinstance(v, str):
        out.append(json.dumps(v, ensure_ascii=False))
    elif isinstance(v, dict):
        if not v:
            out.append("{}")
            return
        # Leaf objects (points, sections) stay on one line for readability.
        if all(isinstance(x, (_Num, str, int)) for x in v.values()):
            out.append("{" + ", ".join(json.dumps(k) + ": " + _inline(x) for k, x in v.items()) + "}")
            return
        out.append("{\n")
        items = list(v.items())
        for i, (k, x) in enumerate(items):
            out.append(pad + json.dumps(k) + ": ")
            _write(x, indent, level + 1, out)
            out.append(",\n" if i < len(items) - 1 else "\n")
        out.append(end_pad + "}")
    elif isinstance(v, list):
        if not v:
            out.append("[]")
            return
        out.append("[\n")
        for i, x in enumerate(v):
            out.append(pad)
            _write(x, indent, level + 1, out)
            out.append(",\n" if i < len(v) - 1 else "\n")
        out.append(end_pad + "]")
    else:
        raise TypeError(f"cannot serialise {type(v).__name__}")


def _inline(x: Any) -> str:
    if isinstance(x, _Num):
        return x.text
    if isinstance(x, str):
        return json.dumps(x, ensure_ascii=False)
    return str(x)


def dumps(d: Design, indent: int = 2) -> str:
    out: List[str] = []
    _write(to_obj(d), indent, 0, out)
    return "".join(out) + "\n"
