"""Read a tagged chassis out of the active Fusion design.

This is the only module that reads geometry through the Fusion API. It turns
tagged entities into plain `RawEntity` records and hands them to `core`.

Fusion API members used (all lengths are centimetres, Fusion's internal unit):
  Application.get().activeProduct, Design.cast, Design.rootComponent,
  Design.findAttributes(group, ""), Design.attributes.itemsByGroup(group),
  Design.parentDocument.name, Attribute.parent/.name/.value,
  SketchLine/SketchArc/SketchCircle.cast, SketchCurve.parentSketch,
  Sketch.parentComponent/.name, SketchCurve.entityToken,
  SketchLine/SketchArc .startSketchPoint/.endSketchPoint, SketchPoint.worldGeometry,
  SketchArc.worldGeometry.evaluator.getParameterExtents()/getPointAtParameter(),
  SketchCircle.worldGeometry.center/.normal/.radius.

Only sketches in the root component are accepted, because `worldGeometry` on a
non-proxy entity inside an occurrence would not include the occurrence's
transform.
"""

from __future__ import annotations

import datetime
from typing import Dict, List, Optional, Sequence, Tuple

import adsk.core  # type: ignore
import adsk.fusion  # type: ignore

from . import contract as C
from .core import CheckReport, ExportError, RawDesign, RawEntity, RawPoint, check_raw, export_text


def _p(pt) -> RawPoint:
    return RawPoint(pt.x, pt.y, pt.z)


def _describe(kind: str, sketch) -> str:
    name = getattr(sketch, "name", "?") if sketch is not None else "?"
    return f"sketch {name!r} {kind}"


def _arc_via(arc) -> RawPoint:
    """A point strictly inside the arc: the parametric midpoint of its world geometry."""
    evaluator = arc.worldGeometry.evaluator
    ok, p0, p1 = evaluator.getParameterExtents()
    if not ok:
        raise ExportError([f"could not evaluate arc {arc.entityToken}"])
    ok, mid = evaluator.getPointAtParameter((p0 + p1) / 2.0)
    if not ok:
        raise ExportError([f"could not evaluate arc {arc.entityToken}"])
    return _p(mid)


def read_entity(entity, attrs: Dict[str, str], root) -> RawEntity:
    """Turn one tagged Fusion entity into a RawEntity."""
    line = adsk.fusion.SketchLine.cast(entity)
    if line:
        sketch = line.parentSketch
        return RawEntity(token=line.entityToken, kind="line", where=_describe("line", sketch), attrs=attrs,
                         in_root=sketch.parentComponent == root,
                         start=_p(line.startSketchPoint.worldGeometry),
                         end=_p(line.endSketchPoint.worldGeometry))
    arc = adsk.fusion.SketchArc.cast(entity)
    if arc:
        sketch = arc.parentSketch
        return RawEntity(token=arc.entityToken, kind="arc", where=_describe("arc", sketch), attrs=attrs,
                         in_root=sketch.parentComponent == root,
                         start=_p(arc.startSketchPoint.worldGeometry),
                         end=_p(arc.endSketchPoint.worldGeometry),
                         via=_arc_via(arc))
    circle = adsk.fusion.SketchCircle.cast(entity)
    if circle:
        sketch = circle.parentSketch
        geo = circle.worldGeometry
        return RawEntity(token=circle.entityToken, kind="circle", where=_describe("circle", sketch),
                         attrs=attrs, in_root=sketch.parentComponent == root,
                         center=_p(geo.center), normal=_p(geo.normal), radius=geo.radius)
    kind = getattr(entity, "objectType", type(entity).__name__)
    token = getattr(entity, "entityToken", repr(entity))
    return RawEntity(token=str(token), kind=str(kind), where=f"entity {kind}", attrs=attrs)


def collect(design) -> RawDesign:
    """Gather every entity carrying `fsae` attributes (except layout bodies), plus design-level attributes."""
    root = design.rootComponent
    by_token: Dict[str, Tuple[object, Dict[str, str]]] = {}
    orphans: List[str] = []
    for attr in design.findAttributes(C.GROUP, ""):
        parent = attr.parent
        if parent is None:
            orphans.append(f"{attr.name}={attr.value}")
            continue
        if adsk.fusion.Design.cast(parent):
            continue  # design-level attributes are read below
        token = parent.entityToken
        by_token.setdefault(token, (parent, {}))[1][attr.name] = attr.value
    design_attrs = {a.name: a.value for a in design.attributes.itemsByGroup(C.GROUP)}
    # Component layout bodies (tag fsae.layout) belong to layout_export, so the frame and the
    # layout can share one document. An entity that also carries fsae.member or fsae.ref is
    # still read, so a mixed-up tag is reported rather than skipped.
    entities = [read_entity(ent, attrs, root) for ent, attrs in by_token.values()
                if "layout" not in attrs or "member" in attrs or "ref" in attrs]
    try:
        document = design.parentDocument.name
    except Exception:
        document = ""
    return RawDesign(document=document, design_attrs=design_attrs, entities=entities, orphans=orphans)


def active_design():
    app = adsk.core.Application.get()
    design = adsk.fusion.Design.cast(app.activeProduct)
    if not design:
        raise ExportError(["the active product is not a Fusion design"])
    return design


def export_design(design, path: str, certificates: Optional[Sequence[dict]] = None,
                  strict: bool = False) -> List[str]:
    """Write design.json for `design` to `path`. Returns warnings; raises ExportError
    (and writes nothing) on any problem, or on any warning when strict=True."""
    stamp = datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat()
    text, warnings = export_text(collect(design), certificates, exported_at=stamp, strict=strict)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    return warnings


def export_active_design(path: str, certificates: Optional[Sequence[dict]] = None,
                         strict: bool = False) -> List[str]:
    """Entry point for scripts and MCP agents: export the active design to `path`."""
    return export_design(active_design(), path, certificates, strict)


def check_design(design, certificates: Optional[Sequence[dict]] = None, strict: bool = False) -> CheckReport:
    """Dry run: every export check, nothing written. Print `report.text()`."""
    try:
        raw = collect(design)
    except ExportError as e:
        return CheckReport(False, e.problems, [], f"FAIL: {len(e.problems)} problem(s) reading the model")
    return check_raw(raw, certificates, strict)


def check_active_design(certificates: Optional[Sequence[dict]] = None, strict: bool = False) -> CheckReport:
    return check_design(active_design(), certificates, strict)
