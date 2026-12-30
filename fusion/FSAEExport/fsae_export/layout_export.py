"""Car layout export: a Fusion layout model -> layout.json (format fsae-car-layout).

The layout is drawn as solid bodies (``reference_car/car-layout/layout.py`` ``build()``),
each tagged with attributes in group ``fsae``:

    layout = box | point | wheel | template
    box:      role (antiIntrusionPlate, impactAttenuator, pedalBox, other) and optional
              material, construction, kind, covers, note
    point:    role (brakeLight, primaryMasterSwitch, other) and optional note
    wheel:    wheel (FL, FR, RL, RR); the body is the tyre cylinder, axle along y
    template: part (hips, shoulder, head); the body is the template circle's sphere

Geometry comes from each body's axis-aligned bounding box, so a moved or resized
body is what gets checked. A box is its bounding box. A point, a template part
and a wheel use the box centre; a wheel's radius is half its x extent and its
width is its y extent. Untagged bodies are ignored. Coordinates are converted
from Fusion's centimetres to millimetres and rounded to 1e-6 mm, to drop float
noise from the conversion; that rounding is the one change the exporter makes.

Fusion-free: ``export_layout(design)`` walks the Fusion API, and everything else
works on ``BodyRecord``s, so tests feed records directly.
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from typing import Dict, Iterable, List, Tuple

from . import contract as C

Vec = Tuple[float, float, float]

BOX_ROLES = ("antiIntrusionPlate", "impactAttenuator", "pedalBox", "nonCrushable", "seat", "lowVoltageBattery",
             "control", "airIntake", "fuelSystem", "firewall", "chainGuard", "headRestraint",
             "engine", "coolant", "brakeMasterCylinder", "brakeReservoir", "bodywork", "aeroDevice", "catchCan", "exhaust", "jackingPoint",
             "floorCloseout",
             "steeringColumn", "steeringRack", "other")
POINT_ROLES = ("brakeLight", "primaryMasterSwitch", "control", "lapBeltAnchor", "shoulderBeltAnchor",
               "antiSubmarineBeltAnchor", "groin", "exhaustOutlet", "steeringWheel", "brakeOverTravelSwitch",
               "inertiaSwitch", "drainHole", "other")
BOX_OPTIONAL = ("material", "construction", "kind", "covers", "note", "circuit", "fuelComponent",
                "innerDiameterMm", "axisFromVerticalDeg", "clear", "intakeComponent", "flowOrder", "fuel",
                "forwardEdgeRadiusMm", "system", "capacityL", "systemFluidL", "ventHoseInnerDiameterMm",
                "ventHoseOutletZ", "component")
NUMERIC_FIELDS = ("innerDiameterMm", "axisFromVerticalDeg", "flowOrder", "forwardEdgeRadiusMm", "capacityL",
                  "systemFluidL", "ventHoseInnerDiameterMm", "ventHoseOutletZ", "diameterMm")
BOOL_FIELDS = ("clear",)


def _field(k: str, v):
    """Fusion attributes are strings: numeric fields become numbers, flags become booleans."""
    if k in NUMERIC_FIELDS:
        try:
            x = float(v)
        except (TypeError, ValueError):
            raise LayoutExportError(f"attribute {k!r} must be a number (got {v!r})")
        return int(x) if x == int(x) else x
    if k in BOOL_FIELDS:
        if str(v).lower() in ("true", "1", "yes"):
            return True
        if str(v).lower() in ("false", "0", "no"):
            return False
        raise LayoutExportError(f"attribute {k!r} must be true or false (got {v!r})")
    return v
TEMPLATE_PARTS = {"hips": "hips", "shoulder": "shoulder", "head": "head"}
WHEELS = ("FL", "FR", "RL", "RR")


class LayoutExportError(ValueError):
    pass


@dataclass
class BodyRecord:
    name: str
    lo_cm: Vec
    hi_cm: Vec
    attrs: Dict[str, str] = field(default_factory=dict)


def mm(v_cm: float) -> float:
    r = round(v_cm * 10, 6)
    return 0.0 if r == 0 else (int(r) if r == int(r) else r)


def _mm3(v: Vec) -> List[float]:
    return [mm(c) for c in v]


def _centre(b: BodyRecord) -> List[float]:
    return [mm((a + c) / 2) for a, c in zip(b.lo_cm, b.hi_cm)]


def layout_from_records(records: Iterable[BodyRecord]) -> dict:
    out = {"format": "fsae-car-layout", "formatVersion": 1, "source": "fusion", "units": "mm",
           "axes": "x forward, y left, z up; z=0 ground", "wheels": {}, "boxes": {}, "points": {}}
    template: Dict[str, List[float]] = {}
    problems: List[str] = []
    for b in records:
        kind = b.attrs.get("layout")
        if kind is None:
            continue
        where = f"body {b.name!r}"
        if kind == "box":
            role = b.attrs.get("role")
            if role not in BOX_ROLES:
                problems.append(f"{where}: role must be one of {', '.join(BOX_ROLES)} (got {role!r})")
                continue
            e = {"min": _mm3(b.lo_cm), "max": _mm3(b.hi_cm), "role": role}
            e.update({k: _field(k, b.attrs[k]) for k in BOX_OPTIONAL if k in b.attrs})
            if b.name in out["boxes"]:
                problems.append(f"{where}: two boxes have this name")
            out["boxes"][b.name] = e
        elif kind == "point":
            role = b.attrs.get("role")
            if role not in POINT_ROLES:
                problems.append(f"{where}: role must be one of {', '.join(POINT_ROLES)} (got {role!r})")
                continue
            e = {"at": _centre(b), "role": role}
            if "note" in b.attrs:
                e["note"] = b.attrs["note"]
            if "diameterMm" in b.attrs:
                e["diameterMm"] = _field("diameterMm", b.attrs["diameterMm"])
            if b.name in out["points"]:
                problems.append(f"{where}: two points have this name")
            out["points"][b.name] = e
        elif kind == "wheel":
            pos = b.attrs.get("wheel")
            if pos not in WHEELS or pos in out["wheels"]:
                problems.append(f"{where}: wheel must be one of FL, FR, RL, RR, each once (got {pos!r})")
                continue
            out["wheels"][pos] = {"center": _centre(b), "radius": mm((b.hi_cm[0] - b.lo_cm[0]) / 2),
                                  "width": mm(b.hi_cm[1] - b.lo_cm[1])}
        elif kind == "template":
            part = b.attrs.get("part")
            if part not in TEMPLATE_PARTS or part in template:
                problems.append(f"{where}: part must be one of hips, shoulder, head, each once (got {part!r})")
                continue
            c = _centre(b)
            template[part] = [c[0], c[2]]
        else:
            problems.append(f"{where}: unknown layout kind {kind!r} (expected box, point, wheel, template)")
    if template:
        missing = [p for p in TEMPLATE_PARTS if p not in template]
        if missing:
            problems.append(f"driver template: missing {', '.join(missing)}")
        else:
            out["driver95"] = template
    if problems:
        raise LayoutExportError("; ".join(problems))
    return out


def tag_body(body, attrs: Dict[str, str]) -> None:
    """Write layout attributes on a Fusion body, replacing earlier ones."""
    for a in list(body.attributes.itemsByGroup(C.GROUP)):
        a.deleteMe()
    for k, v in attrs.items():
        body.attributes.add(C.GROUP, k, str(v))


def _records(design) -> List[BodyRecord]:
    recs = []
    root = design.rootComponent
    # Occurrence bodies are proxies, so their bounding boxes are in model coordinates. Attributes
    # live on the native body only: a proxy's attribute list is empty.
    for bodies in [root.bRepBodies] + [o.bRepBodies for o in root.allOccurrences]:
        for i in range(bodies.count):
            body = bodies.item(i)
            native = body.nativeObject or body
            attrs = {a.name: a.value for a in native.attributes.itemsByGroup(C.GROUP)}
            if "layout" not in attrs:
                continue
            bb = body.boundingBox
            recs.append(BodyRecord(body.name, (bb.minPoint.x, bb.minPoint.y, bb.minPoint.z),
                                   (bb.maxPoint.x, bb.maxPoint.y, bb.maxPoint.z), attrs))
    return recs


def export_layout(design, path: str = None) -> dict:
    """Read the tagged layout bodies of a Fusion design; write layout.json to `path` if given."""
    out = layout_from_records(_records(design))
    if path:
        with open(path, "w") as f:
            json.dump(out, f, indent=1)
    return out
