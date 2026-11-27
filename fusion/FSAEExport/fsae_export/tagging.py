"""Helpers for the AI agent (or a person) to tag a Fusion model.

Each helper checks its arguments against the contract before writing any
attribute, so a bad call changes nothing.

    from fsae_export import tagging
    tagging.set_vehicle(design, "IC")
    tagging.tag_member([line1, arc1, line2], "MH", "mainHoop", size="A")
    tagging.tag_steering_wheel(rim_circle)
    tagging.tag_wheel(tyre_circle, "FL", "177.8")
"""

from __future__ import annotations

from typing import Iterable

from . import contract as C


class TagError(ValueError):
    pass


def _mm_text(value) -> str:
    return C._mm_text(value)


def _clear(entity) -> None:
    for attr in list(entity.attributes.itemsByGroup(C.GROUP)):
        attr.deleteMe()


def set_vehicle(design, powertrain: str, construction: str = "tubeFrame") -> None:
    if powertrain not in C.POWERTRAINS:
        raise TagError(f"powertrain must be one of {C.POWERTRAINS}")
    if construction not in C.CONSTRUCTIONS:
        raise TagError(f"construction must be one of {C.CONSTRUCTIONS}")
    design.attributes.add(C.GROUP, "powertrain", powertrain)
    design.attributes.add(C.GROUP, "construction", construction)


def _is_arc(curve) -> bool:
    return str(getattr(curve, "objectType", "")).endswith("SketchArc")


def member_values(member: str, role: str, material: str = "steel", shape: str = "round",
                  od_mm=None, wall_mm=None, size=None, bent: bool = False) -> dict:
    """Check member arguments and return the attribute values. Raises TagError."""
    if not C.valid_id(member):
        raise TagError("member id must be 1-64 characters from A-Z a-z 0-9 _ - .")
    if role not in C.ROLES:
        raise TagError(f"role must be one of {C.ROLES}")
    if material not in C.MATERIALS:
        raise TagError(f"material must be one of {C.MATERIALS}")
    if shape not in C.SHAPES:
        raise TagError(f"shape must be one of {C.SHAPES}")
    try:
        od, wall = C.section_for(role, material, shape, size, od_mm, wall_mm, bent)
    except ValueError as e:
        raise TagError(str(e))
    return {"member": member, "role": role, "material": material, "shape": shape, "od": od, "wall": wall}


def tag_member(curves: Iterable, member: str, role: str, material: str = "steel", shape: str = "round",
               od_mm=None, wall_mm=None, size=None) -> None:
    """Tag the sketch lines/arcs that make up one piece of tubing. Replaces any
    existing fsae tags on those curves.

    Section: give od_mm and wall_mm (millimetres), or size="A".."D", or leave
    both out to use the size F.3.2.1 requires for the role (round steel only)."""
    curves = list(curves)
    if not curves:
        raise TagError("no curves given")
    values = member_values(member, role, material, shape, od_mm, wall_mm, size,
                           bent=any(_is_arc(c) for c in curves))
    for c in curves:
        _clear(c)
        for name in C.MEMBER_ATTRS:
            c.attributes.add(C.GROUP, name, values[name])


def tag_steering_wheel(circle) -> None:
    """Tag the sketch circle traced by the outer edge of the steering wheel rim."""
    _clear(circle)
    circle.attributes.add(C.GROUP, "ref", "steeringWheel")


def tag_driver_template(circle, part: str) -> None:
    """Tag one circle of the F.5.6.5 driver template: part is "hip", "shoulder" or
    "head". Draw the template in a side-view plane, positioned per F.5.6.6."""
    if part not in C.TEMPLATE_PARTS:
        raise TagError(f"part must be one of {C.TEMPLATE_PARTS}")
    _clear(circle)
    circle.attributes.add(C.GROUP, "ref", "driverTemplate")
    circle.attributes.add(C.GROUP, "part", part)


def tag_wheel(circle, position: str, width_mm) -> None:
    """Tag a tyre's outer circle (drawn in the wheel's centre plane)."""
    if position not in C.WHEEL_POSITIONS:
        raise TagError(f"position must be one of {C.WHEEL_POSITIONS}")
    width = _mm_text(width_mm)
    _clear(circle)
    circle.attributes.add(C.GROUP, "ref", "wheel")
    circle.attributes.add(C.GROUP, "wheel", position)
    circle.attributes.add(C.GROUP, "width", width)
