"""Python mirror of the Lean `Design` (Chassis/Design.lean).

Numbers are exact ``Decimal`` millimetres. Node references inside segments are
indices into ``Design.nodes``, as in Lean.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from decimal import Decimal
from typing import List, Optional, Tuple

Point = Tuple[Decimal, Decimal, Decimal]


@dataclass
class Node:
    id: str
    pos: Point


@dataclass
class Segment:
    kind: str  # "line" | "arc"
    start: int
    stop: int
    via: Optional[Point] = None  # arcs only


@dataclass
class Member:
    id: str
    role: str
    material: str
    shape: str
    od: Decimal
    wall: Decimal
    segments: List[Segment]
    source_ids: List[str] = field(default_factory=list)


@dataclass
class SteeringWheel:
    center: Point
    normal: Point
    outer_radius: Decimal


@dataclass
class DriverTemplate:
    """Centres of the F.5.6.5 template's hip, shoulder and head circles (side view)."""
    hip: Point
    shoulder: Point
    head: Point


@dataclass
class Wheel:
    position: str
    center: Point
    axis: Point
    radius: Decimal
    width: Decimal


@dataclass
class Certificate:
    rule: str
    quantity: str
    value: Decimal
    unit: str
    source: str
    subject: Optional[str] = None


@dataclass
class Source:
    tool: str
    document: str
    exporter: str
    exported_at: str


@dataclass
class Design:
    source: Source
    powertrain: str
    construction: str
    nodes: List[Node]
    members: List[Member]
    steering_wheel: Optional[SteeringWheel] = None
    wheels: List[Wheel] = field(default_factory=list)
    certificates: List[Certificate] = field(default_factory=list)
    driver_template: Optional[DriverTemplate] = None
