"""Plan a tube before drawing it: pure Python, millimetres, no Fusion.

`plan_tube` checks a polyline and its fillet radii and works out exactly what
should be drawn: the straight lines, the fillet arcs (tangent points, centre,
midpoint) and a plane that contains the whole tube. The Fusion drawing code
(`drawing.py`) draws from the plan and then compares what Fusion reports
against it, so a placement problem can never pass silently.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from numbers import Real
from typing import List, Optional, Sequence, Tuple, Union

from . import contract as C

Vec = Tuple[float, float, float]

# A straight run must be longer than this after fillets are cut out (mm).
MIN_LINE = 0.01
# Interior points closer to straight than this are a straight-through split (rad).
COLLINEAR = 1e-9
# Points farther than this from the tube's plane make a bent tube non-planar (mm).
PLANAR_TOL = 1e-4


class DrawError(ValueError):
    """The tube can't be drawn as asked. Nothing has been drawn."""


def _sub(a: Vec, b: Vec) -> Vec:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def _add(a: Vec, b: Vec) -> Vec:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def _mul(k: float, a: Vec) -> Vec:
    return (k * a[0], k * a[1], k * a[2])


def _dot(a: Vec, b: Vec) -> float:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _cross(a: Vec, b: Vec) -> Vec:
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def _norm(a: Vec) -> float:
    return math.sqrt(_dot(a, a))


def _unit(a: Vec) -> Vec:
    return _mul(1 / _norm(a), a)


@dataclass
class Line:
    start: Vec
    end: Vec


@dataclass
class Arc:
    start: Vec
    end: Vec
    center: Vec
    via: Vec          # midpoint of the arc
    radius: float
    corner: int       # index of the polyline point it rounds


@dataclass
class TubePlan:
    points: List[Vec]
    radii: List[Optional[float]]         # one per interior point; None = straight through
    pieces: List[Union[Line, Arc]] = field(default_factory=list)
    origin: Vec = (0.0, 0.0, 0.0)        # a plane containing the tube
    u: Vec = (1.0, 0.0, 0.0)             # in-plane direction along the first segment
    normal: Vec = (0.0, 0.0, 1.0)

    @property
    def bends(self) -> List[int]:
        return [i + 1 for i, r in enumerate(self.radii) if r is not None]


def _point(p, i: int) -> Vec:
    try:
        v = tuple(float(c) for c in p)
    except (TypeError, ValueError):
        raise DrawError(f"point {i} must be three numbers (mm), got {p!r}")
    if len(v) != 3 or not all(math.isfinite(c) for c in v):
        raise DrawError(f"point {i} must be three finite numbers (mm), got {p!r}")
    if any(abs(c) > float(C.COORD) for c in v):
        raise DrawError(f"point {i} {v} is more than {C.COORD} mm from the origin; points are in millimetres")
    return v  # type: ignore[return-value]


def plan_tube(points_mm: Sequence[Sequence[float]],
              fillets_mm: Union[None, Real, Sequence[Optional[Real]]] = None) -> TubePlan:
    """Check a tube centreline and work out the lines and fillet arcs.

    points_mm: polyline vertices in mm (x forward, y left, z up).
    fillets_mm: None (no bends allowed: every interior point must be on a
      straight line), one radius for every bend, or a list with one entry per
      interior point (a radius, or None for a straight-through point).
    """
    pts = [_point(p, i) for i, p in enumerate(points_mm)]
    if len(pts) < 2:
        raise DrawError("a tube needs at least two points")
    for i in range(len(pts) - 1):
        if _norm(_sub(pts[i + 1], pts[i])) <= float(C.MERGE_TOL):
            raise DrawError(f"points {i} and {i + 1} are the same point")
    n_inner = len(pts) - 2

    # Turning angle at each interior point.
    turns: List[float] = []
    for i in range(1, len(pts) - 1):
        d1 = _unit(_sub(pts[i], pts[i - 1]))
        d2 = _unit(_sub(pts[i + 1], pts[i]))
        s = _norm(_cross(d1, d2))
        c = _dot(d1, d2)
        turn = math.atan2(s, c)
        if turn > math.pi - 1e-6:
            raise DrawError(f"the tube doubles back on itself at point {i}")
        turns.append(turn)

    if fillets_mm is None:
        radii: List[Optional[float]] = [None] * n_inner
    elif isinstance(fillets_mm, Real) and not isinstance(fillets_mm, bool):
        radii = [None if t < COLLINEAR else float(fillets_mm) for t in turns]
    else:
        given = list(fillets_mm)
        if len(given) != n_inner:
            raise DrawError(f"give one fillet radius per interior point: {n_inner} expected, {len(given)} given "
                            f"(use None for a point the tube passes straight through)")
        radii = []
        for i, (r, t) in enumerate(zip(given, turns), start=1):
            if r is None or (isinstance(r, Real) and not isinstance(r, bool) and r == 0):
                radii.append(None)
            elif isinstance(r, Real) and not isinstance(r, bool) and math.isfinite(r) and r > 0:
                if t < COLLINEAR:
                    raise DrawError(f"point {i} is on a straight line, so it can't be filleted; use None")
                radii.append(float(r))
            else:
                raise DrawError(f"fillet radius for point {i} must be a positive number of mm or None, got {r!r}")

    for i, (r, t) in enumerate(zip(radii, turns), start=1):
        if r is None and t >= COLLINEAR:
            raise DrawError(f"the tube turns {math.degrees(t):.3f} degrees at point {i} with no fillet; one member "
                            f"must be one smooth tube, so give a fillet radius or end this member at point {i} "
                            f"and start another")

    # Fillets must fit: tangent length r * tan(turn / 2) at each end of each segment.
    tangent = [0.0] + [0.0 if r is None else r * math.tan(t / 2) for r, t in zip(radii, turns)] + [0.0]
    for j in range(len(pts) - 1):
        length = _norm(_sub(pts[j + 1], pts[j]))
        need = tangent[j] + tangent[j + 1]
        if length - need < MIN_LINE:
            raise DrawError(f"the fillets at the ends of segment {j} (points {j} to {j + 1}) need {need:.3f} mm of "
                            f"straight tube but the segment is {length:.3f} mm long; use smaller radii or move "
                            f"the points apart")

    # A plane containing the tube.
    origin, u = pts[0], _unit(_sub(pts[1], pts[0]))
    normal: Optional[Vec] = None
    for k in range(2, len(pts)):
        c = _cross(_sub(pts[1], pts[0]), _sub(pts[k], pts[0]))
        if _norm(c) > 1e-9 * _norm(_sub(pts[1], pts[0])) * _norm(_sub(pts[k], pts[0])):
            normal = _unit(c)
            break
    if normal is None:  # straight tube: the plane through it containing the vertical (or x if vertical)
        ref = (0.0, 0.0, 1.0) if _norm((u[0], u[1], 0.0)) > 1e-9 else (1.0, 0.0, 0.0)
        normal = _unit(_cross(u, ref))
    if any(r is not None for r in radii):
        for k, p in enumerate(pts):
            off = abs(_dot(_sub(p, origin), normal))
            if off > PLANAR_TOL:
                raise DrawError(f"a bent tube must lie in one plane, but point {k} is {off:.4f} mm off the plane "
                                f"of points 0-2; split it into members at a straight point")

    plan = TubePlan(points=pts, radii=radii, origin=origin, u=u, normal=normal)
    start = pts[0]
    for i in range(1, len(pts) - 1):
        r = radii[i - 1]
        if r is None:
            plan.pieces.append(Line(start, pts[i]))
            start = pts[i]
            continue
        p = pts[i]
        d1 = _unit(_sub(pts[i - 1], p))
        d2 = _unit(_sub(pts[i + 1], p))
        half = (math.pi - turns[i - 1]) / 2          # half the angle between the two legs
        t = r / math.tan(half)
        t1, t2 = _add(p, _mul(t, d1)), _add(p, _mul(t, d2))
        bis = _unit(_add(d1, d2))
        center = _add(p, _mul(r / math.sin(half), bis))
        via = _add(center, _mul(r, _unit(_sub(p, center))))
        plan.pieces.append(Line(start, t1))
        plan.pieces.append(Arc(t1, t2, center, via, r, i))
        start = t2
    plan.pieces.append(Line(start, pts[-1]))
    return plan


def plan_circle(center_mm: Sequence[float], normal: Sequence[float], radius_mm: float):
    """Check a reference circle (steering wheel rim, tyre). Returns (center, unit normal, radius)."""
    c = _point(center_mm, 0)
    try:
        n = tuple(float(x) for x in normal)
    except (TypeError, ValueError):
        raise DrawError(f"normal must be three numbers, got {normal!r}")
    if len(n) != 3 or not all(math.isfinite(x) for x in n) or _norm(n) == 0:
        raise DrawError(f"normal must be three finite numbers, not all zero, got {normal!r}")
    if not (isinstance(radius_mm, Real) and not isinstance(radius_mm, bool) and math.isfinite(radius_mm)
            and radius_mm > 0):
        raise DrawError(f"radius must be a positive number of mm, got {radius_mm!r}")
    return c, _unit(n), float(radius_mm)  # type: ignore[arg-type]


def in_plane_axis(normal: Vec) -> Vec:
    """A unit vector perpendicular to `normal` (for orienting circle sketches)."""
    ref = (0.0, 0.0, 1.0) if abs(normal[2]) < 0.9 else (1.0, 0.0, 0.0)
    return _unit(_cross(normal, ref))
