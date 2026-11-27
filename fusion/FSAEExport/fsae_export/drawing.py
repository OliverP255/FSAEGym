"""Draw tagged tubes and reference circles in Fusion from millimetre coordinates.

    from fsae_export import drawing
    design = drawing.new_design()                       # or an existing design
    drawing.set_vehicle(design, "IC")
    drawing.draw_tube(design, "MH", [(0, -250, 100), (0, -250, 1150), (0, 250, 1150), (0, 250, 100)],
                      fillets_mm=100, role="mainHoop")  # size from the role (F.3.2.1): A
    drawing.draw_tube(design, "MHB_R", [(0, -250, 1030), (-650, -200, 260)], role="mainHoopBrace")
    drawing.draw_steering_wheel(design, (800, 0, 540), normal=(-0.94, 0, 0.342), outer_radius_mm=135)
    drawing.draw_wheel(design, "FL", (1330, 600, 228.6), axis=(0, 1, 0), radius_mm=228.6, width_mm=177.8)

Everything here takes millimetres; the Fusion API's centimetres stay inside.

Tilted tubes. Fusion sketches are planar and a tube may lie in any plane. Three
ways of placing a sketch are tried, in order, until one works:

  "sketch3d"  a sketch on the XY plane with points given off the plane
  "planes"    construction planes built only from offsets of the origin planes
              (point = three planes, plane = three points); keeps the design
              parametric, at the cost of extra timeline features
  "direct"    a sketch moved with `Sketch.transform`; needs a direct-modelling
              design. Converting a parametric design discards its timeline, so
              this is only used with allow_direct=True.

Whatever is used, every drawn point is read back from Fusion and compared with
the plan; a tube that did not land exactly where asked is deleted and the next
method tried. If none works, DrawError lists what each attempt reported, and
nothing is left in the design.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import adsk.core  # type: ignore
import adsk.fusion  # type: ignore

from . import contract as C
from . import tagging
from .tubeplan import Arc, DrawError, Line, TubePlan, in_plane_axis, plan_circle, plan_tube

CM_PER_MM = 0.1
VERIFY_TOL_MM = 1e-5
STRATEGIES = ("sketch3d", "planes", "direct")

set_vehicle = tagging.set_vehicle

_chosen: Dict[object, str] = {}          # design key -> strategy that last worked
_offset_planes: Dict[Tuple[object, int, float], object] = {}


def _key(design):
    return getattr(design, "entityToken", None) or id(design)


def _P(p_mm) -> "adsk.core.Point3D":
    return adsk.core.Point3D.create(p_mm[0] * CM_PER_MM, p_mm[1] * CM_PER_MM, p_mm[2] * CM_PER_MM)


def _mm(pt) -> Tuple[float, float, float]:
    return (pt.x / CM_PER_MM, pt.y / CM_PER_MM, pt.z / CM_PER_MM)


def _sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def _cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def new_design(app=None, parametric: bool = True):
    """Open a new design document and return its Design."""
    app = app or adsk.core.Application.get()
    app.documents.add(adsk.core.DocumentTypes.FusionDesignDocumentType)
    design = adsk.fusion.Design.cast(app.activeProduct)
    if not parametric:
        design.designType = adsk.fusion.DesignTypes.DirectDesignType
    return design


# ------------------------------------------------------------------ placement


@dataclass
class _Placed:
    sketch: object
    to_sketch: Callable
    created: List[object] = field(default_factory=list)


def _place_sketch3d(design, name, origin, u, normal, allow_direct):
    root = design.rootComponent
    sk = root.sketches.add(root.xYConstructionPlane)
    sk.name = name
    return _Placed(sk, lambda p: sk.modelToSketchSpace(_P(p)), [sk])


def _offset_plane(design, axis: int, value_mm: float, created: List[object]):
    """Construction plane at coordinate `value_mm` on `axis` (0 x, 1 y, 2 z), as an
    offset of the origin plane normal to that axis. Reused when asked again;
    newly made planes are appended to `created` so a failed attempt removes them."""
    k = (_key(design), axis, value_mm)
    cached = _offset_planes.get(k)
    if cached is not None and getattr(cached, "isValid", True):
        return cached
    root = design.rootComponent
    base = (root.yZConstructionPlane, root.xZConstructionPlane, root.xYConstructionPlane)[axis]
    n = base.geometry.normal
    sign = (n.x, n.y, n.z)[axis]
    if abs(abs(sign) - 1) > 1e-9:
        raise DrawError("origin construction plane normal is not along its axis")
    inp = root.constructionPlanes.createInput()
    inp.setByOffset(base, adsk.core.ValueInput.createByReal(value_mm * CM_PER_MM / sign))
    plane = root.constructionPlanes.add(inp)
    created.append(plane)
    plane.isLightBulbOn = False
    o = plane.geometry.origin
    coord = (o.x, o.y, o.z)[axis] / CM_PER_MM  # every point of the plane has this coordinate
    if abs(coord - value_mm) > VERIFY_TOL_MM:
        raise DrawError(f"offset plane landed at {coord} mm instead of {value_mm} mm on axis {'xyz'[axis]}")
    _offset_planes[k] = plane
    return plane


def _place_planes(design, name, origin, u, normal, allow_direct):
    root = design.rootComponent
    v = _cross(normal, u)
    targets = [origin, tuple(origin[i] + 100 * u[i] for i in range(3)), tuple(origin[i] + 100 * v[i] for i in range(3))]
    created: List[object] = []
    points = []
    try:
        for t in targets:
            planes = [_offset_plane(design, axis, t[axis], created) for axis in range(3)]
            inp = root.constructionPoints.createInput()
            inp.setByThreePlanes(*planes)
            cp = root.constructionPoints.add(inp)
            cp.isLightBulbOn = False
            created.append(cp)
            if max(abs(a - b) for a, b in zip(_mm(cp.geometry), t)) > VERIFY_TOL_MM:
                raise DrawError(f"construction point landed at {_mm(cp.geometry)} instead of {t}")
            points.append(cp)
        inp = root.constructionPlanes.createInput()
        inp.setByThreePoints(*points)
        plane = root.constructionPlanes.add(inp)
        plane.isLightBulbOn = False
        created.append(plane)
        sk = root.sketches.add(plane)
        sk.name = name
        created.append(sk)
    except Exception:
        _cleanup(created)
        raise
    return _Placed(sk, lambda p: sk.modelToSketchSpace(_P(p)), created)


def _place_direct(design, name, origin, u, normal, allow_direct):
    if design.designType != adsk.fusion.DesignTypes.DirectDesignType:
        if not allow_direct:
            raise DrawError("needs a direct-modelling design; converting discards the timeline, so pass "
                            "allow_direct=True to permit it")
        design.designType = adsk.fusion.DesignTypes.DirectDesignType
    root = design.rootComponent
    xv = adsk.core.Vector3D.create(*u)
    zv = adsk.core.Vector3D.create(*normal)
    yv = zv.crossProduct(xv)
    xv.normalize()
    yv.normalize()
    zv.normalize()
    m = adsk.core.Matrix3D.create()
    m.setWithCoordinateSystem(_P(origin), xv, yv, zv)
    sk = root.sketches.add(root.xYConstructionPlane)
    try:
        sk.transform = m
    except Exception:
        sk.deleteMe()
        raise
    sk.name = name
    return _Placed(sk, lambda p: sk.modelToSketchSpace(_P(p)), [sk])


_PLACERS = {"sketch3d": _place_sketch3d, "planes": _place_planes, "direct": _place_direct}


def _cleanup(entities) -> None:
    for e in reversed(list(entities)):
        for k in [k for k, v in _offset_planes.items() if v is e]:
            del _offset_planes[k]
        try:
            e.deleteMe()
        except Exception:
            pass


def _with_placement(design, name, origin, u, normal, placement, allow_direct, draw, circle_normal=None):
    if placement != "auto" and placement not in STRATEGIES:
        raise DrawError(f"placement must be 'auto' or one of {STRATEGIES}")
    key = _key(design)
    order = list(STRATEGIES) if placement == "auto" else [placement]
    if placement == "auto" and key in _chosen:
        order.remove(_chosen[key])
        order.insert(0, _chosen[key])
    if circle_normal is not None and abs(abs(circle_normal[2]) - 1) > 1e-12:
        order = [s for s in order if s != "sketch3d"]  # an XY sketch only holds circles normal to z
    failures = []
    for strategy in order:
        placed = None
        try:
            placed = _PLACERS[strategy](design, name, origin, u, normal, allow_direct)
            result = draw(placed)
        except Exception as e:  # report and try the next way
            failures.append(f"{strategy}: {e}")
            if placed is not None:
                _cleanup(placed.created)
            continue
        _chosen[key] = strategy
        return result
    raise DrawError(f"could not place {name}; " + "; ".join(failures))


# ------------------------------------------------------------------ tubes


def _close(a, b) -> bool:
    return max(abs(x - y) for x, y in zip(a, b)) <= VERIFY_TOL_MM


def _draw_tube_plan(placed: _Placed, plan: TubePlan) -> List[object]:
    sk, S = placed.sketch, placed.to_sketch
    lines_api = sk.sketchCurves.sketchLines
    lines = []
    prev = None
    for a, b in zip(plan.points, plan.points[1:]):
        line = lines_api.addByTwoPoints(prev.endSketchPoint if prev else S(a), S(b))
        lines.append(line)
        prev = line
    arcs = {}
    for i in plan.bends:
        arc = sk.sketchCurves.sketchArcs.addFillet(lines[i - 1], lines[i - 1].endSketchPoint.geometry,
                                                   lines[i], lines[i].startSketchPoint.geometry,
                                                   plan.radii[i - 1] * CM_PER_MM)
        if not arc:
            raise DrawError(f"Fusion could not fillet point {i}")
        arcs[i] = arc
    curves = []
    for i, line in enumerate(lines):
        curves.append(line)
        if i + 1 in arcs:
            curves.append(arcs[i + 1])
    _verify(curves, plan)
    return curves


def _verify(curves, plan: TubePlan) -> None:
    """Every drawn curve must be where the plan says, in world coordinates."""
    if len(curves) != len(plan.pieces):
        raise DrawError(f"drew {len(curves)} curves, expected {len(plan.pieces)}")
    for k, (curve, piece) in enumerate(zip(curves, plan.pieces)):
        a = _mm(curve.startSketchPoint.worldGeometry)
        b = _mm(curve.endSketchPoint.worldGeometry)
        if not ((_close(a, piece.start) and _close(b, piece.end)) or (_close(a, piece.end) and _close(b, piece.start))):
            raise DrawError(f"curve {k} is at {a}-{b} mm, expected {piece.start}-{piece.end} mm")
        if isinstance(piece, Arc):
            ok, p0, p1 = curve.worldGeometry.evaluator.getParameterExtents()
            ok2, mid = curve.worldGeometry.evaluator.getPointAtParameter((p0 + p1) / 2)
            if not (ok and ok2):
                raise DrawError(f"could not evaluate arc {k}")
            m = _mm(mid)
            r = math.dist(m, piece.center)
            if abs(r - piece.radius) > VERIFY_TOL_MM or math.dist(m, piece.via) > piece.radius:
                raise DrawError(f"arc {k} is not the planned fillet (midpoint {m} mm)")


def _member_ids(design) -> set:
    return {a.value for a in design.findAttributes(C.GROUP, "member") if a.parent is not None}


def draw_tube(design, member: str, points_mm: Sequence[Sequence[float]], fillets_mm=None, *, role: str,
              size: Optional[str] = None, od_mm=None, wall_mm=None, material: str = "steel",
              shape: str = "round", placement: str = "auto", allow_direct: bool = False) -> List[object]:
    """Draw one piece of tubing through `points_mm`, fillet its bends, tag it,
    and return its curves in order.

    fillets_mm: None (straight tube; interior points must be collinear), one
      radius for every bend, or one entry per interior point (radius or None).
    Section: size="A".."D", or od_mm and wall_mm, or neither to use the size
      F.3.2.1 requires for `role` (bent upper side impact members get size D).
    All checks run before anything is drawn; on any failure nothing is left behind.
    """
    plan = plan_tube(points_mm, fillets_mm)
    tagging.member_values(member, role, material, shape, od_mm, wall_mm, size, bent=bool(plan.bends))
    if member in _member_ids(design):
        raise DrawError(f"member id {member!r} is already used in this design")
    curves = _with_placement(design, f"tube {member}", plan.origin, plan.u, plan.normal, placement, allow_direct,
                             lambda placed: _draw_tube_plan(placed, plan))
    tagging.tag_member(curves, member, role, material, shape, od_mm, wall_mm, size)
    return curves


# ------------------------------------------------------------------ circles


def _draw_circle(design, name, center_mm, normal, radius_mm, placement, allow_direct):
    c, n, r = plan_circle(center_mm, normal, radius_mm)

    def draw(placed: _Placed):
        circle = placed.sketch.sketchCurves.sketchCircles.addByCenterRadius(placed.to_sketch(c), r * CM_PER_MM)
        geo = circle.worldGeometry
        got_c = _mm(geo.center)
        gn = (geo.normal.x, geo.normal.y, geo.normal.z)
        par = math.sqrt(sum(x * x for x in _cross(gn, n))) / math.sqrt(sum(x * x for x in gn))
        if not _close(got_c, c) or par > 1e-9 or abs(geo.radius / CM_PER_MM - r) > VERIFY_TOL_MM:
            raise DrawError(f"circle landed at {got_c} mm (normal {gn}, radius {geo.radius / CM_PER_MM} mm)")
        return circle

    return _with_placement(design, name, c, in_plane_axis(n), n, placement, allow_direct, draw, circle_normal=n)


def draw_steering_wheel(design, center_mm, normal, outer_radius_mm, placement: str = "auto",
                        allow_direct: bool = False):
    """Draw and tag the circle traced by the outer edge of the steering wheel rim."""
    circle = _draw_circle(design, "steering wheel", center_mm, normal, outer_radius_mm, placement, allow_direct)
    tagging.tag_steering_wheel(circle)
    return circle


def driver_template_centres(hip_xz, back_angle_deg: float, neck_angle_deg: float, y_mm: float = 0.0):
    """Centres (mm) of the F.5.6.5 template's hip, shoulder and head circles.

    hip_xz: (x, z) of the hip circle's centre, placed per F.5.6.6 (on the seat
    bottom, at least 915 mm from the rearmost face of the pedals in their most
    forward position). back_angle_deg: the hip-to-shoulder line's angle from
    vertical, positive leaning rearward (the seat back). neck_angle_deg: the
    shoulder-to-head line's angle from vertical, positive leaning rearward."""
    hx, hz = (float(v) for v in hip_xz)
    b, n = math.radians(back_angle_deg), math.radians(neck_angle_deg)
    sx, sz = hx - float(C.TEMPLATE_HIP_TO_SHOULDER) * math.sin(b), hz + float(C.TEMPLATE_HIP_TO_SHOULDER) * math.cos(b)
    kx, kz = sx - float(C.TEMPLATE_SHOULDER_TO_HEAD) * math.sin(n), sz + float(C.TEMPLATE_SHOULDER_TO_HEAD) * math.cos(n)
    y = float(y_mm)
    return {"hip": (hx, y, hz), "shoulder": (sx, y, sz), "head": (kx, y, kz)}


def draw_driver_template(design, hip_xz, back_angle_deg: float, neck_angle_deg: float, y_mm: float = 0.0,
                         placement: str = "auto", allow_direct: bool = False):
    """Draw and tag the F.5.6.5 driver template (95th percentile male) in the
    side-view plane y = y_mm: hip and shoulder circles of 200 mm diameter, head
    (with helmet) circle of 300 mm, centres 490 mm and 280 mm apart. Position it
    per F.5.6.6 (seat rearmost, pedals forward, hip on the seat bottom, shoulders
    on the seat back, head within 25 mm of the head restraint). Returns the
    circles by part. See driver_template_centres for the angles."""
    centres = driver_template_centres(hip_xz, back_angle_deg, neck_angle_deg, y_mm)
    out = {}
    for part in C.TEMPLATE_PARTS:
        circle = _draw_circle(design, f"driver template {part}", centres[part], (0.0, 1.0, 0.0),
                              float(C.TEMPLATE_RADII[part]), placement, allow_direct)
        tagging.tag_driver_template(circle, part)
        out[part] = circle
    return out


def draw_wheel(design, position: str, center_mm, axis, radius_mm, width_mm, placement: str = "auto",
               allow_direct: bool = False):
    """Draw and tag a tyre's outer circle in the wheel's centre plane (axis = axle direction)."""
    if position not in C.WHEEL_POSITIONS:
        raise DrawError(f"position must be one of {C.WHEEL_POSITIONS}")
    tagging._mm_text(width_mm)
    circle = _draw_circle(design, f"wheel {position}", center_mm, axis, radius_mm, placement, allow_direct)
    tagging.tag_wheel(circle, position, width_mm)
    return circle
