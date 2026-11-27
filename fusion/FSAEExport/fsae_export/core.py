"""Build a `Design` from tagged CAD entities. No Fusion imports here.

The Fusion adapter (`fusion_adapter.py`) reads the model and hands this module
plain records (`RawDesign`). Everything below is ordinary Python, so it is
tested without Fusion.

Pipeline:
1. Check the tags (attribute names and values) against the contract.
2. Convert every coordinate from Fusion centimetres to exact millimetres.
3. Merge tube endpoints that coincide (within `contract.MERGE_TOL`) into nodes,
   and reject endpoints that almost coincide (within `contract.NEAR_MISS`).
4. Assemble each member's curves into one ordered, unbranched chain.
5. Run the same well-formedness checks as Lean (`validate.diagnose`), then
   serialise, re-read the text, and check again.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from decimal import Decimal
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

from . import __version__
from . import contract as C
from . import geometry as G
from .joints import joint_problems
from .jsonout import dumps
from .model import Certificate, Design, DriverTemplate, Member, Node, Point, Segment, Source, SteeringWheel, Wheel
from .numbers import NumberError, cm_to_mm, float_to_decimal, parse_mm
from .validate import diagnose, validate_text


@dataclass
class RawPoint:
    """A point (or direction) as Fusion reports it: floats, centimetres."""
    x: float
    y: float
    z: float


@dataclass
class RawEntity:
    """One tagged Fusion entity."""
    token: str                  # Fusion entityToken
    kind: str                   # "line", "arc", "circle", or another type name
    where: str                  # human description for messages
    attrs: Dict[str, str]       # the entity's attributes in group "fsae"
    in_root: bool = True        # sketch lives in the root component
    start: Optional[RawPoint] = None
    end: Optional[RawPoint] = None
    via: Optional[RawPoint] = None      # arcs: any point strictly inside the arc
    center: Optional[RawPoint] = None   # circles
    normal: Optional[RawPoint] = None   # circles: plane normal (unitless)
    radius: Optional[float] = None      # circles: cm


@dataclass
class RawDesign:
    document: str
    design_attrs: Dict[str, str]
    entities: List[RawEntity]
    orphans: List[str] = field(default_factory=list)   # attributes whose entity was deleted


class ExportError(Exception):
    def __init__(self, problems: Sequence[str]):
        self.problems = list(problems)
        super().__init__("\n".join(self.problems))


TOOL = "Autodesk Fusion"
EXPORTER = f"fsae_export {__version__}"


def _mm(p: RawPoint) -> Point:
    return (cm_to_mm(p.x), cm_to_mm(p.y), cm_to_mm(p.z))


def _unitless(p: RawPoint) -> Point:
    return (float_to_decimal(p.x), float_to_decimal(p.y), float_to_decimal(p.z))


def _F(p: Point) -> G.Vec:
    return (Fraction(p[0]), Fraction(p[1]), Fraction(p[2]))


def _quote(s: str) -> str:
    return '"' + s + '"'


# ------------------------------------------------------------------ tag checks


@dataclass
class _MemberCurve:
    ent: RawEntity
    member: str
    start: Point
    end: Point
    via: Optional[Point]


def _check_design_attrs(attrs: Dict[str, str], problems: List[str]) -> Tuple[str, str]:
    for name in sorted(attrs):
        if name not in C.DESIGN_ATTRS:
            problems.append(f"design attribute fsae.{name} is not part of the contract "
                            f"(allowed: {', '.join(C.DESIGN_ATTRS)})")
    powertrain = attrs.get("powertrain")
    if powertrain is None:
        problems.append("set attribute fsae.powertrain on the design to IC or EV")
        powertrain = "IC"
    elif powertrain not in C.POWERTRAINS:
        problems.append(f"design attribute fsae.powertrain is {_quote(powertrain)}; use IC or EV")
    construction = attrs.get("construction", "tubeFrame")
    if construction not in C.CONSTRUCTIONS:
        problems.append(f"design attribute fsae.construction is {_quote(construction)}; "
                        f"only tubeFrame is supported in format version {C.FORMAT_VERSION}")
    return powertrain, construction


def _check_member_entity(e: RawEntity, problems: List[str]) -> Optional[_MemberCurve]:
    ok = True
    if e.kind not in ("line", "arc"):
        problems.append(f"{e.where}: tagged fsae.member but it is a {e.kind}; tag the tube "
                        f"centreline sketch lines and arcs")
        return None
    if not e.in_root:
        problems.append(f"{e.where}: tube centrelines must be sketched in the root component")
        ok = False
    for name in sorted(e.attrs):
        if name not in C.MEMBER_ATTRS:
            problems.append(f"{e.where}: attribute fsae.{name} is not allowed on a tube "
                            f"(allowed: {', '.join(C.MEMBER_ATTRS)})")
            ok = False
    for name in C.MEMBER_ATTRS:
        if name not in e.attrs:
            problems.append(f"{e.where}: missing attribute fsae.{name}")
            ok = False
    if not ok:
        return None
    a = e.attrs
    if not C.valid_id(a["member"]):
        problems.append(f"{e.where}: member id {_quote(a['member'])} must be 1-64 characters "
                        f"from A-Z a-z 0-9 _ - .")
        ok = False
    for name, allowed in (("role", C.ROLES), ("material", C.MATERIALS), ("shape", C.SHAPES)):
        if a[name] not in allowed:
            problems.append(f"{e.where}: fsae.{name} is {_quote(a[name])}; "
                            f"expected one of {', '.join(allowed)}")
            ok = False
    for name in ("od", "wall"):
        try:
            parse_mm(a[name])
        except NumberError as err:
            problems.append(f"{e.where}: fsae.{name}: {err}")
            ok = False
    try:
        start, end = _mm(e.start), _mm(e.end)
        via = _mm(e.via) if e.kind == "arc" else None
    except (NumberError, AttributeError, TypeError) as err:
        problems.append(f"{e.where}: unreadable geometry ({err})")
        return None
    return _MemberCurve(e, a["member"], start, end, via) if ok else None


def _check_ref_entity(e: RawEntity, problems: List[str]):
    ref = e.attrs.get("ref")
    if ref not in C.REF_ATTRS:
        problems.append(f"{e.where}: fsae.ref is {_quote(str(ref))}; expected one of "
                        f"{', '.join(C.REF_ATTRS)}")
        return None
    allowed = C.REF_ATTRS[ref]
    ok = True
    for name in sorted(e.attrs):
        if name not in allowed:
            problems.append(f"{e.where}: attribute fsae.{name} is not allowed on a {ref} "
                            f"(allowed: {', '.join(allowed)})")
            ok = False
    for name in allowed:
        if name not in e.attrs:
            problems.append(f"{e.where}: missing attribute fsae.{name}")
            ok = False
    if e.kind != "circle":
        problems.append(f"{e.where}: fsae.ref={ref} must be on a sketch circle (got a {e.kind})")
        return None
    if not e.in_root:
        problems.append(f"{e.where}: reference circles must be sketched in the root component")
        ok = False
    if not ok:
        return None
    try:
        center, normal, radius = _mm(e.center), _unitless(e.normal), cm_to_mm(e.radius)
    except (NumberError, AttributeError, TypeError) as err:
        problems.append(f"{e.where}: unreadable geometry ({err})")
        return None
    if ref == "steeringWheel":
        return SteeringWheel(center, normal, radius)
    if ref == "driverTemplate":
        return _template_circle(e, center, normal, radius, problems)
    pos = e.attrs["wheel"]
    if pos not in C.WHEEL_POSITIONS:
        problems.append(f"{e.where}: fsae.wheel is {_quote(pos)}; expected one of "
                        f"{', '.join(C.WHEEL_POSITIONS)}")
        return None
    try:
        width = parse_mm(e.attrs["width"])
    except NumberError as err:
        problems.append(f"{e.where}: fsae.width: {err}")
        return None
    return Wheel(pos, center, normal, radius, width)


@dataclass
class _TemplateCircle:
    part: str
    center: Point
    where: str


# Lateral (y) normals: the template is drawn in a side-view plane. Exporter-only.
TEMPLATE_NORMAL_TOL = Fraction(1, 10 ** 9)


def _template_circle(e: RawEntity, center: Point, normal: Point, radius, problems: List[str]):
    part = e.attrs["part"]
    if part not in C.TEMPLATE_PARTS:
        problems.append(f"{e.where}: fsae.part is {_quote(part)}; expected one of {', '.join(C.TEMPLATE_PARTS)}")
        return None
    want = C.TEMPLATE_RADII[part]
    if abs(Fraction(radius) - want) > C.MERGE_TOL:
        problems.append(f"{e.where}: the driver template's {part} circle must have radius {want} mm "
                        f"(F.5.6.5: diameter {2 * want} mm); got {radius} mm")
        return None
    nx, ny, nz = (Fraction(x) for x in normal)
    if ny == 0 or abs(nx) > TEMPLATE_NORMAL_TOL * abs(ny) or abs(nz) > TEMPLATE_NORMAL_TOL * abs(ny):
        problems.append(f"{e.where}: the driver template's {part} circle must be drawn in a side-view plane "
                        f"(normal along y); got normal {tuple(normal)}")
        return None
    return _TemplateCircle(part, center, e.where)


def _template(circles: List["_TemplateCircle"], problems: List[str]) -> Optional[DriverTemplate]:
    """None, or exactly one circle of each part, all in one side-view plane."""
    if not circles:
        return None
    parts = [c.part for c in circles]
    bad = False
    for p in C.TEMPLATE_PARTS:
        if parts.count(p) != 1:
            problems.append(f"driver template: {parts.count(p)} circles are tagged fsae.part={p}; "
                            f"tag exactly one (or no template circles at all)")
            bad = True
    if bad:
        return None
    by = {c.part: c for c in circles}
    ys = [Fraction(by[p].center[1]) for p in C.TEMPLATE_PARTS]
    if max(ys) - min(ys) > C.MERGE_TOL:
        problems.append(f"driver template: its circles must share one side-view plane (centre y "
                        f"{', '.join(str(by[p].center[1]) for p in C.TEMPLATE_PARTS)} mm)")
        return None
    return DriverTemplate(*(by[p].center for p in C.TEMPLATE_PARTS))


# ------------------------------------------------------------------ nodes


class _UnionFind:
    def __init__(self, n: int):
        self.parent = list(range(n))

    def find(self, i: int) -> int:
        while self.parent[i] != i:
            self.parent[i] = self.parent[self.parent[i]]
            i = self.parent[i]
        return i

    def union(self, i: int, j: int) -> None:
        ri, rj = self.find(i), self.find(j)
        if ri != rj:
            self.parent[max(ri, rj)] = min(ri, rj)


def _close_pairs(points: List[G.Vec], limit: Fraction) -> List[Tuple[int, int, Fraction]]:
    """All pairs (i, j, dist²) with dist ≤ limit, exactly. A sweep on x with a
    float pre-filter keeps this near-linear; the float window is widened so it
    can only admit extra candidates, never drop one."""
    order = sorted(range(len(points)), key=lambda i: points[i][0])
    xs = [float(points[i][0]) for i in order]
    window = float(limit) * (1 + 1e-9) + 1e-9
    lim2 = limit * limit
    out = []
    for a in range(len(order)):
        b = a + 1
        while b < len(order) and xs[b] - xs[a] <= window:
            i, j = order[a], order[b]
            d2 = G.norm_sq(G.sub(points[i], points[j]))
            if d2 <= lim2:
                out.append((min(i, j), max(i, j), d2))
            b += 1
    return out


def _make_nodes(curves: List[_MemberCurve], problems: List[str]):
    """Merge coincident endpoints. Returns (nodes, endpoint index -> node index)."""
    pts_dec: List[Point] = []
    owners: List[str] = []
    for c in curves:
        for label, p in (("start", c.start), ("end", c.end)):
            pts_dec.append(p)
            owners.append(f"{c.ent.where} ({label})")
    pts = [_F(p) for p in pts_dec]
    tol2 = C.MERGE_TOL * C.MERGE_TOL
    pairs = _close_pairs(pts, C.NEAR_MISS)
    uf = _UnionFind(len(pts))
    for i, j, d2 in pairs:
        if d2 <= tol2:
            uf.union(i, j)
    clusters: Dict[int, List[int]] = {}
    for i in range(len(pts)):
        clusters.setdefault(uf.find(i), []).append(i)
    # Single-linkage chains can stretch a cluster; refuse if they do.
    for members_ in clusters.values():
        for a in range(len(members_)):
            for b in range(a + 1, len(members_)):
                i, j = members_[a], members_[b]
                if G.norm_sq(G.sub(pts[i], pts[j])) > tol2:
                    problems.append(f"{owners[i]} and {owners[j]} are joined through a chain of nearly "
                                    f"coincident points but are more than {C.MERGE_TOL} mm apart; "
                                    f"make the shared points exactly coincident")
    for i, j, d2 in pairs:
        if tol2 < d2 and uf.find(i) != uf.find(j):
            dist = float(d2) ** 0.5
            problems.append(f"{owners[i]} and {owners[j]} are {dist:.4f} mm apart: close enough to be "
                            f"meant as one joint but not coincident; snap them together or move "
                            f"them more than {C.NEAR_MISS} mm apart")
    reps = []
    for root, idxs in clusters.items():
        best = min(idxs, key=lambda i: pts[i])
        reps.append((pts[best], pts_dec[best], root))
    reps.sort(key=lambda r: r[0])
    node_of_root = {root: k for k, (_, _, root) in enumerate(reps)}
    nodes = [Node(f"N{k + 1}", dec) for k, (_, dec, _) in enumerate(reps)]
    endpoint_node = [node_of_root[uf.find(i)] for i in range(len(pts))]
    return nodes, endpoint_node


# ------------------------------------------------------------------ members


def _chain(member_id: str, segs: List[Tuple[Segment, str]], nodes: List[Node],
           problems: List[str]) -> Optional[List[Tuple[Segment, str]]]:
    """Order and orient a member's segments into one open chain, starting at
    the end node with the lower index."""
    where = f"member {_quote(member_id)}"
    for s, token in segs:
        if s.start == s.stop:
            problems.append(f"{where}: a curve starts and ends at node {nodes[s.start].id} "
                            f"(zero length or closed); each curve must join two distinct points")
            return None
    incident: Dict[int, List[int]] = {}
    for k, (s, _) in enumerate(segs):
        incident.setdefault(s.start, []).append(k)
        incident.setdefault(s.stop, []).append(k)
    branch = sorted(n for n, ks in incident.items() if len(ks) > 2)
    if branch:
        problems.append(f"{where}: branches at node(s) {', '.join(nodes[n].id for n in branch)} "
                        f"(three or more of its curves meet there); a member must be one "
                        f"unbranched tube")
        return None
    ends = sorted(n for n, ks in incident.items() if len(ks) == 1)
    if not ends:
        problems.append(f"{where}: forms a closed loop; split it into separate members at a joint")
        return None
    current = ends[0]
    used = set()
    out: List[Tuple[Segment, str]] = []
    while True:
        nxt = [k for k in incident[current] if k not in used]
        if not nxt:
            break
        k = nxt[0]
        used.add(k)
        s, token = segs[k]
        if s.start != current:
            s = Segment(s.kind, s.stop, s.start, s.via)
        out.append((s, token))
        current = s.stop
    if len(out) != len(segs):
        problems.append(f"{where}: is made of {len(segs) - len(out) + 1} or more separate pieces "
                        f"that do not connect; give each piece its own member id")
        return None
    return out


# ------------------------------------------------------------------ certificates


def _certificates(certs: Optional[Sequence[dict]], problems: List[str]) -> List[Certificate]:
    out: List[Certificate] = []
    for i, c in enumerate(certs or []):
        where = f"certificates[{i}]"
        if not isinstance(c, dict):
            problems.append(f"{where}: expected an object")
            continue
        allowed = ("rule", "quantity", "value", "unit", "source", "subject")
        extra = sorted(set(c) - set(allowed))
        missing = [k for k in allowed[:5] if k not in c]
        if extra or missing:
            problems.append(f"{where}: unknown keys {extra}, missing keys {missing}")
            continue
        value = c["value"]
        if isinstance(value, bool) or not isinstance(value, (int, float, Decimal, str)):
            problems.append(f"{where}.value: expected a number")
            continue
        try:
            dec = Decimal(str(value)) if not isinstance(value, float) else float_to_decimal(value)
            if not dec.is_finite():
                raise NumberError("non-finite")
        except Exception:
            problems.append(f"{where}.value: {value!r} is not a number")
            continue
        strs = {k: c[k] for k in ("rule", "quantity", "unit", "source")}
        if any(not isinstance(v, str) for v in strs.values()) or (
                "subject" in c and not isinstance(c["subject"], str)):
            problems.append(f"{where}: rule, quantity, unit, source and subject must be strings")
            continue
        if c["unit"] not in C.CERT_UNITS:
            problems.append(f"{where}.unit: {c['unit']!r} is not one of {', '.join(C.CERT_UNITS)}")
            continue
        out.append(Certificate(c["rule"], c["quantity"], dec, c["unit"], c["source"], c.get("subject")))
    return out


# ------------------------------------------------------------------ entry point


def build_design(raw: RawDesign, certificates: Optional[Sequence[dict]] = None,
                 exported_at: str = "") -> Tuple[Design, List[str]]:
    """Returns (design, warnings). Raises ExportError listing every problem found."""
    problems: List[str] = []
    warnings = [f"ignored attribute on a deleted entity: {o}" for o in raw.orphans]
    powertrain, construction = _check_design_attrs(raw.design_attrs, problems)

    curves: List[_MemberCurve] = []
    steering: List[SteeringWheel] = []
    wheels: List[Wheel] = []
    template_circles: List[_TemplateCircle] = []
    for e in sorted(raw.entities, key=lambda e: e.token):
        has_member, has_ref = "member" in e.attrs, "ref" in e.attrs
        if has_member and has_ref:
            problems.append(f"{e.where}: has both fsae.member and fsae.ref; use one")
        elif has_member:
            mc = _check_member_entity(e, problems)
            if mc is not None:
                curves.append(mc)
        elif has_ref:
            r = _check_ref_entity(e, problems)
            if isinstance(r, SteeringWheel):
                steering.append(r)
            elif isinstance(r, Wheel):
                wheels.append(r)
            elif isinstance(r, _TemplateCircle):
                template_circles.append(r)
        else:
            problems.append(f"{e.where}: has fsae attributes {sorted(e.attrs)} but neither "
                            f"fsae.member nor fsae.ref")
    if len(steering) > 1:
        problems.append(f"{len(steering)} circles are tagged fsae.ref=steeringWheel; tag exactly one")
    template = _template(template_circles, problems)
    positions = [w.position for w in wheels]
    for p in C.WHEEL_POSITIONS:
        if positions.count(p) > 1:
            problems.append(f"{positions.count(p)} circles are tagged fsae.wheel={p}; tag exactly one")
    if wheels and sorted(set(positions)) != sorted(C.WHEEL_POSITIONS):
        missing = [p for p in C.WHEEL_POSITIONS if p not in positions]
        if missing:
            problems.append(f"wheels: tag all four wheels or none (missing {', '.join(missing)})")

    # Member-level attributes must agree across a member's curves.
    by_member: Dict[str, List[_MemberCurve]] = {}
    for c in curves:
        by_member.setdefault(c.member, []).append(c)
    for mid, cs in sorted(by_member.items()):
        first = cs[0].ent.attrs
        for c in cs[1:]:
            for name in ("role", "material", "shape"):
                if c.ent.attrs[name] != first[name]:
                    problems.append(f"member {_quote(mid)}: fsae.{name} differs between its curves "
                                    f"({_quote(first[name])} vs {_quote(c.ent.attrs[name])})")
            for name in ("od", "wall"):
                if parse_mm(c.ent.attrs[name]) != parse_mm(first[name]):
                    problems.append(f"member {_quote(mid)}: fsae.{name} differs between its curves "
                                    f"({first[name]} vs {c.ent.attrs[name]})")
    if not curves and not problems:
        problems.append("no tube centrelines are tagged (fsae.member); nothing to export")
    if problems:
        raise ExportError(problems)

    nodes, endpoint_node = _make_nodes(curves, problems)
    if problems:
        raise ExportError(problems)

    seg_by_member: Dict[str, List[Tuple[Segment, str]]] = {}
    for k, c in enumerate(curves):
        s = Segment(c.ent.kind, endpoint_node[2 * k], endpoint_node[2 * k + 1], c.via)
        seg_by_member.setdefault(c.member, []).append((s, c.ent.token))
    members: List[Member] = []
    for mid in sorted(seg_by_member):
        chain = _chain(mid, seg_by_member[mid], nodes, problems)
        if chain is None:
            continue
        a = by_member[mid][0].ent.attrs
        members.append(Member(mid, a["role"], a["material"], a["shape"], parse_mm(a["od"]),
                              parse_mm(a["wall"]), [s for s, _ in chain], [t for _, t in chain]))
    certs = _certificates(certificates, problems)
    if problems:
        raise ExportError(problems)

    order = {p: i for i, p in enumerate(C.WHEEL_POSITIONS)}
    design = Design(
        source=Source(TOOL, raw.document, EXPORTER, exported_at),
        powertrain=powertrain,
        construction=construction,
        nodes=nodes,
        members=members,
        steering_wheel=steering[0] if steering else None,
        wheels=sorted(wheels, key=lambda w: order[w.position]),
        certificates=certs,
        driver_template=template,
    )
    problems = diagnose(design)
    if problems:
        raise ExportError(problems)
    joint_errors, joint_warnings = joint_problems(design)
    if joint_errors:
        raise ExportError(joint_errors)
    return design, warnings + joint_warnings


def export_text(raw: RawDesign, certificates: Optional[Sequence[dict]] = None,
                exported_at: str = "", strict: bool = False) -> Tuple[str, List[str]]:
    """design.json text, re-read and re-checked before it is returned.
    With strict=True, warnings are errors too."""
    design, warnings = build_design(raw, certificates, exported_at)
    if strict and warnings:
        raise ExportError(["strict mode: warnings are errors"] + warnings)
    text = dumps(design)
    _, problems = validate_text(text)
    if problems:  # would mean the serialiser and the checker disagree: a bug
        raise ExportError(["internal error: exported text failed re-validation"] + problems)
    return text, warnings


@dataclass
class CheckReport:
    """Result of a dry run: everything `export_text` checks, nothing written."""
    ok: bool
    problems: List[str]
    warnings: List[str]
    summary: str

    def text(self) -> str:
        lines = [self.summary] + [f"error: {p}" for p in self.problems] + [f"warning: {w}" for w in self.warnings]
        return "\n".join(lines)


def check_raw(raw: RawDesign, certificates: Optional[Sequence[dict]] = None,
              strict: bool = False) -> CheckReport:
    """Dry run. Never raises for design problems; `ok` is what export would do."""
    try:
        text, warnings = export_text(raw, certificates, exported_at="", strict=False)
    except ExportError as e:
        return CheckReport(False, e.problems, [], f"FAIL: {len(e.problems)} problem(s); export would stop")
    design, _ = validate_text(text)
    arcs = sum(1 for m in design.members for s in m.segments if s.kind == "arc")
    summary = (f"{len(design.nodes)} nodes, {len(design.members)} members ({arcs} arcs), "
               f"{len(design.wheels)} wheels, steering wheel: {'yes' if design.steering_wheel else 'no'}, "
               f"{len(warnings)} warning(s)")
    if strict and warnings:
        return CheckReport(False, [], warnings, "FAIL (strict): " + summary)
    return CheckReport(True, [], warnings, "OK: " + summary)
