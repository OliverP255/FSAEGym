"""Python mirror of the Lean checker (`Chassis/StrictJson.lean`,
`Chassis/Parse.lean`, `Chassis/WellFormed.lean`).

The exporter runs this on its own output before writing, so a design that
leaves Fusion is one Lean will accept. Lean stays the authority; the test suite
checks that both give the same verdict on thousands of generated and corrupted
designs. Messages differ in wording; verdicts must not.

Usable as a command: ``python -m fsae_export.validate design.json``.
"""

from __future__ import annotations

import json
import sys
from decimal import Decimal
from fractions import Fraction
from typing import Any, List, Optional, Tuple

from . import contract as C
from . import geometry as G
from .model import Certificate, Design, DriverTemplate, Member, Node, Segment, Source, SteeringWheel, Wheel

MAX_BYTES = 5_000_000
MAX_DIGITS = 60
MAX_EXPONENT = 400
MAX_DEPTH = 64


class ShapeError(Exception):
    pass


# ---------------------------------------------------------------- strict scan


def _check_number(tok: str) -> Optional[str]:
    cut = len(tok)
    for i, c in enumerate(tok):
        if c in "eE":
            cut = i
            break
    mant, exp = tok[:cut], tok[cut:]
    if sum(c.isdigit() for c in mant) > MAX_DIGITS:
        return f"number {tok} has more than {MAX_DIGITS} digits"
    if exp:
        ed = "".join(c for c in exp[1:] if c.isdigit())
        if len(ed) > 3 or (int(ed) if ed else 0) > MAX_EXPONENT:
            return f"number {tok} has an exponent larger than {MAX_EXPONENT}"
    return None


def strict_scan(text: str) -> Optional[str]:
    """Port of Lean `StrictJson.scan`: duplicate keys, escaped keys, huge numbers."""
    if len(text.encode("utf-8")) > MAX_BYTES:
        return f"input is larger than {MAX_BYTES} bytes"
    stack: List[list] = []  # ["obj", keys:set, expect_key:bool] or ["arr"]
    i, n = 0, len(text)
    num_chars = set("0123456789-+.eE")
    while i < n:
        c = text[i]
        if c == '"':
            j = i + 1
            buf: List[str] = []
            esc = False
            closed = False
            while j < n:
                ch = text[j]
                if ch == '"':
                    closed = True
                    break
                if ch == "\\":
                    if j + 1 >= n:
                        break
                    esc = True
                    buf.append(ch)
                    buf.append(text[j + 1])
                    j += 2
                    continue
                buf.append(ch)
                j += 1
            if not closed:
                return None  # unterminated; the JSON parser reports it
            s = "".join(buf)
            if stack and stack[-1][0] == "obj" and stack[-1][2]:
                if esc:
                    return f"character {i}: object key \"{s}\" contains an escape sequence"
                if s in stack[-1][1]:
                    return f"character {i}: duplicate key \"{s}\" in the same object"
                stack[-1][1].add(s)
                stack[-1][2] = False
            i = j + 1
        elif c in "{[" and len(stack) >= MAX_DEPTH:
            return f"character {i}: objects and arrays are nested more than {MAX_DEPTH} deep"
        elif c == "{":
            stack.append(["obj", set(), True])
            i += 1
        elif c == "[":
            stack.append(["arr"])
            i += 1
        elif c in "}]":
            if stack:
                stack.pop()
            i += 1
        elif c == ",":
            if stack and stack[-1][0] == "obj":
                stack[-1][2] = True
            i += 1
        elif c == ":":
            if stack and stack[-1][0] == "obj":
                stack[-1][2] = False
            i += 1
        elif c == "-" or c.isdigit():
            j = i
            while j < n and text[j] in num_chars:
                j += 1
            msg = _check_number(text[i:j])
            if msg:
                return f"character {i}: {msg}"
            i = j
        else:
            i += 1
    return None


# ---------------------------------------------------------------- shape parse


def _reject_constant(name: str) -> Any:
    raise ShapeError(f"invalid JSON: {name} is not allowed")


def _loads(text: str) -> Any:
    return json.loads(text, parse_float=Decimal, parse_int=Decimal, parse_constant=_reject_constant)


def _fields(path: str, j: Any) -> dict:
    if not isinstance(j, dict):
        raise ShapeError(f"{path}: expected an object")
    return j


def _expect_keys(path: str, kvs: dict, required: List[str], optional: List[str] = ()) -> None:
    allowed = list(required) + list(optional)
    for k in sorted(kvs):
        if k not in allowed:
            raise ShapeError(f"{path}: unknown key \"{k}\"")
    for k in required:
        if k not in kvs:
            raise ShapeError(f"{path}: missing key \"{k}\"")


def _get_opt(path: str, kvs: dict, k: str) -> Any:
    if k not in kvs:
        return None
    if kvs[k] is None:
        raise ShapeError(f"{path}.{k}: null is not allowed; omit the key instead")
    return kvs[k]


def _str(path: str, j: Any) -> str:
    if not isinstance(j, str):
        raise ShapeError(f"{path}: expected a string")
    return j


def _num(path: str, j: Any) -> Decimal:
    if isinstance(j, bool) or not isinstance(j, Decimal):
        raise ShapeError(f"{path}: expected a number")
    return j


def _arr(path: str, j: Any) -> list:
    if not isinstance(j, list):
        raise ShapeError(f"{path}: expected an array")
    return j


def _enum(path: str, what: str, allowed, j: Any) -> str:
    s = _str(path, j)
    if s not in allowed:
        raise ShapeError(f"{path}: unknown {what} \"{s}\"")
    return s


def _point(path: str, j: Any):
    kvs = _fields(path, j)
    _expect_keys(path, kvs, ["x", "y", "z"])
    return (_num(path + ".x", kvs["x"]), _num(path + ".y", kvs["y"]), _num(path + ".z", kvs["z"]))


def parse_obj(j: Any) -> Design:
    """Port of Lean `parseDesignJson`. Raises ShapeError."""
    kvs = _fields("$", j)
    _expect_keys("$", kvs, ["format", "formatVersion", "units", "source", "vehicle", "nodes", "members"],
                 ["steeringWheel", "wheels", "certificates", "driverTemplate"])
    if _str("$.format", kvs["format"]) != C.FORMAT:
        raise ShapeError("$.format: wrong format name")
    if _num("$.formatVersion", kvs["formatVersion"]) != C.FORMAT_VERSION:
        raise ShapeError("$.formatVersion: unsupported version")
    u = _fields("$.units", kvs["units"])
    _expect_keys("$.units", u, ["length"])
    if _str("$.units.length", u["length"]) != "mm":
        raise ShapeError("$.units.length: must be \"mm\"")
    s = _fields("$.source", kvs["source"])
    _expect_keys("$.source", s, ["tool", "document", "exporter", "exportedAt"])
    source = Source(_str("$.source.tool", s["tool"]), _str("$.source.document", s["document"]),
                    _str("$.source.exporter", s["exporter"]), _str("$.source.exportedAt", s["exportedAt"]))
    v = _fields("$.vehicle", kvs["vehicle"])
    _expect_keys("$.vehicle", v, ["powertrain", "construction"])
    powertrain = _enum("$.vehicle.powertrain", "powertrain", C.POWERTRAINS, v["powertrain"])
    construction = _enum("$.vehicle.construction", "construction", C.CONSTRUCTIONS, v["construction"])

    nodes = []
    for i, nj in enumerate(_arr("$.nodes", kvs["nodes"])):
        p = f"$.nodes[{i}]"
        nk = _fields(p, nj)
        _expect_keys(p, nk, ["id", "x", "y", "z"])
        nodes.append(Node(_str(p + ".id", nk["id"]),
                          (_num(p + ".x", nk["x"]), _num(p + ".y", nk["y"]), _num(p + ".z", nk["z"]))))
    index = {}
    for i, n in enumerate(nodes):
        index.setdefault(n.id, i)

    def ref(path: str, j: Any) -> int:
        nid = _str(path, j)
        if nid not in index:
            raise ShapeError(f"{path}: unknown node \"{nid}\"")
        return index[nid]

    members = []
    for i, mj in enumerate(_arr("$.members", kvs["members"])):
        p = f"$.members[{i}]"
        mk = _fields(p, mj)
        _expect_keys(p, mk, ["id", "role", "material", "section", "segments"], ["sourceIds"])
        src = _get_opt(p, mk, "sourceIds")
        source_ids = [] if src is None else [_str(f"{p}.sourceIds[{k}]", x) for k, x in enumerate(_arr(p + ".sourceIds", src))]
        mid = _str(p + ".id", mk["id"])
        role = _enum(p + ".role", "role", C.ROLES, mk["role"])
        material = _enum(p + ".material", "material", C.MATERIALS, mk["material"])
        sec = _fields(p + ".section", mk["section"])
        _expect_keys(p + ".section", sec, ["shape", "od", "wall"])
        shape = _enum(p + ".section.shape", "shape", C.SHAPES, sec["shape"])
        od = _num(p + ".section.od", sec["od"])
        wall = _num(p + ".section.wall", sec["wall"])
        segs = []
        for k, sj in enumerate(_arr(p + ".segments", mk["segments"])):
            sp = f"{p}.segments[{k}]"
            sk = _fields(sp, sj)
            if "kind" not in sk:
                raise ShapeError(f"{sp}: missing key \"kind\"")
            kind = _str(sp + ".kind", sk["kind"])
            if kind == "line":
                _expect_keys(sp, sk, ["kind", "from", "to"])
                segs.append(Segment("line", ref(sp + ".from", sk["from"]), ref(sp + ".to", sk["to"])))
            elif kind == "arc":
                _expect_keys(sp, sk, ["kind", "from", "via", "to"])
                a = ref(sp + ".from", sk["from"])
                via = _point(sp + ".via", sk["via"])
                b = ref(sp + ".to", sk["to"])
                segs.append(Segment("arc", a, b, via))
            else:
                raise ShapeError(f"{sp}.kind: unknown segment kind \"{kind}\"")
        members.append(Member(mid, role, material, shape, od, wall, segs, source_ids))

    steering = None
    sj = _get_opt("$", kvs, "steeringWheel")
    if sj is not None:
        sk = _fields("$.steeringWheel", sj)
        _expect_keys("$.steeringWheel", sk, ["center", "normal", "outerRadius"])
        steering = SteeringWheel(_point("$.steeringWheel.center", sk["center"]),
                                 _point("$.steeringWheel.normal", sk["normal"]),
                                 _num("$.steeringWheel.outerRadius", sk["outerRadius"]))
    wheels = []
    wj = _get_opt("$", kvs, "wheels")
    if wj is not None:
        for i, w in enumerate(_arr("$.wheels", wj)):
            p = f"$.wheels[{i}]"
            wk = _fields(p, w)
            _expect_keys(p, wk, ["position", "center", "axis", "radius", "width"])
            wheels.append(Wheel(_enum(p + ".position", "wheel position", C.WHEEL_POSITIONS, wk["position"]),
                                _point(p + ".center", wk["center"]), _point(p + ".axis", wk["axis"]),
                                _num(p + ".radius", wk["radius"]), _num(p + ".width", wk["width"])))
    certs = []
    cj = _get_opt("$", kvs, "certificates")
    if cj is not None:
        for i, c in enumerate(_arr("$.certificates", cj)):
            p = f"$.certificates[{i}]"
            ck = _fields(p, c)
            _expect_keys(p, ck, ["rule", "quantity", "value", "unit", "source"], ["subject"])
            subj = _get_opt(p, ck, "subject")
            certs.append(Certificate(_str(p + ".rule", ck["rule"]), _str(p + ".quantity", ck["quantity"]),
                                     _num(p + ".value", ck["value"]),
                                     _enum(p + ".unit", "unit", C.CERT_UNITS, ck["unit"]),
                                     _str(p + ".source", ck["source"]),
                                     None if subj is None else _str(p + ".subject", subj)))
    template = None
    tj = _get_opt("$", kvs, "driverTemplate")
    if tj is not None:
        tk = _fields("$.driverTemplate", tj)
        _expect_keys("$.driverTemplate", tk, list(C.TEMPLATE_PARTS))
        template = DriverTemplate(*(_point(f"$.driverTemplate.{p}", tk[p]) for p in C.TEMPLATE_PARTS))
    return Design(source, powertrain, construction, nodes, members, steering, wheels, certs, template)


# ---------------------------------------------------------------- well-formedness


def _F(p) -> G.Vec:
    return (Fraction(p[0]), Fraction(p[1]), Fraction(p[2]))


def _in_bounds(p) -> bool:
    return all(-C.COORD <= Fraction(x) <= C.COORD for x in p)


def _pairs(xs: list) -> list:
    return list(zip(xs, xs[1:]))


def _dups(ids: List[str]) -> List[str]:
    seen, out = set(), []
    for s in ids:
        if ids.count(s) > 1 and s not in seen:
            seen.add(s)
            out.append(s)
    return out


def _seg_points(d: Design, s: Segment) -> Tuple[str, G.Vec, G.Vec, G.Vec]:
    def pos(i: int) -> G.Vec:
        return _F(d.nodes[i].pos) if 0 <= i < len(d.nodes) else G.ZERO
    a, b = pos(s.start), pos(s.stop)
    via = _F(s.via) if s.via is not None else a
    return s.kind, a, via, b


def member_problems(d: Design, i: int, m: Member) -> List[str]:
    """Port of Lean `memberDiag` (same conditions, same order)."""
    w = f"members[{i}] (\"{m.id}\")"
    out: List[str] = []
    n = len(d.nodes)
    if not m.segments:
        out.append(f"{w}: has no segments")
    for j, s in enumerate(m.segments):
        if not (0 <= s.start < n and 0 <= s.stop < n):
            out.append(f"{w}.segments[{j}]: refers to a node that does not exist")
    for j, (s1, s2) in enumerate(_pairs(m.segments)):
        if s1.stop != s2.start:
            out.append(f"{w}: segment {j} and segment {j + 1} are not joined end to start")
    seq = [m.segments[0].start] + [s.stop for s in m.segments] if m.segments else []
    if len(set(seq)) != len(seq):
        out.append(f"{w}: the centreline passes through a node more than once")
    for j, s in enumerate(m.segments):
        if s.kind == "arc":
            _, a, via, b = _seg_points(d, s)
            if not (_in_bounds(s.via) and G.arc_axis(a, via, b) != G.ZERO):
                out.append(f"{w}.segments[{j}]: arc points are collinear or out of range")
    for j, (s1, s2) in enumerate(_pairs(m.segments)):
        t1 = G.end_tangent(*_seg_points(d, s1))
        t2 = G.start_tangent(*_seg_points(d, s2))
        if not G.smooth(t1, t2, C.SMOOTH_INV_SIN):
            out.append(f"{w}: kink of about {G.kink_degrees(t1, t2):.4f} degrees between segments {j} and {j + 1}")
    od, wall = Fraction(m.od), Fraction(m.wall)
    if not (C.OD_MIN <= od <= C.OD_MAX and C.WALL_MIN <= wall <= C.WALL_MAX and 2 * wall < od):
        out.append(f"{w}.section: od {m.od} mm, wall {m.wall} mm out of range")
    return out


def diagnose(d: Design) -> List[str]:
    """Port of Lean `diagnose`: empty exactly when the design is well-formed."""
    out: List[str] = []
    for i, nd in enumerate(d.nodes):
        if not C.valid_id(nd.id):
            out.append(f"nodes[{i}]: invalid id \"{nd.id}\"")
    for i, nd in enumerate(d.nodes):
        if not _in_bounds(nd.pos):
            out.append(f"nodes[{i}] (\"{nd.id}\"): position out of range")
    ids = [nd.id for nd in d.nodes]
    if len(set(ids)) != len(ids):
        out.append(f"nodes: duplicate node ids {_dups(ids)}")
    # Same condition as Lean `Separated` on every pair. Pairs whose x-gap
    # already exceeds the tolerance are separated, so a sweep in x only has
    # to look at neighbours (exact Fractions throughout).
    tol2 = C.MERGE_TOL * C.MERGE_TOL
    pts = [_F(nd.pos) for nd in d.nodes]
    order = sorted(range(len(pts)), key=lambda i: pts[i][0])
    for a in range(len(order)):
        for b in range(a + 1, len(order)):
            i, j = order[a], order[b]
            dx = pts[j][0] - pts[i][0]
            if tol2 < dx * dx:
                break
            if not tol2 < G.norm_sq(G.sub(pts[i], pts[j])):
                i, j = min(i, j), max(i, j)
                out.append(f"nodes \"{d.nodes[i].id}\" and \"{d.nodes[j].id}\" are within {C.MERGE_TOL} mm")
    for i, m in enumerate(d.members):
        if not C.valid_id(m.id):
            out.append(f"members[{i}]: invalid id \"{m.id}\"")
    mids = [m.id for m in d.members]
    if len(set(mids)) != len(mids):
        out.append(f"members: duplicate member ids {_dups(mids)}")
    for i, m in enumerate(d.members):
        out.extend(member_problems(d, i, m))
    if d.steering_wheel is not None:
        s = d.steering_wheel
        r = Fraction(s.outer_radius)
        if not (_in_bounds(s.center) and _F(s.normal) != G.ZERO
                and C.STEERING_RADIUS_MIN <= r <= C.STEERING_RADIUS_MAX):
            out.append("steeringWheel: out of range")
    for i, w in enumerate(d.wheels):
        r, wd = Fraction(w.radius), Fraction(w.width)
        if not (_in_bounds(w.center) and _F(w.axis) != G.ZERO
                and C.WHEEL_RADIUS_MIN <= r <= C.WHEEL_RADIUS_MAX
                and C.WHEEL_WIDTH_MIN <= wd <= C.WHEEL_WIDTH_MAX):
            out.append(f"wheels[{i}] ({w.position}): out of range")
    positions = [w.position for w in d.wheels]
    if not (len(positions) == 0 or (len(set(positions)) == len(positions) and len(positions) == 4)):
        out.append(f"wheels: give no wheels or exactly one each of FL, FR, RL, RR (got {positions})")
    for i, c in enumerate(d.certificates):
        v = Fraction(c.value)
        if not (C.valid_rule_id(c.rule) and C.valid_id(c.quantity) and c.source != ""
                and (c.subject is None or C.valid_id(c.subject))
                and -C.CERT_VALUE <= v <= C.CERT_VALUE):
            out.append(f"certificates[{i}]: invalid")
    if d.driver_template is not None:
        t = d.driver_template
        if not (_in_bounds(t.hip) and _in_bounds(t.shoulder) and _in_bounds(t.head)):
            out.append("driverTemplate: out of range")
    return out


# ---------------------------------------------------------------- entry points


def validate_text(text: str) -> Tuple[Optional[Design], List[str]]:
    """Same pipeline as Lean `parseText`: scan, parse JSON, parse shape, diagnose."""
    msg = strict_scan(text)
    if msg:
        return None, [msg]
    try:
        j = _loads(text)
    except ShapeError as e:
        return None, [str(e)]
    except ValueError as e:
        return None, [f"invalid JSON: {e}"]
    try:
        d = parse_obj(j)
    except ShapeError as e:
        return None, [str(e)]
    problems = diagnose(d)
    return (None, problems) if problems else (d, [])


def main(argv: List[str]) -> int:
    """Exit 0 valid, 1 invalid, 2 usage. Joint checks (an exporter policy, not
    part of Lean's verdict) are printed too: a joint error, or any warning with
    --strict, also exits 1."""
    strict = "--strict" in argv
    args = [a for a in argv if a != "--strict"]
    if len(args) != 1:
        print("usage: python -m fsae_export.validate design.json [--strict]", file=sys.stderr)
        return 2
    with open(args[0], encoding="utf-8") as f:
        text = f.read()
    d, problems = validate_text(text)
    for p in problems:
        print(f"error: {p}", file=sys.stderr)
    if d is None:
        return 1
    from .joints import joint_problems
    joint_errors, warnings = joint_problems(d)
    for p in joint_errors:
        print(f"error: {p}", file=sys.stderr)
    for w in warnings:
        print(f"warning: {w}", file=sys.stderr)
    if joint_errors or (strict and warnings):
        return 1
    print(f"OK: {len(d.nodes)} nodes, {len(d.members)} members, {len(warnings)} warning(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
