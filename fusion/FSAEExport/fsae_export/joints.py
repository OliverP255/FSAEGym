"""Where do tube ends land? Exporter-side diagnostics (Lean does not run these).

For every tube end that no other tube shares, find the nearest point on every
other tube's centreline. With d the distance:

* d <= MERGE_TOL (0.001 mm): the end is on that tube (a T-junction). Fine.
* d <= JOINT_NEAR_MISS (1 mm): error. Almost certainly meant to be on it.
* d <= the distance at which the two tubes touch ((od1 + od2) / 2): warning.
  The tubes touch, but the frame model will not count them as joined.
* otherwise, if the end is near nothing: warning, free end.

Distances to straight segments are computed exactly (Fractions); distances to
arcs use floats, which is far more precise than these thresholds need.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

from . import contract as C
from . import geometry as G
from .model import Design, Member, Segment


@dataclass
class EndReport:
    member: str
    end: str            # "start" or "end"
    node: str
    other: Optional[str]
    distance: Optional[float]   # mm, None for a free end
    kind: str           # "on", "near-miss", "offset", "free"


def _F(p) -> G.Vec:
    return (Fraction(p[0]), Fraction(p[1]), Fraction(p[2]))


def _line_dist2(p: G.Vec, a: G.Vec, b: G.Vec) -> Fraction:
    ab = G.sub(b, a)
    t = G.dot(G.sub(p, a), ab) / G.norm_sq(ab)
    t = min(Fraction(1), max(Fraction(0), t))
    q = G.add(a, G.smul(t, ab))
    return G.norm_sq(G.sub(p, q))


def _arc_dist(p: Tuple[float, float, float], a, v, b) -> float:
    """Distance from p to the arc a -> v -> b (floats)."""
    fa, fv, fb = (tuple(float(x) for x in q) for q in (a, v, b))
    c = tuple(float(x) for x in G.circumcentre(_F(a), _F(v), _F(b)))
    n = G.cross(G.sub(_F(v), _F(a)), G.sub(_F(b), _F(a)))
    n = tuple(float(x) for x in n)
    nn = math.sqrt(sum(x * x for x in n))
    n = tuple(x / nn for x in n)
    r = math.dist(fa, c)
    e1 = tuple((fa[i] - c[i]) / r for i in range(3))
    e2 = (n[1] * e1[2] - n[2] * e1[1], n[2] * e1[0] - n[0] * e1[2], n[0] * e1[1] - n[1] * e1[0])

    def angle(q):
        d = tuple(q[i] - c[i] for i in range(3))
        return math.atan2(sum(d[i] * e2[i] for i in range(3)), sum(d[i] * e1[i] for i in range(3))) % (2 * math.pi)

    sweep = angle(fb)
    d = tuple(p[i] - c[i] for i in range(3))
    h = sum(d[i] * n[i] for i in range(3))                     # height above the arc's plane
    q = tuple(p[i] - h * n[i] for i in range(3))               # projection into the plane
    rho = math.dist(q, c)
    if rho > 0 and angle(q) <= sweep:
        return math.hypot(h, rho - r)
    return min(math.dist(p, fa), math.dist(p, fb))


def _member_distance(d: Design, p_exact: G.Vec, m: Member) -> float:
    best = math.inf
    p = tuple(float(x) for x in p_exact)
    for s in m.segments:
        a, b = d.nodes[s.start].pos, d.nodes[s.stop].pos
        if s.kind == "line":
            dist = math.sqrt(_line_dist2(p_exact, _F(a), _F(b)))
            # Exactness matters at the "on the tube" threshold.
            if _line_dist2(p_exact, _F(a), _F(b)) <= C.MERGE_TOL * C.MERGE_TOL:
                return 0.0
        else:
            dist = _arc_dist(p, a, s.via, b)
            if dist <= float(C.MERGE_TOL):
                return 0.0
        best = min(best, dist)
    return best


def _bbox(d: Design, m: Member):
    """Axis-aligned box containing the whole centreline (an arc's whole circle, to be safe)."""
    lo = [math.inf] * 3
    hi = [-math.inf] * 3

    def grow(p, pad=0.0):
        for i in range(3):
            lo[i] = min(lo[i], float(p[i]) - pad)
            hi[i] = max(hi[i], float(p[i]) + pad)

    for s in m.segments:
        a, b = d.nodes[s.start].pos, d.nodes[s.stop].pos
        grow(a)
        grow(b)
        if s.kind == "arc":
            c = G.circumcentre(_F(a), _F(s.via), _F(b))
            grow(c, math.sqrt(float(G.norm_sq(G.sub(_F(a), c)))))
    return lo, hi


def joint_report(d: Design) -> List[EndReport]:
    """One entry per tube end that no other tube shares."""
    users: Dict[int, set] = {}
    for m in d.members:
        for s in m.segments:
            users.setdefault(s.start, set()).add(m.id)
            users.setdefault(s.stop, set()).add(m.id)
    boxes = {m.id: _bbox(d, m) for m in d.members}
    od = {m.id: float(m.od) for m in d.members}
    out: List[EndReport] = []
    for m in d.members:
        if not m.segments:
            continue
        for label, node in (("start", m.segments[0].start), ("end", m.segments[-1].stop)):
            if users.get(node, set()) - {m.id}:
                continue  # another tube shares this node
            p_exact = _F(d.nodes[node].pos)
            p = tuple(float(x) for x in p_exact)
            best: Optional[Tuple[float, str]] = None
            for other in d.members:
                if other.id == m.id:
                    continue
                reach = (od[m.id] + od[other.id]) / 2 + 1
                lo, hi = boxes[other.id]
                if any(p[i] < lo[i] - reach or p[i] > hi[i] + reach for i in range(3)):
                    continue
                dist = _member_distance(d, p_exact, other)
                touch = (od[m.id] + od[other.id]) / 2
                if dist <= touch and (best is None or dist < best[0]):
                    best = (dist, other.id)
            nid = d.nodes[node].id
            if best is None:
                out.append(EndReport(m.id, label, nid, None, None, "free"))
            elif best[0] == 0.0:
                out.append(EndReport(m.id, label, nid, best[1], 0.0, "on"))
            elif best[0] <= float(C.JOINT_NEAR_MISS):
                out.append(EndReport(m.id, label, nid, best[1], best[0], "near-miss"))
            else:
                out.append(EndReport(m.id, label, nid, best[1], best[0], "offset"))
    return out


def joint_problems(d: Design) -> Tuple[List[str], List[str]]:
    """(errors, warnings) as messages."""
    errors, warnings = [], []
    for r in joint_report(d):
        where = f'member "{r.member}" {r.end} (node {r.node})'
        if r.kind == "near-miss":
            errors.append(f'{where} is {r.distance:.4f} mm from the centreline of "{r.other}": move it onto the '
                          f'centreline (within {float(C.MERGE_TOL)} mm) or clear of it')
        elif r.kind == "offset":
            warnings.append(f'{where} touches "{r.other}" but is {r.distance:.4f} mm off its centreline, so the '
                            f'frame model will not count them as joined; move the end onto the centreline if '
                            f'they are meant to be welded there')
        elif r.kind == "free":
            warnings.append(f'{where} is a free end: it touches no other tube')
    return errors, warnings
