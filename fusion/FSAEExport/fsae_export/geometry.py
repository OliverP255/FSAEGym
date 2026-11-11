"""Exact vector geometry over Fractions.

Mirrors ``Chassis/Vec3.lean`` and the tangent definitions in
``Chassis/WellFormed.lean`` formula for formula, so the exporter's checks and
Lean's checks give the same answer on the same numbers.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Tuple

Vec = Tuple[Fraction, Fraction, Fraction]

ZERO: Vec = (Fraction(0), Fraction(0), Fraction(0))


def add(a: Vec, b: Vec) -> Vec:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def sub(a: Vec, b: Vec) -> Vec:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def smul(k: Fraction, a: Vec) -> Vec:
    return (k * a[0], k * a[1], k * a[2])


def dot(a: Vec, b: Vec) -> Fraction:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a: Vec, b: Vec) -> Vec:
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def norm_sq(a: Vec) -> Fraction:
    return dot(a, a)


def circumcentre(a: Vec, b: Vec, c: Vec) -> Vec:
    """Same formula as Lean `circumcentre`; returns `a` when collinear (Lean's 1/0 = 0)."""
    u = sub(b, a)
    v = sub(c, a)
    w = cross(u, v)
    den = 2 * norm_sq(w)
    k = Fraction(0) if den == 0 else 1 / den
    return add(a, smul(k, add(smul(norm_sq(u), cross(v, w)), smul(norm_sq(v), cross(w, u)))))


def arc_axis(a: Vec, v: Vec, b: Vec) -> Vec:
    return cross(sub(v, a), sub(b, a))


def start_tangent(kind: str, a: Vec, via: Vec, b: Vec) -> Vec:
    if kind == "line":
        return sub(b, a)
    return cross(arc_axis(a, via, b), sub(a, circumcentre(a, via, b)))


def end_tangent(kind: str, a: Vec, via: Vec, b: Vec) -> Vec:
    if kind == "line":
        return sub(b, a)
    return cross(arc_axis(a, via, b), sub(b, circumcentre(a, via, b)))


def smooth(t1: Vec, t2: Vec, inv_sin: Fraction) -> bool:
    """Lean `Smooth`: same direction, kink sine at most 1/inv_sin."""
    return dot(t1, t2) > 0 and norm_sq(cross(t1, t2)) * (inv_sin * inv_sin) <= norm_sq(t1) * norm_sq(t2)


def kink_degrees(t1: Vec, t2: Vec) -> float:
    import math
    c = math.sqrt(float(norm_sq(cross(t1, t2))))
    return math.degrees(math.atan2(c, float(dot(t1, t2))))
