"""Exact number handling.

Fusion reports lengths as Python floats in centimetres. The exporter never does
floating-point arithmetic on them. Each float is turned into the shortest
decimal string that round-trips (``repr``), read as an exact ``Decimal``, and
shifted one decimal place to get millimetres. The JSON then carries that exact
decimal, and Lean reads it as an exact rational.
"""

from __future__ import annotations

import math
import re
from decimal import Context, Decimal
from fractions import Fraction

# Enough precision that no operation here ever rounds (floats have at most 17
# significant digits; we only shift the decimal point).
_CTX = Context(prec=60)

_MM_ATTR = re.compile(r"^[0-9]+(\.[0-9]+)?$")


class NumberError(ValueError):
    pass


def float_to_decimal(x: float) -> Decimal:
    """Exact decimal reading of ``repr(x)``. Rejects NaN and infinities."""
    if not isinstance(x, (int, float)) or isinstance(x, bool):
        raise NumberError(f"expected a number, got {x!r}")
    if isinstance(x, float) and not math.isfinite(x):
        raise NumberError(f"non-finite value {x!r}")
    return Decimal(repr(float(x)))


def cm_to_mm(x: float) -> Decimal:
    """Fusion internal length (cm, float) to exact millimetres."""
    return float_to_decimal(x).scaleb(1, _CTX)


def parse_mm(text: str) -> Decimal:
    """A length typed into an attribute, in millimetres: digits with an optional
    decimal part, e.g. ``25.4``. No sign, exponent, units or spaces."""
    if not isinstance(text, str) or not _MM_ATTR.match(text):
        raise NumberError(f"{text!r} is not a plain decimal number of millimetres (example: 25.4)")
    return Decimal(text)


def to_fraction(d: Decimal) -> Fraction:
    return Fraction(d)


def format_decimal(d: Decimal) -> str:
    """JSON number literal for ``d``, exact. Plain notation for ordinary
    magnitudes, scientific notation for extreme ones (so a float like 1e-300
    does not become a 300-digit literal)."""
    if not d.is_finite():
        raise NumberError(f"non-finite value {d}")
    d = d.normalize(_CTX)
    if d.is_zero():
        return "0"
    adjusted = d.adjusted()
    if -30 <= adjusted <= 30:
        text = format(d, "f")
    else:
        sign, digits, exponent = d.as_tuple()
        mant = "".join(str(x) for x in digits)
        text = ("-" if sign else "") + mant[0] + ("." + mant[1:] if len(mant) > 1 else "") \
            + "E" + str(adjusted)
    return text
