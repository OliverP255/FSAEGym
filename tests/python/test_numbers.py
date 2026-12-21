"""Unit conversion and decimal formatting: centimetres from Fusion become exact millimetre
decimals, and malformed numbers are rejected."""

import math
import random
from decimal import Decimal
from fractions import Fraction

import pytest

from fsae_export.numbers import NumberError, cm_to_mm, format_decimal, parse_mm


@pytest.mark.parametrize("cm, mm", [
    (2.54, "25.4"), (112.0, "1120"), (0.1, "1"), (-0.0, "0"), (0.0, "0"), (-25.0, "-250"),
    (74.27500555802607, "742.7500555802607"), (1e-300, "1E-299"), (1.5e20, "1500000000000000000000"),
    (5e-324, "5E-323"), (1.7976931348623157e308, "1.7976931348623157E+309".replace("+", "")),
])
def test_cm_to_mm_known(cm, mm):
    assert format_decimal(cm_to_mm(cm)) == mm


@pytest.mark.parametrize("bad", [math.nan, math.inf, -math.inf, True, "1.0", None])
def test_cm_to_mm_rejects(bad):
    with pytest.raises(NumberError):
        cm_to_mm(bad)


def test_cm_to_mm_round_trips_random_floats():
    """mm/10 read back as a float is exactly Fusion's float, for any float."""
    rng = random.Random(1)
    for _ in range(20000):
        x = rng.choice([rng.uniform(-500, 500), rng.gauss(0, 1) * 10 ** rng.randint(-30, 30),
                        rng.randint(-100000, 100000) / 10 ** rng.randint(0, 6)])
        mm = cm_to_mm(x)
        assert float(mm / 10) == x
        text = format_decimal(mm)
        assert Decimal(text) == mm            # the literal is exact
        assert Fraction(text) == Fraction(mm)
        digits = sum(c.isdigit() for c in text.split("E")[0])
        assert digits <= 60                   # within Lean's StrictJson limit


@pytest.mark.parametrize("text", ["25.4", "0", "1", "001.50", "177.8"])
def test_parse_mm_ok(text):
    assert parse_mm(text) == Decimal(text)


@pytest.mark.parametrize("text", ["", " 25.4", "25.4 ", "25,4", "-1", "+1", "1e3", "25.4mm", ".5", "5.", "nan", "inf", "١٢"])
def test_parse_mm_rejects(text):
    with pytest.raises(NumberError):
        parse_mm(text)
