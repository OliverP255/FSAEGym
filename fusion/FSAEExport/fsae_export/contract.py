"""The tagging contract between the Fusion model and the exporter.

The AI agent (or a person) marks up the Fusion model with attributes in the
attribute group ``fsae``. Everything the exporter knows about the chassis comes
from these attributes plus the geometry of the tagged entities.

The constants here must match the Lean side (``Chassis/Design.lean`` and
``Chassis/WellFormed.lean``); ``tests/python/test_contract_sync.py`` checks that.
"""

from __future__ import annotations

from fractions import Fraction

GROUP = "fsae"
FORMAT = "fsae-chassis-design"
FORMAT_VERSION = 1

# Attribute names allowed on each kind of tagged entity.
MEMBER_ATTRS = ("member", "role", "material", "shape", "od", "wall")
REF_ATTRS = {
    "steeringWheel": ("ref",),
    "wheel": ("ref", "wheel", "width"),
    "driverTemplate": ("ref", "part"),
}
DESIGN_ATTRS = ("powertrain", "construction")

ROLES = (
    "frontBulkhead", "frontBulkheadSupport", "frontBulkheadDiagonal",
    "frontHoop", "frontHoopBrace",
    "sideImpactUpper", "sideImpactLower", "sideImpactDiagonal",
    "mainHoop", "mainHoopBrace", "mainHoopBraceSupport",
    "headRestraintProtection",
    "shoulderHarnessBar", "shoulderHarnessBarBrace",
    "harnessAttachment", "seatProtection",
    "componentProtection", "structural", "nonStructural",
)
MATERIALS = ("steel", "aluminum")
SHAPES = ("round", "square")
WHEEL_POSITIONS = ("FL", "FR", "RL", "RR")
POWERTRAINS = ("IC", "EV")
CONSTRUCTIONS = ("tubeFrame",)
CERT_UNITS = ("mm", "deg", "N", "kN", "g", "J", "kg", "MPa", "GPa", "s", "%")

# The F.5.6.5 driver template: circle radii (mm) and centre distances (mm).
# Mirror of `Chassis.Rules.Template`.
TEMPLATE_PARTS = ("hip", "shoulder", "head")
TEMPLATE_RADII = {"hip": Fraction(100), "shoulder": Fraction(100), "head": Fraction(150)}
TEMPLATE_HIP_TO_SHOULDER = Fraction(490)
TEMPLATE_SHOULDER_TO_HEAD = Fraction(280)

# Plausibility limits (mm). Mirror of `Chassis.Limits`.
COORD = Fraction(10000)
MERGE_TOL = Fraction(1, 1000)
OD_MIN, OD_MAX = Fraction(5), Fraction(150)
WALL_MIN, WALL_MAX = Fraction(3, 10), Fraction(25)
WHEEL_RADIUS_MIN, WHEEL_RADIUS_MAX = Fraction(100), Fraction(600)
WHEEL_WIDTH_MIN, WHEEL_WIDTH_MAX = Fraction(50), Fraction(600)
STEERING_RADIUS_MIN, STEERING_RADIUS_MAX = Fraction(50), Fraction(300)
CERT_VALUE = Fraction(1000000000)
SMOOTH_INV_SIN = Fraction(1000)

# Exporter-only: endpoints of different tubes closer than this but farther
# apart than MERGE_TOL are almost certainly a modelling mistake.
NEAR_MISS = Fraction(1, 2)

# Exporter-only: a tube end this close to another tube's centreline, but not
# on it (within MERGE_TOL), is an error. Farther, but close enough for the
# tubes to touch, it is a warning (an offset joint the checker won't count).
JOINT_NEAR_MISS = Fraction(1)

# ---------------------------------------------------------------- tube sizes

# F.3.4.1 minimums for steel tube: (moment of inertia mm^4, area mm^2, OD mm, wall mm).
SIZE_MINIMUMS = {
    "A": (11320, 173, Fraction(25), Fraction(2)),
    "B": (8509, 114, Fraction(25), Fraction(6, 5)),
    "C": (6695, 91, Fraction(25), Fraction(6, 5)),
    "D": (18015, 126, Fraction(35), Fraction(6, 5)),
}

# Round steel tubes used for `size="A".."D"` (OD, wall in mm, as attribute text).
# Not the rulebook's "example sizes" column: two of those fail the table
# (25.4 x 1.6 has I = 8508.8 < 8509 for B; 1.375 in = 34.925 mm < 35 mm OD for D).
SIZE_PRESETS = {"A": ("25.4", "2.4"), "B": ("25.4", "1.65"), "C": ("25.4", "1.25"), "D": ("35", "1.2")}

# F.3.2.1: the table row each role falls under (mirror of Lean `Role.f321Row`).
ROLE_F321_ROW = {
    "frontBulkhead": "a", "frontBulkheadSupport": "b", "frontBulkheadDiagonal": "b",
    "frontHoop": "c", "frontHoopBrace": "d",
    "sideImpactUpper": "e", "sideImpactLower": "e", "sideImpactDiagonal": "e",
    "mainHoop": "g", "mainHoopBrace": "h", "headRestraintProtection": "h",
    "mainHoopBraceSupport": "i", "harnessAttachment": "j", "shoulderHarnessBar": "k",
    "shoulderHarnessBarBrace": "l", "seatProtection": "e", "componentProtection": "n",
    "structural": "o", "nonStructural": None,
}
# F.3.2.1 rows: required steel size, and whether aluminium is permitted.
F321 = {
    "a": ("B", True), "b": ("C", True), "c": ("A", True), "d": ("B", True), "e": ("B", True),
    "f": ("D", True), "g": ("A", False), "h": ("B", False), "i": ("C", True), "j": ("B", True),
    "k": ("A", False), "l": ("C", True), "m": ("B", True), "n": ("C", True), "o": ("C", True),
}


class SizeError(ValueError):
    pass


def section_for(role: str, material: str, shape: str, size, od_mm, wall_mm, bent: bool = False):
    """(od, wall) attribute strings for a tube.

    Give either `od_mm` and `wall_mm` explicitly (then `size` must be None),
    or `size` = "A".."D", or `size=None` / "auto" to take the size F.3.2.1
    requires for `role` ("f", size D, for a bent upper side impact member).
    Presets are round steel only.
    """
    if od_mm is not None or wall_mm is not None:
        if od_mm is None or wall_mm is None:
            raise SizeError("give both od_mm and wall_mm, or neither")
        if size not in (None, "auto"):
            raise SizeError("give size or od_mm/wall_mm, not both")
        return _mm_text(od_mm), _mm_text(wall_mm)
    if material != "steel" or shape != "round":
        raise SizeError(f"size presets are for round steel tube; for {shape} {material} give od_mm "
                        f"and wall_mm (aluminium also needs an SES equivalency calculation, F.3.5)")
    if size in (None, "auto"):
        if role not in ROLE_F321_ROW:
            raise SizeError(f"unknown role {role!r}")
        row = ROLE_F321_ROW[role]
        if row is None:
            raise SizeError(f"role {role} has no required size (F.3.3); give od_mm and wall_mm")
        if role == "sideImpactUpper" and bent:
            row = "f"
        size = F321[row][0]
    if size not in SIZE_PRESETS:
        raise SizeError(f"size must be one of A, B, C, D or 'auto' (got {size!r})")
    return SIZE_PRESETS[size]


def _mm_text(value) -> str:
    from .numbers import parse_mm
    text = value if isinstance(value, str) else repr(value)
    parse_mm(text)  # raises NumberError (a ValueError) if not a plain decimal
    return text

ID_CHARS = frozenset("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_-.")


def valid_id(s: str) -> bool:
    """1-64 characters from A-Z a-z 0-9 _ - . (same as Lean `validId`)."""
    return 0 < len(s) <= 64 and all(c in ID_CHARS for c in s)


def valid_rule_id(s: str) -> bool:
    """Rule ids like F.8.8.2.a, T.1.1, IN.11.2.1 (same as Lean `validRuleId`)."""
    parts = s.split(".")
    if len(parts) < 2:
        return False
    head, rest = parts[0], parts[1:]

    def digits(p: str) -> bool:
        return len(p) > 0 and all("0" <= c <= "9" for c in p)

    head_ok = 0 < len(head) <= 2 and all("A" <= c <= "Z" for c in head)
    last = rest[-1]
    last_ok = digits(last) or (len(last) == 1 and "a" <= last <= "z")
    return head_ok and all(digits(p) for p in rest[:-1]) and last_ok
