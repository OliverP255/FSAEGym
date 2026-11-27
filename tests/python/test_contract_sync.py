"""The Python exporter and the Lean checker must agree on every constant."""

import ast
import os
import re
from fractions import Fraction

from fsae_export import contract as C

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))


def lean(path):
    with open(os.path.join(ROOT, path), encoding="utf-8") as f:
        return f.read()


def lean_list(src, name):
    m = re.search(r"def " + re.escape(name) + r" : List Role :=\s*\[(.*?)\]", src, re.S)
    return [s.strip().lstrip(".") for s in m.group(1).split(",")]


def lean_string_cases(src, fn):
    body = src.split(f"def {fn}")[1].split("\ndef ")[0].split("\ntheorem")[0]
    return re.findall(r'=> "([^"]*)"', body)


def test_roles_match_lean():
    src = lean("Chassis/Design.lean")
    assert tuple(lean_list(src, "Role.all")) == C.ROLES
    assert tuple(lean_string_cases(src, "Role.toString")) == C.ROLES


def test_enums_match_lean():
    src = lean("Chassis/Design.lean")
    assert tuple(lean_string_cases(src, "Material.toString")) == C.MATERIALS
    assert tuple(lean_string_cases(src, "Shape.toString")) == C.SHAPES
    assert tuple(lean_string_cases(src, "WheelPosition.toString")) == C.WHEEL_POSITIONS
    assert tuple(lean_string_cases(src, "Powertrain.toString")) == C.POWERTRAINS
    assert tuple(lean_string_cases(src, "Construction.toString")) == C.CONSTRUCTIONS
    assert tuple(lean_string_cases(src, "CertUnit.toString")) == C.CERT_UNITS


def lean_rat(src, name):
    m = re.search(r"def " + name + r" : Rat := ([0-9]+)(?: / ([0-9]+))?", src)
    return Fraction(int(m.group(1)), int(m.group(2) or 1))


def test_limits_match_lean():
    src = lean("Chassis/WellFormed.lean")
    pairs = {
        "coord": C.COORD, "mergeTol": C.MERGE_TOL, "odMin": C.OD_MIN, "odMax": C.OD_MAX,
        "wallMin": C.WALL_MIN, "wallMax": C.WALL_MAX, "wheelRadiusMin": C.WHEEL_RADIUS_MIN,
        "wheelRadiusMax": C.WHEEL_RADIUS_MAX, "wheelWidthMin": C.WHEEL_WIDTH_MIN,
        "wheelWidthMax": C.WHEEL_WIDTH_MAX, "steeringRadiusMin": C.STEERING_RADIUS_MIN,
        "steeringRadiusMax": C.STEERING_RADIUS_MAX, "certValue": C.CERT_VALUE,
        "smoothInvSin": C.SMOOTH_INV_SIN,
    }
    for name, value in pairs.items():
        assert lean_rat(src, name) == value, name


def test_strict_json_limits_match_lean():
    from fsae_export import validate as V
    src = lean("Chassis/StrictJson.lean")
    for lean_name, py in (("maxBytes", V.MAX_BYTES), ("maxDigits", V.MAX_DIGITS), ("maxExponent", V.MAX_EXPONENT),
                         ("maxDepth", V.MAX_DEPTH)):
        assert int(re.search(r"def " + lean_name + r" : Nat := ([0-9]+)", src).group(1)) == py


def test_format_name_and_version_match_lean():
    src = lean("Chassis/Parse.lean")
    assert re.search(r'def formatName : String := "([^"]+)"', src).group(1) == C.FORMAT
    assert int(re.search(r"def formatVersion : Nat := ([0-9]+)", src).group(1)) == C.FORMAT_VERSION


def test_exporter_runs_on_python_39_syntax():
    """Fusion embeds its own Python; keep the shipped code to 3.9 syntax."""
    base = os.path.join(ROOT, "fusion", "FSAEExport")
    files = [os.path.join(base, "FSAEExport.py"),
             os.path.join(ROOT, "fusion", "FSAESelfTest", "FSAESelfTest.py")] + [
        os.path.join(base, "fsae_export", f) for f in os.listdir(os.path.join(base, "fsae_export")) if f.endswith(".py")]
    for path in files:
        with open(path, encoding="utf-8") as f:
            ast.parse(f.read(), filename=path, feature_version=(3, 9))


def test_driver_template_matches_lean():
    src = lean("Chassis/Rules/Template.lean")
    assert lean_rat(src, "hipToShoulder") == C.TEMPLATE_HIP_TO_SHOULDER
    assert lean_rat(src, "shoulderToHead") == C.TEMPLATE_SHOULDER_TO_HEAD
    assert lean_rat(src, "helmetRadius") == C.TEMPLATE_RADII["head"]
    parse = lean("Chassis/Parse.lean")
    keys = re.search(r'parseDriverTemplate[^\n]*\n[^\n]*\n\s*expectKeys path kvs \[([^\]]*)\]', parse).group(1)
    assert tuple(k.strip().strip('"') for k in keys.split(",")) == C.TEMPLATE_PARTS
