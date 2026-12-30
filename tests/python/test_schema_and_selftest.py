"""Every export, the sample and the reference design match `schema/design.schema.json`,
and the Fusion self-test runs end to end on the `adsk` stand-in."""

import json
import os
import subprocess
import sys

import jsonschema
import pytest

import framegen
from helpers import export

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
SCHEMA = json.load(open(os.path.join(ROOT, "schema", "design.schema.json")))


def as_plain(text):
    # jsonschema wants int/float; exactness does not matter for shape checks
    return json.loads(text)


@pytest.mark.parametrize("seed", range(30))
def test_exports_match_schema(seed):
    jsonschema.validate(as_plain(export(framegen.random_frame(seed))), SCHEMA)


def test_sample_and_example_match_schema(lean):
    text = export(framegen.sample_frame())
    jsonschema.validate(as_plain(text), SCHEMA)
    with open(os.path.join(ROOT, "reference_car", "sample-frame.json"), encoding="utf-8") as f:
        example = f.read()
    jsonschema.validate(as_plain(example), SCHEMA)
    code, out, err = lean(example)
    assert code == 0, err


def test_driver_template_matches_schema():
    import refframe
    o = as_plain(refframe.build())
    assert set(o["driverTemplate"]) == {"hip", "shoulder", "head"}
    jsonschema.validate(o, SCHEMA)
    del o["driverTemplate"]["head"]
    with pytest.raises(jsonschema.ValidationError):
        jsonschema.validate(o, SCHEMA)


@pytest.mark.parametrize("path, value", [
    (["units", "length"], "cm"), (["members", 0, "role"], "MainHoop"), (["nodes", 0, "id"], "N 1"),
    (["members", 0, "section", "od"], 2.54), (["formatVersion"], 2), (["extra"], 1),
])
def test_schema_rejects_shape_errors(path, value):
    o = as_plain(export(framegen.sample_frame()))
    cur = o
    for k in path[:-1]:
        cur = cur[k]
    cur[path[-1]] = value
    with pytest.raises(jsonschema.ValidationError):
        jsonschema.validate(o, SCHEMA)


def test_fusion_self_test_checks_pass_on_equivalent_model():
    """The real-Fusion self-test's checks, run on the same geometry built with
    the stand-in API. Separate process: importing the script reloads fsae_export."""
    code = r'''
import sys, json
from decimal import Decimal
sys.path[:0] = [{exporter!r}, {fake!r}, {tests!r}, {selftest!r}]
import framegen
from fsae_export import tagging
from helpers import export
import FSAESelfTest as T
fb = framegen.FrameBuilder()
tagging.set_vehicle(fb.design, "IC")
fb.tube("BENT", [(0, 0, 0), (500, 0, 0), (500, 400, 0)], 100, "mainHoop", od="25.4", wall="2.4")
fb.tube("BACK", [(0, 0, 0), (-300, 0, 0)], 0, "structural", od="25.4", wall="1.65")
fb.tube("UP", [(0, 0, 0), (0, 0, 300)], 0, "structural", shape="square", od="25", wall="1.5")
tagging.tag_steering_wheel(fb.circle((200, 200, 0), (0, 0, 1), 135))
obj = json.loads(export(fb), parse_float=Decimal, parse_int=Decimal)
results = list(T.checks(obj))
bad = [r for r in results if not r[1]]
print(len(results), bad)
sys.exit(1 if bad else 0)
'''.format(exporter=os.path.join(ROOT, "fusion", "FSAEExport"), fake=os.path.join(ROOT, "tests", "python", "fake_adsk"),
           tests=os.path.join(ROOT, "tests", "python"), selftest=os.path.join(ROOT, "fusion", "FSAESelfTest"))
    p = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True)
    assert p.returncode == 0, p.stdout + p.stderr
    assert p.stdout.strip() == "18 []"


@pytest.mark.parametrize("behaviour, working", [
    ({}, "planes, direct"),
    ({"sketch3d": "keep"}, "sketch3d, planes, direct"),
])
def test_whole_fusion_self_test_runs_on_the_stand_in(tmp_path, behaviour, working):
    """All three parts of FSAESelfTest.run() against the stand-in API."""
    code = r'''
import sys, tempfile, os
sys.path[:0] = [{exporter!r}, {fake!r}, {tests!r}, {selftest!r}]
tempfile.tempdir = {tmp!r}
import adsk.core
adsk.core.BEHAVIOUR.update({behaviour!r})
import FSAESelfTest as T
T.run(None)
print(open(os.path.join({tmp!r}, "fsae_selftest_report.txt")).read())
'''.format(exporter=os.path.join(ROOT, "fusion", "FSAEExport"), fake=os.path.join(ROOT, "tests", "python", "fake_adsk"),
           tests=os.path.join(ROOT, "tests", "python"), selftest=os.path.join(ROOT, "fusion", "FSAESelfTest"),
           tmp=str(tmp_path), behaviour=behaviour)
    p = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True)
    assert p.returncode == 0, p.stderr
    report = p.stdout
    assert "FAIL" not in report, report
    assert "34/34 checks passed" in report
    assert f"working placement methods: {working}" in report
