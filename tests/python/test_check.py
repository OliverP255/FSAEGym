"""check_rules (the agent's call from Fusion), the proof manifest, and the audit page.

Every design is drawn in the stand-in Fusion, exported, and checked by the real
Lean checker, as in Fusion.
"""

import html.parser
import json
import math
import os
import subprocess
import sys

import pytest

import refframe
from fsae_export import provenance as P
from fsae_export.check import CheckerError, check_file, check_rules

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LEAN_99 = dict(MH_LEAN_X=1050 * math.tan(math.radians(9.9)))


@pytest.fixture(scope="session", autouse=True)
def built():
    subprocess.run(["lake", "build", "chassis-check"], cwd=ROOT, check=True, capture_output=True)


@pytest.fixture(scope="session")
def manifest():
    return P.load_manifest(ROOT)


@pytest.fixture(scope="session")
def reference(tmp_path_factory):
    return check_rules(refframe.build_design(), out_dir=str(tmp_path_factory.mktemp("ref")))


@pytest.fixture(scope="session")
def diagonals_off(tmp_path_factory):
    """The reference frame with the side-impact diagonals 2.5 mm off the lower
    tubes (an AI agent's first-frame mistake): F.6.4.6.a fails."""
    return check_rules(refframe.build_design(SID_LOW_OFFSET=2.5), out_dir=str(tmp_path_factory.mktemp("diag")))


def design_file(tmp_path, **overrides):
    path = tmp_path / "in" / "design.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(refframe.build(**overrides), encoding="utf-8")
    return str(path)


# ---------------------------------------------------------------- proof manifest

def test_manifest_matches_the_sources(manifest):
    """Cheap staleness check; regenerate with python3 tools/gen_proof_manifest.py."""
    assert manifest is not None
    assert manifest["sourceDigest"] == P.source_digest(ROOT)


def test_manifest_regenerates_identically():
    """The committed manifest is exactly what the generator produces from the
    elaborated `Chassis.verified` list (not edited by hand)."""
    p = subprocess.run([sys.executable, os.path.join(ROOT, "tools", "gen_proof_manifest.py"), "--check"],
                       cwd=ROOT, capture_output=True, text=True, timeout=900)
    assert p.returncode == 0, p.stdout + p.stderr


def test_manifest_covers_exactly_the_checks_run(manifest, reference):
    in_report = {(r["id"], rr["reading"]) for r in reference.rules("pass", "fail", "warning", "undetermined",
                                                                    "depends_on_interpretation")
                 for rr in r["readings"]}
    in_manifest = [(c["id"], c["reading"]) for c in manifest["checks"]]
    assert len(in_manifest) == len(set(in_manifest)) == 57
    assert set(in_manifest) == in_report


def test_manifest_entries_point_at_real_proofs(manifest):
    for c in manifest["checks"]:
        thm, spec = c["theorem"], c["spec"]
        assert thm["kind"] == "theorem" and spec["kind"] == "def", c["id"]
        assert set(thm["axioms"]) <= ALLOWED_AXIOMS, (c["id"], thm["axioms"])
        assert ("def " + spec["name"].split(".", 1)[1]) in spec["source"], spec
        for decl in (thm, spec):
            with open(os.path.join(ROOT, decl["file"]), encoding="utf-8") as f:
                lines = f.read().split("\n")
            short = decl["name"].split(".", 1)[1]
            assert short.split(".")[-1] in lines[decl["line"] - 1], decl
    names = {t["name"] for t in manifest["framework"]}
    assert {"Chassis.all_checks_verified", "Chassis.idealise_close", "Chassis.frontSnap_close",
            "Chassis.lateralSnap_close", "Chassis.VerifiedRule.sound_idealised"} <= names
    assert all(set(t["axioms"]) <= ALLOWED_AXIOMS for t in manifest["framework"])


# ---------------------------------------------------------------- check_rules

def test_reference_frame_passes(reference):
    r = reference
    assert r.ok and r.exported and r.exit_code == 0
    assert r.report["summary"]["pass"] == 49 and r.failures() == []
    assert r.warnings == [], r.warnings
    assert r.provenance["manifestDigest"] == P.source_digest(ROOT)
    for path in (r.design_path, r.report_path, r.audit_path):
        assert os.path.exists(path)
    with open(r.design_path, encoding="utf-8") as f:
        assert P.sha256_text(f.read()) == r.design_sha256
    text = r.text()
    # the reference frame's side impact bay is two quadrilaterals and its Front Hoop bends have no node
    assert text.startswith("FSAE rule check: no rule fails. Formalised rules: 3 undetermined, 1 warning (should), 49 pass")
    assert "WARNING (SHOULD) V.1.4.2" in text and "[margin -12.3 mm, limit ≤ 75 mm]" in text
    # export rounding at the Main Hoop base (2.8e-13 mm): the helmet line rules pass under A-FRONT-PLANE
    assert "A-FRONT-PLANE applied" in text and "hoops: mainHoop 2 points onto x = 0 (at most 2.84e-13 mm)" in text
    assert "results that depend on it: F.5.6.4.a, F.5.6.4.b" in text
    with open(r.audit_path, encoding="utf-8") as f:
        page = f.read()
    assert "Input assumption A-FRONT-PLANE" in page and "Chassis.frontSnap_close" in page
    assert "under A-FRONT-PLANE, A-LEVEL-TUBE; as exported: undetermined" in page
    assert "Input assumption A-LEVEL-TUBE" in page and "Chassis.levelSnap_close" in page


def test_tightest_passes(reference):
    near = reference.tightest(5)
    assert [round(n.margin, 6) for n in near] == sorted(round(n.margin, 6) for n in near)
    assert all(n.verdict == "yes" and n.unit in ("mm", "deg") for n in near)
    assert (near[0].rule, near[0].unit) == ("V.1.4.2", "mm") and abs(near[0].margin - 2.7) < 1e-9
    assert any(n.count == 2 for n in near)          # the two Front Hoop bends, counted once


def test_failure_comes_back_with_its_margin(tmp_path):
    r = check_rules(refframe.build_design(MH_W=202.69), out_dir=str(tmp_path))
    assert not r.ok and r.exit_code == 1
    assert [x["id"] for x in r.failures()] == ["F.5.8.4"]
    text = r.text()
    assert "1 rule(s) FAIL" in text and "FAIL F.5.8.4" in text
    assert "[margin -0.02 mm, limit ≥ 380 mm]" in text


def test_lateral_plane_assumption_and_strict(tmp_path):
    d = check_rules(refframe.build_design(**LEAN_99), out_dir=str(tmp_path / "d"))
    s = check_rules(refframe.build_design(**LEAN_99), out_dir=str(tmp_path / "s"), strict=True)
    assert d.rule("F.5.8.3.a")["status"] == "pass" and d.rule("F.5.8.3.a")["assumptions"] == ["A-LEVEL-TUBE", "A-LATERAL-PLANE"]
    assert "A-LATERAL-PLANE applied" in d.text() and "results that depend on it: F.5.8.3.a" in d.text()
    assert s.strict and s.rule("F.5.8.3.a")["status"] == "undetermined"
    assert "UNDETERMINED F.5.8.3.a" in s.text() and "A-LATERAL-PLANE NOT applied" in s.text()
    with open(d.audit_path, encoding="utf-8") as f:
        page = f.read()
    assert "Input assumption A-LATERAL-PLANE" in page and "under A-LEVEL-TUBE, A-LATERAL-PLANE; as exported: undetermined" in page
    assert "Chassis.idealise_close" in page and "7.85e-15 mm" in page


def test_export_error_is_returned_not_raised(tmp_path):
    """A diagonal end 0.3 mm off the lower tube is a near miss: the exporter
    refuses, and nothing is checked."""
    r = check_rules(refframe.build_design(SID_LOW_OFFSET=0.3), out_dir=str(tmp_path))
    assert not r.exported and not r.ok and r.report is None and r.audit_path is None
    assert r.export_problems
    assert r.text().startswith("FSAE rule check: NOT RUN, the export failed")
    assert "export error:" in r.text()


def test_export_warnings_and_export_strict(tmp_path):
    """2.5 mm off: touching but off the centreline, a warning. The rules still
    run (and F.6.4.6.a fails); export_strict=True stops at the warning."""
    r = check_rules(refframe.build_design(SID_LOW_OFFSET=2.5), out_dir=str(tmp_path / "a"))
    assert r.exported and r.export_warnings and r.exit_code == 1
    assert [x["id"] for x in r.failures()] == ["F.6.4.6.a"]
    assert "export warning:" in r.text()
    s = check_rules(refframe.build_design(SID_LOW_OFFSET=2.5), out_dir=str(tmp_path / "b"), export_strict=True)
    assert not s.exported and s.export_problems[0].startswith("strict mode")


def test_missing_checker_is_a_clear_error(tmp_path):
    with pytest.raises(CheckerError, match="lake build chassis-check"):
        check_rules(refframe.build_design(), out_dir=str(tmp_path), repo=str(tmp_path))


def test_stale_manifest_is_reported(tmp_path, monkeypatch):
    monkeypatch.setattr(P, "source_digest", lambda repo: "0" * 64)
    r = check_file(design_file(tmp_path), out_dir=str(tmp_path))
    assert any("proof manifest does not match" in w for w in r.warnings)
    assert "checker warning: the proof manifest does not match" in r.text()
    with open(r.audit_path, encoding="utf-8") as f:
        assert "the proof manifest does not match the Lean sources" in f.read()


def test_checker_needing_a_rebuild_is_reported(tmp_path, monkeypatch):
    monkeypatch.setattr(P, "checker_needs_rebuild", lambda repo: True)
    r = check_file(design_file(tmp_path), out_dir=str(tmp_path), audit=False)
    assert r.warnings == ["chassis-check may be out of date with the Lean sources; run `lake build chassis-check`"]


def test_lake_says_the_checker_is_current():
    assert P.checker_needs_rebuild(ROOT) is False


# ---------------------------------------------------------------- audit page

class _TagCheck(html.parser.HTMLParser):
    VOID = {"meta", "br", "img", "hr", "input", "link"}

    def __init__(self):
        super().__init__()
        self.stack, self.errors, self.ids = [], [], []

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "id" in a:
            self.ids.append(a["id"])
        if tag not in self.VOID:
            self.stack.append(tag)

    def handle_endtag(self, tag):
        if not self.stack or self.stack[-1] != tag:
            self.errors.append((tag, list(self.stack[-3:])))
        else:
            self.stack.pop()


def test_audit_page(diagonals_off, manifest):
    with open(diagonals_off.audit_path, encoding="utf-8") as f:
        page = f.read()
    p = _TagCheck()
    p.feed(page)
    assert p.errors == [] and p.stack == [], p.errors[:5]
    assert len(p.ids) == len(set(p.ids))
    assert "<title>Chassis audit: Untitled</title>" in page and "<script" not in page
    assert "1 rule fails" in page and diagonals_off.design_sha256 in page
    assert "2.497 mm away" in page
    for r in diagonals_off.rules("pass", "fail", "warning", "undetermined", "depends_on_interpretation"):
        assert f'id="r-{r["id"].replace(".", "-")}"' in page
    for c in manifest["checks"]:
        assert c["theorem"]["name"] in page and c["spec"]["name"] in page
    assert "Axioms used: Classical.choice, Quot.sound, propext" in page
    assert "Not checked from geometry" in page


def test_audit_page_escapes_text(tmp_path):
    """Member ids and rule text go through html.escape."""
    obj = json.loads(refframe.build())
    obj["source"]["document"] = "<b>x</b> & y"
    path = tmp_path / "design.json"
    path.write_text(json.dumps(obj), encoding="utf-8")
    r = check_file(str(path), out_dir=str(tmp_path / "out"))
    with open(r.audit_path, encoding="utf-8") as f:
        page = f.read()
    assert "&lt;b&gt;x&lt;/b&gt; &amp; y" in page and "<b>x</b> & y" not in page


# ---------------------------------------------------------------- command line and Fusion script

def test_command_line(tmp_path):
    env = dict(os.environ, PYTHONPATH=os.path.join(ROOT, "fusion", "FSAEExport"))
    design = design_file(tmp_path, SID_LOW_OFFSET=2.5)
    p = subprocess.run([sys.executable, "-m", "fsae_export.check", design, "--out-dir", str(tmp_path),
                        "--audit", str(tmp_path / "page.html")], capture_output=True, text=True, env=env, timeout=300)
    assert p.returncode == 1, p.stderr
    assert p.stdout.startswith("FSAE rule check: 1 rule(s) FAIL") and (tmp_path / "page.html").exists()
    q = subprocess.run([sys.executable, "-m", "fsae_export.check", design, "--out-dir", str(tmp_path), "--json"],
                       capture_output=True, text=True, env=env, timeout=300)
    assert json.loads(q.stdout)["formatVersion"] == 2


def test_fsae_check_script_on_the_stand_in(tmp_path):
    """FSAECheck.run() against the stand-in API: it checks the active design,
    shows the summary, and opens the audit page."""
    code = r'''
import sys, tempfile, webbrowser
sys.path[:0] = [{exporter!r}, {fake!r}, {tests!r}, {script!r}]
tempfile.tempdir = {tmp!r}
import adsk.core, refframe
refframe.build_design()                       # becomes the active design
shown, opened = [], []
class UI:
    def messageBox(self, text): shown.append(text)
adsk.core.Application.get().userInterface = UI()
webbrowser.open = opened.append
import FSAECheck
FSAECheck.run(None)
print(shown[0].splitlines()[0]); print(opened[0])
'''.format(exporter=os.path.join(ROOT, "fusion", "FSAEExport"), fake=os.path.join(ROOT, "tests", "python", "fake_adsk"),
           tests=os.path.join(ROOT, "tests", "python"), script=os.path.join(ROOT, "fusion", "FSAECheck"),
           tmp=str(tmp_path))
    p = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, timeout=300)
    assert p.returncode == 0, p.stderr
    first, url = p.stdout.strip().split("\n")
    assert first.startswith("FSAE rule check: no rule fails")
    assert url.startswith("file://") and url.endswith(os.path.join("fsae_check", "Untitled", "audit.html"))
