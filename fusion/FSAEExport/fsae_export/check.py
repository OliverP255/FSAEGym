"""Check the FSAE rules on a design: from inside Fusion, or on a design.json file.

From Fusion (an MCP agent, or the FSAECheck script):

    import sys; sys.path.insert(0, r"<repo>/fusion/FSAEExport")
    from fsae_export.check import check_rules
    result = check_rules(design)        # the active design if omitted
    print(result.text())                # what fails, why, by how much; tightest passes
    result.ok                           # True when the export worked and no "must" rule fails
    result.audit_path                   # the HTML audit page for people

On a file (no Fusion needed):

    python3 -m fsae_export.check design.json [--strict] [--audit audit.html] [--json]

`check_rules` exports the design with the same exporter as FSAEExport, runs
the Lean checker (`chassis-check --json`) on that exact file, and writes
design.json, report.json and audit.html to `out_dir`. Every verdict comes from
the Lean checker. This module only runs it and presents the report.

Two different "strict" switches:
  * `strict=True`: the checker's `--strict`, the design exactly as exported,
    without the input assumptions A-FRONT-PLANE, A-LEVEL-TUBE and A-LATERAL-PLANE.
  * `export_strict=True`: the exporter treats its warnings (free ends, tube
    ends touching but off a centreline) as errors, and nothing is checked.
"""

from __future__ import annotations

import datetime
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Sequence, Tuple

from . import provenance as P
from .core import ExportError

REPORT_FORMAT_VERSION = 2

# Statuses in report order, with the words used in summaries.
STATUS_ORDER = ["fail", "depends_on_interpretation", "undetermined", "warning", "pass", "needs_evidence",
                "not_yet_formalised", "not_applicable", "information", "see_sub_rules"]
STATUS_LABEL = {"fail": "FAIL", "depends_on_interpretation": "depends on interpretation",
                "undetermined": "undetermined", "warning": "warning (should)", "pass": "pass",
                "needs_evidence": "needs evidence", "not_yet_formalised": "not yet formalised",
                "not_applicable": "not applicable", "information": "information", "see_sub_rules": "see sub-rules"}
FORMALISED = ("fail", "depends_on_interpretation", "undetermined", "warning", "pass")
VERDICT_WORD = {"yes": "passes", "no": "fails", "unknown": "undetermined"}


class CheckerError(Exception):
    """The checker could not be run (not built, crashed, or wrote something unexpected).
    Design problems are never raised: they are in the CheckResult."""


# ------------------------------------------------------------------ result


def fmt_num(v: float) -> str:
    """Up to 3 decimals; scientific with a short exponent for very small or large values (1e-9, 7.85e-15)."""
    if v == 0:
        return "0"
    a = abs(v)
    if a >= 1e5 or a < 1e-3:
        return re.sub(r"e([+-])0*(\d)", lambda m: "e" + ("-" if m.group(1) == "-" else "") + m.group(2), f"{v:.3g}")
    return f"{v:.3f}".rstrip("0").rstrip(".")


def unit_str(u: str) -> str:
    return {"mm": " mm", "deg": "°"}.get(u, "")


def bound_str(b: Optional[dict], unit: str = "") -> str:
    if not b:
        return ""
    u = unit_str(unit)
    k = b["kind"]
    if k == "within":
        return f"{fmt_num(b['lo'])} to {fmt_num(b['hi'])}{u}"
    sym = {"atLeast": "≥", "atMost": "≤", "below": "<", "above": ">"}[k]
    return f"{sym} {fmt_num(b['limit'])}{u}"


@dataclass
class Near:
    """One measured finding and its margin (positive: passes by that much)."""
    margin: float
    rule: str
    reading: str
    subject: str
    verdict: str
    value: float
    bound: dict
    unit: str
    detail: str
    count: int = 1

    def key(self):
        return (self.rule, self.reading, self.subject, self.verdict, self.value, str(self.bound), self.unit)

    def text(self) -> str:
        u = unit_str(self.unit)
        rd = f" '{self.reading}'" if self.reading else ""
        times = f" (\u00d7{self.count})" if self.count > 1 else ""
        return (f"{fmt_num(self.margin)}{u} margin: {self.rule}{rd} {self.subject}{times}: "
                f"{fmt_num(self.value)}{u}, limit {bound_str(self.bound, self.unit)}")


@dataclass
class CheckResult:
    exported: bool
    export_problems: List[str] = field(default_factory=list)
    export_warnings: List[str] = field(default_factory=list)
    #: chassis-check JSON report (format 2), or None if nothing was checked
    report: Optional[dict] = None
    #: chassis-check exit code: 0 no rule fails, 1 a "must" rule fails, 3 design rejected by the parser
    exit_code: Optional[int] = None
    #: parser errors, when the checker rejected the design (exit code 3)
    rejected: List[str] = field(default_factory=list)
    strict: bool = False
    design_path: Optional[str] = None
    design_sha256: Optional[str] = None
    report_path: Optional[str] = None
    audit_path: Optional[str] = None
    #: repo, checker path, git commit, manifest digest
    provenance: Dict[str, object] = field(default_factory=dict)
    #: the checker or proof manifest may be stale
    warnings: List[str] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return self.exported and self.exit_code == 0

    # ---- queries

    def rules(self, *statuses: str) -> List[dict]:
        rs = (self.report or {}).get("rules", [])
        return [r for r in rs if not statuses or r["status"] in statuses]

    def rule(self, rid: str) -> dict:
        return next(r for r in self.rules() if r["id"] == rid)

    def failures(self) -> List[dict]:
        """Rules that fail under every reading, or under some readings."""
        return self.rules("fail", "depends_on_interpretation")

    def measured(self) -> List[Near]:
        out = []
        for r in self.rules(*FORMALISED):
            for rr in r["readings"]:
                for f in rr["findings"]:
                    if "margin" in f and f.get("value") is not None:
                        out.append(Near(f["margin"], r["id"], rr["reading"], f["subject"], f["verdict"], f["value"],
                                        f.get("bound"), f.get("unit", ""), f["detail"]))
        return sorted(out, key=lambda n: n.margin)

    def tightest(self, n: int = 5) -> List[Near]:
        """The passing findings closest to their limits (mm and degrees, not ratios).
        Identical findings (e.g. the two bends of a symmetric hoop) are counted once."""
        out: List[Near] = []
        seen: Dict[tuple, Near] = {}
        for x in self.measured():
            if x.verdict != "yes" or not x.unit:
                continue
            if x.key() in seen:
                seen[x.key()].count += 1
            else:
                seen[x.key()] = x
                out.append(x)
        return out[:n]

    # ---- text for an agent

    def summary_line(self) -> str:
        if not self.exported:
            return f"FSAE rule check: NOT RUN, the export failed ({len(self.export_problems)} problem(s))"
        if self.exit_code == 3:
            return f"FSAE rule check: NOT RUN, the checker rejected design.json ({len(self.rejected)} problem(s))"
        s = self.report["summary"]
        parts = [f"{s[k]} {STATUS_LABEL[k]}" for k in FORMALISED if s.get(k)]
        rest = [f"{s[k]} {STATUS_LABEL[k]}" for k in ("needs_evidence", "not_yet_formalised") if s.get(k)]
        head = "no rule fails" if self.exit_code == 0 else f"{len(self.failures())} rule(s) FAIL"
        return (f"FSAE rule check: {head}. Formalised rules: {', '.join(parts)}"
                + (f" (not checked by geometry: {', '.join(rest)})" if rest else ""))

    def text(self, tightest: int = 5) -> str:
        """A compact report for the agent: problems first, with the rulebook text,
        each failing finding and its margin; then the tightest passes."""
        L = [self.summary_line()]
        if self.design_path:
            L.append(f"design.json: {self.design_path} (sha256 {(self.design_sha256 or '')[:16]})"
                     + (", --strict" if self.strict else ""))
        if self.audit_path:
            L.append(f"audit page: {self.audit_path}")
        if not self.exported:
            L += [""] + [f"export error: {p}" for p in self.export_problems]
            return "\n".join(L)
        if self.export_warnings:
            L += [""] + [f"export warning: {w}" for w in self.export_warnings]
        if self.exit_code == 3:
            L += [""] + [f"rejected: {e}" for e in self.rejected]
            return "\n".join(L)
        for a in self.report.get("assumptions", []):
            dep = [r["id"] for r in self.rules() if a["id"] in r.get("assumptions", [])]
            L += ["", f"{a['id']} {'applied' if a['applied'] else 'NOT applied'}: {a['statement']}."]
            if "hoops" in a:
                L.append("  hoops: " + ", ".join(f"{h['role']} {h['points']} points onto x = {fmt_num(h['x'])} "
                                                 f"(at most {fmt_num(h['maxMovedMm'])} mm)" for h in a["hoops"]))
            if "tubes" in a:
                L.append("  tubes: " + ", ".join(f"{t['nodes']} nodes to z = {fmt_num(t['z'])} "
                                                 f"(at most {fmt_num(t['maxMovedMm'])} mm)" for t in a["tubes"]))
            if "bends" in a:
                L.append("  bends: " + ", ".join(f"{b['member']} {b['from']}->{b['to']} {fmt_num(b['movedMm'])} mm"
                                                 for b in a["bends"]))
            if a["applied"]:
                L.append(f"  results that depend on it: {', '.join(dep) if dep else 'none'}")
        for st in ("fail", "depends_on_interpretation", "undetermined", "warning"):
            for r in self.rules(st):
                tag = ""
                if r.get("assumptions"):
                    tag = f" [under {', '.join(r['assumptions'])}; as exported: {r.get('asExportedStatus')}]"
                L += ["", f"{STATUS_LABEL[st].upper()} {r['id']}{tag}", f"  rule: {r['text']}"]
                for rr in r["readings"]:
                    if rr["verdict"] == "yes":
                        continue
                    name = f" '{rr['reading']}'" if rr["reading"] else ""
                    L.append(f"  reading{name} ({rr['modality']}): {rr['statement']} -> "
                             f"{VERDICT_WORD.get(rr['verdict'], rr['verdict'])}")
                    for f in rr["findings"]:
                        if f["verdict"] == "yes":
                            continue
                        m = ""
                        if "margin" in f:
                            u = unit_str(f.get("unit", ""))
                            m = f" [margin {fmt_num(f['margin'])}{u}, limit {bound_str(f.get('bound'), f.get('unit', ''))}]"
                        L.append(f"    {VERDICT_WORD.get(f['verdict'], f['verdict'])}: {f['subject']}: {f['detail']}{m}")
        near = self.tightest(tightest)
        if near:
            L += ["", "Tightest passes (closest to a limit):"] + [f"  {n.text()}" for n in near]
        if self.warnings:
            L += [""] + [f"checker warning: {w}" for w in self.warnings]
        return "\n".join(L)


# ------------------------------------------------------------------ running the checker


def _checker(repo: str) -> str:
    exe = P.checker_path(repo)
    if not os.path.exists(exe):
        raise CheckerError(f"chassis-check is not built at {exe}. In {repo} run: lake build chassis-check")
    return exe


def run_checker(design_path: str, strict: bool = False, repo: Optional[str] = None,
                timeout: float = 300) -> Tuple[int, Optional[dict], str]:
    """Run `chassis-check --json` on a design.json. Returns (exit code, report, stderr)."""
    repo = repo or P.default_repo()
    args = [_checker(repo), design_path, "--json"] + (["--strict"] if strict else [])
    try:
        p = subprocess.run(args, capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        raise CheckerError(f"chassis-check took longer than {timeout} s")
    except OSError as e:
        raise CheckerError(f"could not run chassis-check: {e}")
    if p.returncode == 3:
        return 3, None, p.stderr
    if p.returncode not in (0, 1):
        raise CheckerError(f"chassis-check exited with {p.returncode}: {p.stderr.strip()}")
    try:
        report = json.loads(p.stdout)
    except ValueError:
        raise CheckerError("chassis-check did not print a JSON report")
    if report.get("format") != "fsae-chassis-check" or report.get("formatVersion") != REPORT_FORMAT_VERSION:
        raise CheckerError(f"unexpected report format {report.get('format')!r} version {report.get('formatVersion')!r}")
    return p.returncode, report, p.stderr


def _rejected(stderr: str) -> List[str]:
    return [l[len("error: "):] for l in stderr.splitlines() if l.startswith("error: ")]


def check_text(text: str, out_dir: str, *, strict: bool = False, audit: bool = True,
               repo: Optional[str] = None, export_warnings: Sequence[str] = ()) -> CheckResult:
    """Check design.json text: write it to out_dir, run the checker, write report and audit page."""
    repo = repo or P.default_repo()
    os.makedirs(out_dir, exist_ok=True)
    design_path = os.path.join(out_dir, "design.json")
    with open(design_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    code, report, stderr = run_checker(design_path, strict, repo)
    manifest = P.load_manifest(repo)
    prov = {"repo": repo, "checker": P.checker_path(repo), **P.git_info(repo),
            "manifestDigest": (manifest or {}).get("sourceDigest"),
            "checkedAt": datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat()}
    res = CheckResult(exported=True, export_warnings=list(export_warnings), report=report, exit_code=code,
                      rejected=_rejected(stderr) if code == 3 else [], strict=strict, design_path=design_path,
                      design_sha256=P.sha256_text(text), provenance=prov, warnings=P.staleness(repo, manifest))
    if report is not None:
        res.report_path = os.path.join(out_dir, "report.json")
        with open(res.report_path, "w", encoding="utf-8", newline="\n") as f:
            json.dump(report, f, indent=1, ensure_ascii=False)
    if audit:
        from .audit import render
        res.audit_path = os.path.join(out_dir, "audit.html")
        with open(res.audit_path, "w", encoding="utf-8", newline="\n") as f:
            f.write(render(res, manifest, text))
    return res


def check_file(path: str, out_dir: Optional[str] = None, **kw) -> CheckResult:
    """Check an existing design.json (outputs next to a copy of it in out_dir)."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    out_dir = out_dir or os.path.join(tempfile.gettempdir(), "fsae_check", _safe(os.path.basename(path)))
    return check_text(text, out_dir, **kw)


def _safe(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", name).strip("._") or "design"


def check_rules(design=None, *, strict: bool = False, export_strict: bool = False,
                certificates: Optional[Sequence[dict]] = None, out_dir: Optional[str] = None,
                audit: bool = True, repo: Optional[str] = None) -> CheckResult:
    """Export a Fusion design and check every rule. `design` defaults to the active one.

    Never raises for design problems: an export that fails comes back with
    `exported=False` and `export_problems`. Raises CheckerError only if the Lean
    checker cannot be run. Writes design.json, report.json and audit.html to
    `out_dir` (default: <temp>/fsae_check/<document name>)."""
    from .core import export_text
    from .fusion_adapter import active_design, collect

    design = design or active_design()
    try:
        raw = collect(design)
    except ExportError as e:
        return CheckResult(exported=False, export_problems=list(e.problems), strict=strict)
    out_dir = out_dir or os.path.join(tempfile.gettempdir(), "fsae_check", _safe(raw.document or "design"))
    stamp = datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat()
    try:
        text, warnings = export_text(raw, certificates, exported_at=stamp, strict=export_strict)
    except ExportError as e:
        return CheckResult(exported=False, export_problems=list(e.problems), strict=strict)
    return check_text(text, out_dir, strict=strict, audit=audit, repo=repo, export_warnings=warnings)


def main(argv: Sequence[str]) -> int:
    import argparse
    ap = argparse.ArgumentParser(prog="python3 -m fsae_export.check", description=__doc__.split("\n")[0])
    ap.add_argument("design", help="design.json")
    ap.add_argument("--strict", action="store_true", help="no input assumptions (chassis-check --strict)")
    ap.add_argument("--audit", help="write the audit page here (default: in the output folder)")
    ap.add_argument("--out-dir", help="folder for design.json, report.json, audit.html")
    ap.add_argument("--json", action="store_true", help="print the checker's JSON report instead of text")
    a = ap.parse_args(argv)
    try:
        res = check_file(a.design, out_dir=a.out_dir, strict=a.strict)
    except CheckerError as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    if a.audit and res.audit_path:
        os.replace(res.audit_path, a.audit)
        res.audit_path = os.path.abspath(a.audit)
    print(json.dumps(res.report, indent=1, ensure_ascii=False) if a.json else res.text())
    return res.exit_code if res.exit_code is not None else 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
