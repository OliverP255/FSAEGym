"""The audit page: one self-contained HTML file per rule check, for people.

It shows, for the exact design.json that was checked (by SHA-256): every rule's
result; for each formal reading, its statement, its verdict, the Lean theorem
that proves the check correct (from ChassisProofs/manifest.json) and the
axioms it uses; each finding with its measured value, limit and margin; the
input assumptions a result depends on; and what the tool trusts without proof.

Fusion-free, no dependencies, no scripts, no external assets.
"""

from __future__ import annotations

import html
from typing import Dict, List, Optional, Tuple

from .check import FORMALISED, STATUS_LABEL, STATUS_ORDER, VERDICT_WORD, bound_str, fmt_num, unit_str
FINDING_WORD = {"yes": "ok", "no": "fails", "unknown": "undetermined"}
STATUS_CLASS = {"fail": "fail", "depends_on_interpretation": "fail", "undetermined": "undet", "warning": "warn",
                "pass": "pass"}
SECTION_TITLE = {"fail": "Fails", "depends_on_interpretation": "Depends on interpretation",
                 "undetermined": "Undetermined", "warning": "Warnings (should)", "pass": "Passes"}
SECTION_NOTE = {
    "fail": "Every formal reading of the rule fails.",
    "depends_on_interpretation": "Some readings of the rule pass and some fail; which applies is a judgement for the team.",
    "undetermined": "The checker could not decide: a value within rounding of a limit, missing data, or geometry "
                    "not formalised yet. Never a pass.",
    "warning": "A “should” rule is not met. Does not count as a failure.",
    "pass": "Every reading passes.",
}
CATALOGUE_NOTE = {
    "needs_evidence": "Geometry cannot settle these; they need analysis, test or supplier evidence.",
    "not_yet_formalised": "Not checked yet.",
    "not_applicable": "Do not apply to this vehicle.",
    "information": "Definitions and guidance, nothing to check.",
    "see_sub_rules": "Checked through their sub-rules.",
}

CSS = """
:root{--bg:#f6f5f1;--card:#fff;--fg:#1d1d1b;--muted:#64625b;--line:#e3e0d8;--code:#f1efe9;
--pass:#1c6b3c;--pass-bg:#e3f2e8;--fail:#a52a1f;--fail-bg:#fbe5e2;--warn:#8a5a00;--warn-bg:#fbf0d9;
--undet:#4b4f9c;--undet-bg:#e8e9f8;--accent:#2b59c3}
@media (prefers-color-scheme:dark){:root{--bg:#161614;--card:#1f1f1d;--fg:#ecebe6;--muted:#a19f97;--line:#34332f;
--code:#2a2a27;--pass:#7fd39d;--pass-bg:#173523;--fail:#ff9a8f;--fail-bg:#3d1a16;--warn:#f0c46a;--warn-bg:#382a0d;
--undet:#aeb2ff;--undet-bg:#23254a;--accent:#8fb0ff}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--fg);font:15px/1.5 system-ui,-apple-system,"Segoe UI",sans-serif}
main{max-width:1080px;margin:0 auto;padding:28px 16px 64px}
code,pre,.mono{font-family:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font-size:13px}
code{background:var(--code);padding:1px 5px;border-radius:4px;overflow-wrap:anywhere}
pre{background:var(--code);padding:12px;border-radius:8px;overflow-x:auto;white-space:pre;margin:8px 0 0}
a{color:var(--accent)}
h1{font-size:28px;line-height:1.2;margin:4px 0 18px;overflow-wrap:anywhere}
h2{font-size:19px;margin:36px 0 4px}
h3{font-size:16px;margin:0}
.eyebrow{margin:0;color:var(--muted);font-size:13px;letter-spacing:.06em;text-transform:uppercase}
.verdict{border-radius:12px;padding:16px 18px;margin:0 0 18px;border:1px solid var(--line)}
.verdict b{display:block;font-size:22px}
.verdict.ok{background:var(--pass-bg);color:var(--pass)}
.verdict.bad{background:var(--fail-bg);color:var(--fail)}
.verdict.none{background:var(--warn-bg);color:var(--warn)}
.verdict span{color:var(--fg);opacity:.85}
dl.facts{display:grid;grid-template-columns:max-content 1fr;gap:4px 16px;margin:0;font-size:14px}
dl.facts dt{color:var(--muted)}
dl.facts dd{margin:0;overflow-wrap:anywhere}
.chips{display:flex;flex-wrap:wrap;gap:8px;margin:20px 0 0;padding:0;list-style:none}
.chips a{display:inline-block;text-decoration:none;color:var(--fg);border:1px solid var(--line);background:var(--card);
border-radius:999px;padding:3px 12px;font-size:13px}
.note{color:var(--muted);margin:0 0 12px}
.box{background:var(--card);border:1px solid var(--line);border-radius:12px;padding:14px 18px;margin:14px 0}
.box.warnbox{background:var(--warn-bg);border-color:transparent}
.box h3{margin-bottom:6px}
.box ul{margin:6px 0;padding-left:20px}
.rule{background:var(--card);border:1px solid var(--line);border-radius:12px;margin:12px 0;overflow:hidden}
.rule>summary,.rule>.head{list-style:none;cursor:pointer;display:flex;gap:10px;align-items:baseline;flex-wrap:wrap;
padding:12px 16px}
.rule>.head{cursor:default}
.rule>summary::-webkit-details-marker{display:none}
.rule>summary::after{content:"\\25B8";margin-left:auto;color:var(--muted);order:1}
.rule>summary .summary-text{order:2}
.rule[open]>summary .summary-text{display:none}
.rule[open]>summary::after{content:"\\25BE"}
.rule .body{padding:0 16px 14px}
.ruletext{margin:0 0 10px;padding:8px 12px;border-left:3px solid var(--line);color:var(--muted)}
.pill{display:inline-block;border-radius:999px;padding:1px 9px;font-size:12px;font-weight:600;white-space:nowrap}
.pill.pass,.v-yes{background:var(--pass-bg);color:var(--pass)}
.pill.fail,.v-no{background:var(--fail-bg);color:var(--fail)}
.pill.warn{background:var(--warn-bg);color:var(--warn)}
.pill.undet,.v-unknown{background:var(--undet-bg);color:var(--undet)}
.pill.assume{background:var(--code);color:var(--fg);font-weight:500}
.summary-text{color:var(--muted);font-size:13px;flex-basis:100%}
.reading{border-top:1px solid var(--line);padding:12px 0 4px}
.reading-head{display:flex;gap:8px;align-items:baseline;flex-wrap:wrap}
.statement{margin:6px 0}
.proof{font-size:13px;color:var(--muted);margin:6px 0}
.proof details{margin-top:4px}
.proof summary{cursor:pointer;color:var(--accent)}
.tablewrap{overflow-x:auto;margin-top:8px}
table{border-collapse:collapse;width:100%;font-size:13px}
th,td{text-align:left;padding:6px 8px;border-bottom:1px solid var(--line);vertical-align:top}
th{color:var(--muted);font-weight:600}
td.num{white-space:nowrap;font-variant-numeric:tabular-nums}
td.neg,.margin.neg{color:var(--fail);font-weight:600}
ul.findings{list-style:none;margin:10px 0 0;padding:0}
ul.findings li{border-top:1px solid var(--line);padding:8px 0}
.fline{display:flex;flex-wrap:wrap;gap:4px 12px;align-items:baseline}
.fline .num{font-size:13px;font-variant-numeric:tabular-nums;color:var(--muted)}
.fline .num b{color:var(--fg)}
.fdetail{font-size:13px;color:var(--muted);margin-top:2px;overflow-wrap:anywhere}
.mod{color:var(--muted);font-size:12px}
footer{margin-top:48px;color:var(--muted);font-size:13px}
@media (max-width:640px){dl.facts{grid-template-columns:1fr}dl.facts dt{margin-top:6px}h1{font-size:23px}}
@media print{body{background:#fff}.rule,.box{break-inside:avoid}}
"""


def e(s: object) -> str:
    return html.escape("" if s is None else str(s), quote=True)


def _anchor(rid: str) -> str:
    return "r-" + rid.replace(".", "-")


def _manifest_index(manifest: Optional[dict]) -> Dict[Tuple[str, str], dict]:
    if not manifest:
        return {}
    return {(c["id"], c["reading"]): c for c in manifest.get("checks", [])}


def _framework(manifest: Optional[dict], name: str) -> Optional[dict]:
    return next((t for t in (manifest or {}).get("framework", []) if t["name"] == name), None)


def _loc(decl: dict) -> str:
    return f"{decl['file']}:{decl['line']}"


def _decl(decl: Optional[dict], fallback: str) -> str:
    if not decl:
        return f"<code>{e(fallback)}</code>"
    return f"<code>{e(decl['name'])}</code> <span class=\"mono\">({e(_loc(decl))})</span>"


def _proof_block(entry: Optional[dict]) -> str:
    if entry is None:
        return "<div class=\"proof\">No proof manifest entry for this reading (manifest missing or stale).</div>"
    thm, spec = entry["theorem"], entry["spec"]
    spec_name = spec["name"] + (f" {entry['specArgs']}" if entry.get("specArgs") else "")
    via = f" through <code>{e(entry['via']['name'])}</code>" if entry.get("via") else ""
    axioms = ", ".join(thm["axioms"]) or "none"
    src = spec.get("source", "")
    return (f"<div class=\"proof\">Proved correct by {_decl(thm, thm['name'])}{via}, against the statement "
            f"<code>{e(spec_name)}</code> ({e(_loc(spec))}). Axioms: {e(axioms)}."
            + (f"<details><summary>Formal statement (Lean)</summary><pre>{e(src)}</pre></details>" if src else "")
            + "</div>")


def _findings_list(findings: List[dict]) -> str:
    """One block per finding: verdict, subject and numbers on one line, the detail below."""
    if not findings:
        return ""
    items = []
    for f in findings:
        u = f.get("unit", "")
        nums = []
        if f.get("value") is not None:
            nums.append(f"measured <b>{e(fmt_num(f['value']) + unit_str(u))}</b>")
        if f.get("bound"):
            nums.append(f"limit {e(bound_str(f['bound'], u))}")
        if "margin" in f and f.get("value") is not None:
            neg = " neg" if f["margin"] < 0 else ""
            nums.append(f"<span class=\"margin{neg}\">margin {e(fmt_num(f['margin']) + unit_str(u))}</span>")
        items.append(f"<li><div class=\"fline\"><span class=\"pill v-{e(f['verdict'])}\">"
                     f"{e(FINDING_WORD.get(f['verdict'], f['verdict']))}</span><b>{e(f['subject'])}</b>"
                     + "".join(f"<span class=\"num\">{x}</span>" for x in nums)
                     + f"</div><div class=\"fdetail\">{e(f['detail'])}</div></li>")
    return "<ul class=\"findings\">" + "".join(items) + "</ul>"


def _rule_card(r: dict, idx: Dict[Tuple[str, str], dict]) -> str:
    st = r["status"]
    cls = STATUS_CLASS.get(st, "undet")
    tag = ""
    if r.get("assumptions"):
        tag = (f"<span class=\"pill assume\">under {e(', '.join(r['assumptions']))}; as exported: "
               f"{e(STATUS_LABEL.get(r.get('asExportedStatus'), r.get('asExportedStatus')))}</span>")
    head = f"<span class=\"pill {cls}\">{e(STATUS_LABEL[st])}</span><h3>{e(r['id'])}</h3>{tag}"
    parts = [f"<blockquote class=\"ruletext\">{e(r['text'])}</blockquote>"]
    for rr in r["readings"]:
        name = rr["reading"] or "Reading"
        parts.append(
            f"<div class=\"reading\"><div class=\"reading-head\"><span class=\"pill v-{e(rr['verdict'])}\">"
            f"{e(VERDICT_WORD.get(rr['verdict'], rr['verdict']))}</span><b>{e(name)}</b>"
            f"<span class=\"mod\">{e(rr['modality'])}</span></div>"
            f"<p class=\"statement\">{e(rr['statement'])}</p>"
            + _proof_block(idx.get((r["id"], rr["reading"])))
            + _findings_list(rr["findings"]) + "</div>")
    body = f"<div class=\"body\">{''.join(parts)}</div>"
    anchor = _anchor(r["id"])
    if st == "pass":
        return (f"<details class=\"rule\" id=\"{anchor}\"><summary>{head}"
                f"<span class=\"summary-text\">{e(_short(r['text']))}</span></summary>{body}</details>")
    return f"<article class=\"rule\" id=\"{anchor}\"><div class=\"head\">{head}</div>{body}</article>"


def _short(text: str, n: int = 140) -> str:
    text = " ".join(text.split())
    return text if len(text) <= n else text[: n - 1].rstrip() + "…"


def _assumptions(res, manifest: Optional[dict]) -> str:
    out = []
    for a in res.report.get("assumptions", []):
        dep = [r["id"] for r in res.rules() if a["id"] in r.get("assumptions", [])]
        if "hoops" in a:
            head = "<th>Hoop</th><th>Points</th><th>Moved onto</th><th>Largest move</th>"
            rows = "".join(f"<tr><td>{e(h['role'])}</td><td class=\"num\">{e(h['points'])}</td><td>x = "
                           f"{e(fmt_num(h['x']))} mm</td><td class=\"num\">{e(fmt_num(h['maxMovedMm']))} mm</td></tr>"
                           for h in a["hoops"])
            names = ("Chassis.frontSnap_close", "Chassis.idealise_close", "Chassis.VerifiedRule.sound_idealised")
            proved = ("Proved: only the x coordinates of nodes and bend via points move, each by at most the "
                      "tolerance, and nothing else in the design changes. Nodes are shared, so a member that ends "
                      "at a moved hoop node moves with it. The distances above are reported by the checker, not proved.")
        elif "tubes" in a:
            head = "<th>Height</th><th>Nodes moved</th><th>Largest move</th>"
            rows = "".join(f"<tr><td>z = {e(fmt_num(t['z']))} mm</td><td class=\"num\">{e(t['nodes'])}</td>"
                           f"<td class=\"num\">{e(fmt_num(t['maxMovedMm']))} mm</td></tr>" for t in a["tubes"])
            names = ("Chassis.levelSnap_close", "Chassis.idealise_close", "Chassis.VerifiedRule.sound_idealised")
            proved = ("Proved: only the z coordinates of nodes move, each by at most the tolerance, and nothing "
                      "else in the design changes. Nodes are shared, so every member ending at a moved node moves "
                      "with it. The distances above are reported by the checker, not proved.")
        else:
            head = "<th>Member</th><th>Segment</th><th>Bend</th><th>Via point moved</th>"
            rows = "".join(f"<tr><td>{e(b['member'])}</td><td>{e(b['segment'])}</td><td>{e(b['from'])} → "
                           f"{e(b['to'])}</td><td class=\"num\">{e(fmt_num(b['movedMm']))} mm</td></tr>"
                           for b in a.get("bends", []))
            names = ("Chassis.lateralSnap_close", "Chassis.idealiseSeg_lateral", "Chassis.bendMoves_moved2",
                     "Chassis.idealise_close", "Chassis.VerifiedRule.sound_idealised")
            proved = ("Proved: only bend via points move, each by at most the tolerance; every moved bend then lies "
                      "exactly in a plane containing the lateral direction; the distances above are the real moves.")
        thms = " ".join(_decl(_framework(manifest, n), n) for n in names)
        if a["applied"]:
            state = (f"Applied. {len(dep)} rule result{' depends' if len(dep) == 1 else 's depend'} on it: "
                     + (", ".join(f"<a href=\"#{_anchor(x)}\">{e(x)}</a>" for x in dep) or "none")
                     + ". Every other result is for the design exactly as exported.")
        elif a.get("rejected"):
            state = "Not applied: the moved design would not be well-formed. " + e("; ".join(a["rejected"]))
        else:
            state = "Not applied (strict mode): every result is for the design exactly as exported."
        out.append(
            f"<div class=\"box\"><h3>Input assumption {e(a['id'])}</h3><p>{e(a['statement'][0].upper() + a['statement'][1:])}"
            f" (tolerance {e(fmt_num(a['toleranceMm']))} mm).</p><p>{state}</p>"
            f"<div class=\"tablewrap\"><table><thead><tr>{head}</tr></thead><tbody>{rows}</tbody></table></div>"
            f"<p class=\"proof\">{e(proved)} {thms}</p></div>")
    if not out:
        return ""
    return "<section id=\"assumptions\"><h2>Assumptions</h2>" + "".join(out) + "</section>"


def _trust(res, manifest: Optional[dict]) -> str:
    axioms = sorted({a for c in (manifest or {}).get("checks", []) for a in c["theorem"]["axioms"]})
    n = len((manifest or {}).get("checks", []))
    allv = _framework(manifest, "Chassis.all_checks_verified")
    gate = _framework(manifest, "Chassis.diagnose_eq_nil_iff")
    proved = (f"<li>Every formalised check ({n} formal readings) is proved correct in Lean: a pass implies the "
              f"reading's statement about the exact geometry, over the real numbers, and a fail implies its "
              f"negation. The checks run are exactly the proved ones ({_decl(allv, 'all_checks_verified')}, by "
              f"<code>rfl</code>). Axioms used: {e(', '.join(axioms) or 'unknown')}.</li>"
              f"<li>The design passed the parser gate, whose error list is empty exactly when the design is "
              f"well-formed ({_decl(gate, 'diagnose_eq_nil_iff')}).</li>")
    reading = ("<li>Each formal statement is a reading of the rulebook text. Where the text allows more than one "
               "reading, each is checked separately and named.</li>")
    trusted = ("<li>Fusion's API and the exporter report the CAD model faithfully. They are tested against a "
               "stand-in API, and <code>fusion/FSAESelfTest</code> checks them in real Fusion.</li>"
               "<li>Lean's kernel, compiler and JSON parser.</li>"
               "<li>Input assumptions, where a result is marked as depending on one.</li>"
               "<li>That the driver template in the model sits where F.5.6.6 places it (seat back, pedals and "
               "head restraint are not in the model), and that it stands for the team's drivers (F.5.6.4). Both "
               "are listed as needing evidence.</li>"
               "<li>Measured values and margins are floating-point approximations for reading. Verdicts are "
               "exact.</li>")
    s = res.report["summary"]
    unchecked = sum(s.get(k, 0) for k in ("needs_evidence", "not_yet_formalised"))
    gaps = (f"<li>{unchecked} rules are not settled by geometry: they need evidence or are not formalised yet "
            f"(<a href=\"#catalogue\">listed below</a>). No result here covers them.</li>")
    return ("<section id=\"trust\"><h2>What this audit shows</h2><div class=\"box\"><h3>Proved</h3><ul>" + proved
            + reading + "</ul><h3>Trusted, not proved</h3><ul>" + trusted + "</ul><h3>Not covered</h3><ul>" + gaps
            + "</ul></div></section>")


def _catalogue(rules: List[dict]) -> str:
    groups = [k for k in STATUS_ORDER if k not in FORMALISED]
    out = []
    for st in groups:
        rs = [r for r in rules if r["status"] == st]
        if not rs:
            continue
        rows = "".join(f"<tr><td class=\"num\">{e(r['id'])}</td><td>{e(r['note'])}</td><td>{e(_short(r['text'], 220))}"
                       f"</td></tr>" for r in rs)
        out.append(f"<details class=\"rule\"><summary><span class=\"pill assume\">{e(STATUS_LABEL[st])}</span>"
                   f"<h3>{len(rs)} rules</h3><span class=\"summary-text\">{e(CATALOGUE_NOTE[st])}</span></summary>"
                   f"<div class=\"body\"><div class=\"tablewrap\"><table><thead><tr><th>Rule</th><th>Note</th>"
                   f"<th>Text</th></tr></thead><tbody>{rows}</tbody></table></div></div></details>")
    return ("<section id=\"catalogue\"><h2>Not checked from geometry</h2>"
            "<p class=\"note\">In the rulebook extract, but outside what the geometry can settle.</p>"
            + "".join(out) + "</section>")


def _facts(res, manifest: Optional[dict], design_text: str) -> str:
    import json as _json
    try:
        src = _json.loads(design_text).get("source", {})
    except ValueError:
        src = {}
    prov = res.provenance
    commit = prov.get("commit")
    commit_s = (commit[:12] if commit else "unknown") + (" (sources modified since this commit)" if prov.get("dirty")
                                                          else "")
    lean = (manifest or {}).get("lean", "?")
    mathlib = ((manifest or {}).get("mathlib") or "?")[:12]
    rows = [
        ("Document", src.get("document") or "(not recorded)"),
        ("Exported", f"{src.get('exportedAt') or '(not recorded)'} by {src.get('exporter') or '?'}"),
        ("design.json SHA-256", res.design_sha256),
        ("Checker", f"commit {commit_s}; Lean {lean}, Mathlib {mathlib}"),
        ("Mode", "strict: no input assumptions" if res.strict else "default: input assumptions allowed, and marked"),
        ("Checked", prov.get("checkedAt", "")),
    ]
    return "<dl class=\"facts\">" + "".join(f"<dt>{e(k)}</dt><dd class=\"{'mono' if 'SHA' in k else ''}\">{e(v)}</dd>"
                                            for k, v in rows) + "</dl>"


def render(res, manifest: Optional[dict], design_text: str) -> str:
    """The audit page for a CheckResult (from fsae_export.check)."""
    try:
        import json as _json
        doc = _json.loads(design_text).get("source", {}).get("document") or "design.json"
    except ValueError:
        doc = "design.json"
    title = f"Chassis audit: {doc}"
    if res.report is None:
        msg = "; ".join(res.rejected) or "the checker rejected the design"
        body = (f"<div class=\"verdict none\"><b>Not checked</b><span>{e(msg)}</span></div>")
        return _page(title, doc, body + _facts(res, manifest, design_text), "")
    s = res.report["summary"]
    formal = sum(s.get(k, 0) for k in FORMALISED)
    fails = len(res.failures())
    if fails:
        verdict = f"<div class=\"verdict bad\"><b>{fails} rule{' fails' if fails == 1 else 's fail'}</b>"
    else:
        verdict = "<div class=\"verdict ok\"><b>No rule fails</b>"
    verdict += (f"<span>{s.get('pass', 0)} of {formal} formalised rules pass"
                + "".join(f" · {s[k]} {STATUS_LABEL[k]}" for k in ("undetermined", "warning", "depends_on_interpretation")
                          if s.get(k)) + "</span></div>")
    chips = "<ul class=\"chips\">" + "".join(
        f"<li><a href=\"#{'s-' + k if k in FORMALISED else 'catalogue'}\">{s[k]} {e(STATUS_LABEL[k])}</a></li>"
        for k in STATUS_ORDER if s.get(k)) + "</ul>"
    warn = ""
    if res.warnings or res.export_warnings:
        items = "".join(f"<li>{e(w)}</li>" for w in res.warnings) + "".join(
            f"<li>Export warning: {e(w)}</li>" for w in res.export_warnings)
        warn = f"<div class=\"box warnbox\"><h3>Warnings</h3><ul>{items}</ul></div>"
    idx = _manifest_index(manifest)
    sections = []
    for st in FORMALISED:
        rs = res.rules(st)
        if not rs:
            continue
        sections.append(f"<section id=\"s-{st}\"><h2>{e(SECTION_TITLE[st])} ({len(rs)})</h2>"
                        f"<p class=\"note\">{e(SECTION_NOTE[st])}</p>" + "".join(_rule_card(r, idx) for r in rs)
                        + "</section>")
    head = verdict + _facts(res, manifest, design_text) + chips
    body = warn + _assumptions(res, manifest) + _trust(res, manifest) + "".join(sections) + _catalogue(res.rules())
    digest = (manifest or {}).get("sourceDigest", "")
    foot = (f"Generated by fsae_export.audit from the chassis-check report (format "
            f"{e(res.report.get('formatVersion'))}) and the proof manifest (source digest {e(digest[:16])}).")
    return _page(title, doc, head, body, foot)


def _page(title: str, doc: str, head: str, body: str, foot: str = "") -> str:
    return ("<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">"
            "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">"
            f"<title>{e(title)}</title><style>{CSS}</style></head><body><main>"
            f"<header><p class=\"eyebrow\">FSAE chassis rule audit</p><h1>{e(doc)}</h1>{head}</header>"
            f"{body}<footer>{foot}</footer></main></body></html>\n")
