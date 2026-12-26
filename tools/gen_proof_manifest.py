"""Generate FsaeProofs/manifest.json: which proof backs each rule check.

Runs tools/ProofManifest.lean (which reads the elaborated `Fsae.verified`
list) and adds:
  * the source text of every Spec, so the audit page can show what is proved;
  * `sourceDigest`, a SHA-256 over the Lean sources, lakefile and toolchain,
    so a stale manifest is detected (fsae_export.check warns, a test fails).

Usage:
  python3 tools/gen_proof_manifest.py          # regenerate
  python3 tools/gen_proof_manifest.py --check  # exit 1 if the committed file is out of date
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "fusion", "FSAEExport"))
from fsae_export.provenance import manifest_path, source_digest  # noqa: E402  (one digest for tool and checker)

OUT = manifest_path(ROOT)


def _source_text(decl: dict) -> str:
    path = os.path.join(ROOT, decl["file"])
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    return "\n".join(lines[decl["startLine"] - 1:decl["endLine"]]).rstrip()


def _mathlib_rev() -> str:
    with open(os.path.join(ROOT, "lake-manifest.json"), encoding="utf-8") as f:
        pkgs = json.load(f).get("packages", [])
    return next((p.get("rev", "") for p in pkgs if p.get("name") == "mathlib"), "")


def generate() -> dict:
    subprocess.run(["lake", "build", "FsaeProofs"], cwd=ROOT, check=True, capture_output=True)
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, "manifest.json")
        p = subprocess.run(["lake", "env", "lean", "tools/ProofManifest.lean"], cwd=ROOT,
                           env=dict(os.environ, MANIFEST_OUT=out), capture_output=True, text=True)
        if p.returncode != 0 or not os.path.exists(out):
            raise SystemExit("ProofManifest.lean failed:\n" + p.stdout + p.stderr)
        with open(out, encoding="utf-8") as f:
            m = json.load(f)
    for c in m["checks"] + m["layoutChecks"] + m["layoutFrameChecks"] + m["systemsChecks"]:
        c["spec"]["source"] = _source_text(c["spec"])
        c["spec"]["doc"] = c["spec"]["doc"].strip()
        c["theorem"]["doc"] = c["theorem"]["doc"].strip()
    for t in m["framework"]:
        t["doc"] = t["doc"].strip()
    m["mathlib"] = _mathlib_rev()
    m["sourceDigest"] = source_digest(ROOT)
    return m


def dumps(m: dict) -> str:
    return json.dumps(m, indent=1, sort_keys=True, ensure_ascii=False) + "\n"


def main(argv) -> int:
    m = generate()
    text = dumps(m)
    if "--check" in argv:
        try:
            with open(OUT, encoding="utf-8") as f:
                current = f.read()
        except FileNotFoundError:
            current = ""
        if current != text:
            print(f"{os.path.relpath(OUT, ROOT)} is out of date; run python3 tools/gen_proof_manifest.py")
            return 1
        print("proof manifest is up to date")
        return 0
    with open(OUT, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)
    print(f"wrote {os.path.relpath(OUT, ROOT)}: {len(m['checks'])} checks, digest {m['sourceDigest'][:12]}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
