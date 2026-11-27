"""Where a rule check came from: repository, checker binary, proof manifest.

Fusion-free. Used by `check` (to stamp and sanity-check every run) and by
`tools/gen_proof_manifest.py` (to stamp the manifest), so both compute the
source digest the same way.
"""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
from typing import Dict, List, Optional

SOURCE_DIRS = ("Chassis", "ChassisProofs")
SOURCE_FILES = ("Chassis.lean", "ChassisProofs.lean", "Main.lean", "MainCheck.lean", "MainLayout.lean", "lakefile.toml",
                "lean-toolchain", "lake-manifest.json", "tools/ProofManifest.lean")


def default_repo() -> str:
    """The repository this package lives in (<repo>/fusion/FSAEExport/fsae_export),
    unless FSAE_REPO says otherwise."""
    env = os.environ.get("FSAE_REPO")
    if env:
        return os.path.abspath(env)
    here = os.path.dirname(os.path.abspath(__file__))
    return os.path.dirname(os.path.dirname(os.path.dirname(here)))


def checker_path(repo: str) -> str:
    return os.path.join(repo, ".lake", "build", "bin", "chassis-check")


def manifest_path(repo: str) -> str:
    return os.path.join(repo, "ChassisProofs", "manifest.json")


def source_files(repo: str) -> List[str]:
    files = [f for f in SOURCE_FILES if os.path.exists(os.path.join(repo, f))]
    for d in SOURCE_DIRS:
        for dirpath, _, names in os.walk(os.path.join(repo, d)):
            files += [os.path.relpath(os.path.join(dirpath, n), repo) for n in names if n.endswith(".lean")]
    return sorted(f.replace(os.sep, "/") for f in files)


def source_digest(repo: str) -> str:
    """SHA-256 over every Lean source file's path and bytes, plus the lakefile,
    toolchain and package manifest. The proof manifest records it."""
    h = hashlib.sha256()
    for rel in source_files(repo):
        with open(os.path.join(repo, rel), "rb") as f:
            data = f.read()
        h.update(rel.encode() + b"\0" + str(len(data)).encode() + b"\0" + data)
    return h.hexdigest()


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def load_manifest(repo: str) -> Optional[dict]:
    try:
        with open(manifest_path(repo), encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def _git(repo: str, *args: str) -> Optional[str]:
    git = shutil.which("git") or ("/usr/bin/git" if os.path.exists("/usr/bin/git") else None)
    if not git:
        return None
    try:
        p = subprocess.run([git, "-C", repo, *args], capture_output=True, text=True, timeout=20)
    except (OSError, subprocess.SubprocessError):
        return None
    return p.stdout if p.returncode == 0 else None


def git_info(repo: str) -> Dict[str, object]:
    """Commit of the checker sources, and whether any of them differ from it.
    Best effort: both are None when git is not available."""
    commit = _git(repo, "rev-parse", "HEAD")
    status = _git(repo, "status", "--porcelain", "--", *SOURCE_DIRS, *SOURCE_FILES)
    return {"commit": commit.strip() if commit else None,
            "dirty": (bool(status.strip()) if status is not None else None)}


def _lake() -> Optional[str]:
    lake = shutil.which("lake")
    if lake:
        return lake
    home = os.path.join(os.path.expanduser("~"), ".elan", "bin", "lake")
    return home if os.path.exists(home) else None


def checker_needs_rebuild(repo: str) -> Optional[bool]:
    """Ask Lake whether chassis-check is out of date with its sources
    (`lake build chassis-check --no-build` exits non-zero if a build is needed).
    Content-based, so touching a file does not count. None if Lake is unavailable."""
    lake = _lake()
    if not lake:
        return None
    try:
        p = subprocess.run([lake, "build", "chassis-check", "--no-build"], cwd=repo, capture_output=True,
                           text=True, timeout=120)
    except (OSError, subprocess.SubprocessError):
        return None
    return p.returncode != 0


def staleness(repo: str, manifest: Optional[dict]) -> List[str]:
    """Reasons the checker binary or the proof manifest may not match the sources."""
    out: List[str] = []
    rebuild = checker_needs_rebuild(repo)
    if rebuild is None:
        # No Lake on this machine's PATH (e.g. inside Fusion): compare file times of the
        # checker's own sources. Can only over-warn (a touched but unchanged file).
        exe = checker_path(repo)
        srcs = [os.path.join(repo, f) for f in source_files(repo)
                if f.startswith("Chassis/") or f in ("Chassis.lean", "MainCheck.lean")]
        rebuild = bool(os.path.exists(exe) and srcs and os.path.getmtime(exe) < max(map(os.path.getmtime, srcs)))
    if rebuild:
        out.append("chassis-check may be out of date with the Lean sources; run `lake build chassis-check`")
    if manifest is None:
        out.append("no proof manifest (ChassisProofs/manifest.json); run python3 tools/gen_proof_manifest.py")
    elif manifest.get("sourceDigest") != source_digest(repo):
        out.append("the proof manifest does not match the Lean sources; run python3 tools/gen_proof_manifest.py "
                   "(proof names on the audit page may be out of date)")
    return out
