"""Shared pytest setup: puts the exporter, the `adsk` stand-in and the test helpers on the
import path, and provides the `lean` fixture that runs the Lean parser on a design text."""

import os
import subprocess
import sys
import tempfile

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "fusion", "FSAEExport"))
sys.path.insert(0, os.path.join(HERE, "fake_adsk"))
sys.path.insert(0, HERE)

LEAN_BIN = os.path.join(ROOT, ".lake", "build", "bin", "fsae-parse")


@pytest.fixture(scope="session")
def lean():
    """Build the Lean checker once, then return a function text -> (exit, stdout, stderr)."""
    subprocess.run(["lake", "build", "fsae-parse"], cwd=ROOT, check=True, capture_output=True)

    def run(text: str, canonical: bool = False):
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
            f.write(text)
            path = f.name
        try:
            args = [LEAN_BIN, path] + (["--canonical"] if canonical else [])
            p = subprocess.run(args, capture_output=True, text=True, timeout=120)
            return p.returncode, p.stdout, p.stderr
        finally:
            os.unlink(path)

    return run
