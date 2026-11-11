"""Long differential fuzz: Lean checker vs Python mirror on 4,000 corrupted designs.

Run from the repository root after `lake build`:  python3 tests/python/long_fuzz.py
Prints the verdict counts and any disagreement (there should be none).
"""
import sys, copy, random, subprocess, tempfile, os, collections
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path[:0] = [os.path.join(ROOT, "fusion", "FSAEExport"), os.path.join(HERE, "fake_adsk"), HERE]
import framegen, test_lean_checker as T
from helpers import export
from jsontext import load, dump
from fsae_export.validate import validate_text
BIN = os.path.join(ROOT, ".lake", "build", "bin", "chassis-parse")
def lean_ok(text):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as f:
        f.write(text); p = f.name
    r = subprocess.run([BIN, p], capture_output=True, text=True); os.unlink(p)
    return r.returncode == 0, r.stderr
dis = []; c = collections.Counter()
sample = export(framegen.sample_frame())
JUNK = ['"', "{", "}", "[", "]", ",", ":", "0", "-", "e", "E", "1e5", "null", "true", '\\', "\\u00", "é", " ", "\t", "x", ".", "+", "\\ud800", "1e401", "\x00", "﻿"]
for seed in range(2500):
    rng = random.Random(10**6 + seed); text = sample
    for _ in range(rng.randint(1, 3)):
        i = rng.randrange(len(text)); op = rng.randrange(3); junk = rng.choice(JUNK)
        text = text[:i] + text[i+1:] if op == 0 else (text[:i] + junk + text[i:] if op == 1 else text[:i] + junk + text[i+1:])
    lo, err = lean_ok(text); d, probs = validate_text(text)
    c[(lo, d is not None)] += 1
    if lo != (d is not None): dis.append(("byte", seed, err[:300], probs[:2], text if len(text) < 300 else None))
for seed in range(150):
    rng = random.Random(2*10**6 + seed)
    base = load(export(framegen.random_frame(5000 + seed)))
    for trial in range(10):
        o = copy.deepcopy(base)
        what = [T.mutations(rng, o) for _ in range(rng.randint(1, 3))]
        text = dump(o); lo, err = lean_ok(text); d, probs = validate_text(text)
        c[(lo, d is not None)] += 1
        if lo != (d is not None): dis.append(("struct", seed, trial, what, err[:300], probs[:2]))
print(dict(c)); print("disagreements:", len(dis))
for x in dis[:10]: print(x)
sys.exit(1 if dis else 0)
