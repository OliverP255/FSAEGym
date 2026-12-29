"""Tests for the endurance simulator: python -m unittest test_endurance"""
import json
import math
import os
import tempfile
import unittest

import numpy as np

from endurance import EXAMPLE_CAR, TRACK, simulate

with open(EXAMPLE_CAR) as f:
    CAR = json.load(f)


class TestEndurance(unittest.TestCase):

    def test_example_car(self):
        r = simulate(CAR)
        self.assertAlmostEqual(r["lap_s"], 131.849, places=3)
        self.assertAlmostEqual(r["event_s"], 131.849 * 22000 / 2146.5, places=3)

    def test_track_closes(self):
        d, k = np.loadtxt(TRACK).T
        self.assertTrue((np.diff(d) > 0).all())
        ds = d[1] - d[0]
        heading = np.cumsum(k * ds) - k * ds / 2
        gap = math.hypot(np.sum(ds * np.cos(heading)),
                         np.sum(ds * np.sin(heading)))
        self.assertLess(gap, 1.0)

    def test_constant_circle_matches_hand_calculation(self):
        # no aero, no load sensitivity: v = sqrt(mu g R)
        car = dict(CAR, clt=0, cx=0.01, loadEff=0)
        R = 9.125  # skidpad driving line
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "circle.txt")
            d = np.arange(0, 60, 0.5)
            np.savetxt(path, np.column_stack((d, np.full(len(d), 1 / R))))
            v = simulate(car, path)["vmax"]
        self.assertAlmostEqual(v, math.sqrt(car["gripy"] * 9.80665 * R), places=2)

    def test_faster_cars_are_faster(self):
        base = simulate(CAR)["lap_s"]
        lighter = dict(CAR, mcar=CAR["mcar"] - 20)
        stronger = dict(CAR, EngNm=[1.1 * t for t in CAR["EngNm"]])
        grippier = dict(CAR, gripx=1.05 * CAR["gripx"], gripy=1.05 * CAR["gripy"])
        for car in (lighter, stronger, grippier):
            self.assertLess(simulate(car)["lap_s"], base)


if __name__ == "__main__":
    unittest.main()
