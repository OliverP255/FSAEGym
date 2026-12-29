"""Tests for the endurance simulator: python -m unittest test_endurance"""
import json
import math
import unittest

from endurance import EXAMPLE_CAR, G, CombustionCar, simulate

with open(EXAMPLE_CAR) as f:
    CAR = json.load(f)
# no aero and no load sensitivity, so results have simple formulas
PLAIN = dict(CAR, clt=0, cx=0, loadEff=0, f_roll=0)


class TestHandCalculations(unittest.TestCase):

    def test_cornering_speed(self):
        R = 9.125  # skidpad driving line
        v = CombustionCar(PLAIN).v_max_cornering(1 / R, 1.0, 0.0)
        self.assertAlmostEqual(v, math.sqrt(PLAIN["gripy"] * G * R), places=2)

    def test_rear_wheel_traction(self):
        car, a = CombustionCar(PLAIN), 0.0
        for _ in range(200):  # load transfer depends on the acceleration
            fx_fl, fy_fl, _, fx_fr, fy_fr, _, fx_rl, fy_rl, _, fx_rr, fy_rr, _ = \
                car.tire_force_pots(0.01, a, 0.0, 1.0)
            a = car.calc_f_x_pot(fx_fl, fx_fr, fx_rl, fx_rr, fy_fl + fy_fr,
                                 fy_rl + fy_rr, 0.0, 0.0) / PLAIN["mcar"]
        mu = PLAIN["gripx"]
        hand = mu * G * PLAIN["rear_weight"] / (
            1 - mu * PLAIN["h_cog"] / PLAIN["wheelbase"])
        self.assertAlmostEqual(a, hand, places=4)

    def test_lateral_load_transfer(self):
        loads = CombustionCar(PLAIN).tire_force_pots(0.01, 0.0, G, 1.0)
        front = PLAIN["mcar"] * (1 - PLAIN["rear_weight"])
        hand = front * G * PLAIN["h_cog"] / PLAIN["track_front"]
        self.assertAlmostEqual((loads[5] - loads[2]) / 2, hand, places=3)


class TestLap(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.base = simulate(CAR)

    def test_example_car(self):
        self.assertAlmostEqual(self.base["lap_s"], 134.328, places=3)
        self.assertAlmostEqual(self.base["event_s"],
                               self.base["lap_s"] * 22000 / 2146.5, places=6)

    def test_one_kilogram_is_slower(self):
        r = simulate(dict(CAR, mcar=CAR["mcar"] + 1))
        self.assertGreater(r["lap_s"], self.base["lap_s"])

    def test_four_wheel_drive_is_faster(self):
        r = simulate(dict(CAR, drive="AWD"))
        self.assertLess(r["lap_s"], self.base["lap_s"])


if __name__ == "__main__":
    unittest.main()
