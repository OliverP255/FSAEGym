"""Tests for the endurance simulator: python -m unittest test_endurance"""
import json
import math
import unittest
from unittest import mock

import numpy as np

from endurance import EXAMPLE_CAR, G, CombustionCar, simulate, solve

with open(EXAMPLE_CAR) as f:
    CAR = json.load(f)
# No load sensitivity, so results have simple formulas. They need all four wheels on the ground, hence the lower muy.
PLAIN = dict(CAR, muy=1.6, dmux_dfz=0, dmuy_dfz=0)


def plain_car():
    car = CombustionCar(PLAIN)
    car.pars_general.update(c_w_a=0.0, f_roll=0.0)  # no drag or rolling resistance
    return car


class TestHandCalculations(unittest.TestCase):

    def test_cornering_speed(self):
        R = 9.125  # skidpad driving line
        v = plain_car().v_max_cornering(1 / R, 1.0, 0.0)
        self.assertAlmostEqual(v, math.sqrt(PLAIN["muy"] * G * R), places=2)

    def test_rear_wheel_traction(self):
        car, a = plain_car(), 0.0
        for _ in range(200):  # load transfer depends on the acceleration
            fx_fl, fy_fl, _, fx_fr, fy_fr, _, fx_rl, fy_rl, _, fx_rr, fy_rr, _ = \
                car.tire_force_pots(0.01, a, 0.0, 1.0)
            a = car.calc_f_x_pot(fx_fl, fx_fr, fx_rl, fx_rr, fy_fl + fy_fr,
                                 fy_rl + fy_rr, 0.0, 0.0) / PLAIN["m"]
        mu = PLAIN["mux"]
        hand = mu * G * PLAIN["rear_weight_share"] / (
            1 - mu * PLAIN["h_cog"] / PLAIN["wheelbase"])
        self.assertAlmostEqual(a, hand, places=4)

    def test_lateral_load_transfer(self):
        loads = plain_car().tire_force_pots(0.01, 0.0, G, 1.0)
        front = PLAIN["m"] * (1 - PLAIN["rear_weight_share"])
        hand = front * G * PLAIN["h_cog"] / PLAIN["sf"]
        self.assertAlmostEqual((loads[5] - loads[2]) / 2, hand, places=3)


class TestFixedValues(unittest.TestCase):

    def test_no_downforce(self):
        car = CombustionCar(CAR)
        slow, fast = (car.tire_force_pots(v, 0.0, 0.0, 1.0) for v in (1.0, 30.0))
        self.assertEqual(slow, fast)

    def test_drag(self):  # 0.5 * 1.2 * 0.83 * 0.9 * 20^2
        self.assertAlmostEqual(CombustionCar(CAR).air_res(20.0, False), 179.28)

    def test_rolling_resistance(self):  # 0.02 * 300 * 9.80665
        self.assertAlmostEqual(CombustionCar(CAR).roll_res(CAR["m"] * G), 58.84, places=2)

    def test_driver_margin(self):
        with mock.patch("endurance.Lap") as lap:
            solve(CAR, np.zeros(3), 1.0)
        driver = lap.call_args.args[0]
        self.assertEqual(driver.pars_driver["vel_subtr_corner"], 0.5)

    def test_car_cannot_set_its_own(self):
        for key in ("c_w_a", "c_z_a_f", "c_z_a_r", "rho_air", "eta_g",
                    "f_roll", "vel_subtr_corner"):
            with self.assertRaises(ValueError):
                CombustionCar(dict(CAR, **{key: 1.0}))


class TestLap(unittest.TestCase):

    @classmethod
    def setUpClass(cls):
        cls.base = simulate(CAR)

    def test_example_car(self):
        self.assertAlmostEqual(self.base["lap_s"], 136.646, places=3)
        self.assertAlmostEqual(self.base["event_s"],
                               self.base["lap_s"] * 22000 / 2146.5, places=6)

    def test_one_kilogram_is_slower(self):
        r = simulate(dict(CAR, m=CAR["m"] + 1))
        self.assertGreater(r["lap_s"], self.base["lap_s"])

    def test_four_wheel_drive_is_faster(self):
        r = simulate(dict(CAR, topology="AWD"))
        self.assertLess(r["lap_s"], self.base["lap_s"])


if __name__ == "__main__":
    unittest.main()
