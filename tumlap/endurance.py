"""Simulated endurance time for one car, with tyre loads and rear-wheel drive.

    python endurance.py [car.json]

Runs a flying lap of the endurance course (start speed = end speed) and
scales it to the full event distance.
"""
import json
import math
import os
import sys
from types import SimpleNamespace

import numpy as np

from car import Car
from lap import Lap

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.join(HERE, "endurance_track_mis2024.txt")
EXAMPLE_CAR = os.path.join(HERE, "example_car.json")
TOTAL_M = 22000  # Rules D.12.2.1
G = 9.80665
# The lap must start where the car is accelerating, so that no braking zone
# crosses the start line. The lap time does not depend on which point is used.
START_M = (1614, 1620, 1630, 1640)
# Wings are not allowed, so every car has the same aerodynamics: the 2003 Monash
# car without wings, in a wind tunnel (Wordley and Saunders, SAE 2006-01-0806)
DRAG_COEFF = 0.83
FRONTAL_AREA = 0.9  # m^2
DOWNFORCE_COEFF = 0.0
# Estimates, the same for every car
DRIVELINE_EFFICIENCY = 0.9
ROLLING_RESISTANCE = 0.02  # drag force / load on the tyres
DRIVER_MARGIN = 0.5  # m/s below the cornering limit
FIXED = ("clt", "cx", "afrcar", "rear_downforce", "reff", "f_roll",
         "driver_margin")


class CombustionCar(Car):
    """TUM's car with an engine given by a torque curve."""

    def __init__(self, c):
        given = [k for k in FIXED if k in c]
        if given:
            raise ValueError(f"the same for every car: remove {', '.join(given)} from the car")
        rear = c["rear_weight"]
        axle_downforce = DOWNFORCE_COEFF * FRONTAL_AREA / 2
        # loadEff is the grip lost per 10 kN on the whole car, so a tyre
        # carrying a quarter of the load loses it four times as fast
        tyre = {
            "circ_ref": 2 * math.pi * c["rtyre"],
            "fz_0": 0.0,
            "mux": c["gripx"],
            "muy": c["gripy"],
            "dmux_dfz": -4 * c["gripx"] * c["loadEff"] / 1e4,
            "dmuy_dfz": -4 * c["gripy"] * c["loadEff"] / 1e4,
        }
        n_gears = len(c["rGearRat"])
        super().__init__(
            powertrain_type="combustion",
            pars_general={
                "lf": rear * c["wheelbase"],
                "lr": (1 - rear) * c["wheelbase"],
                "h_cog": c["h_cog"],
                "sf": c["track_front"],
                "sr": c["track_rear"],
                "m": c["mcar"],
                "f_roll": ROLLING_RESISTANCE,
                "c_w_a": DRAG_COEFF * FRONTAL_AREA,
                "c_z_a_f": axle_downforce,
                "c_z_a_r": axle_downforce,
                "g": G,
                "rho_air": c["rho"],
                "drs_factor": 0.0,
            },
            pars_engine={"topology": c["drive"]},
            pars_gearbox={
                "i_trans": 1 / np.array(c["rGearRat"], dtype=float),
                "n_shift": np.array(shift_rpm(c)) / 60,
                "e_i": np.ones(n_gears),
                "eta_g": DRIVELINE_EFFICIENCY,
            },
            pars_tires={"f": tyre, "r": dict(tyre), "tire_model_exp": 2.0},
        )
        self.rpm, self.nm = c["EngRpm"], c["EngNm"]

    def torque(self, n):
        """Engine torque [Nm] at n [1/s]; none past the rev limit."""
        rpm = 60 * n
        return float(np.interp(rpm, self.rpm, self.nm)) if rpm < self.rpm[-1] else 0.0

    # the interface TUM's solver expects from a car
    def calc_torque_distr_f_x(self, f_x, n, throttle_pos, es, em_boost_use, vel):
        needed = self.calc_m_requ(f_x=f_x, vel=vel)
        return needed, throttle_pos * min(needed, self.torque(n)), 0.0

    def power_demand_e_motor_drive(self, n, m_e_motor):
        return 0.0

    def fuel_cons(self, t_cl, n_cl, m_eng):
        return np.zeros(len(t_cl))  # fuel is not modelled

    def e_cons(self, t_cl, n_cl, m_e_motor):
        return np.zeros(len(t_cl))


def shift_rpm(c):
    """Revs at which the next gear pulls harder, per gear"""
    rpm, nm, gears = c["EngRpm"], c["EngNm"], c["rGearRat"]
    limit = rpm[-1]
    revs = np.arange(rpm[int(np.argmax(nm))], limit, 10.0)
    out = []
    for low, high in zip(gears, gears[1:]):
        better = np.interp(revs, rpm, nm) * low < \
            np.interp(revs * high / low, rpm, nm) * high
        out.append(revs[np.argmax(better)] if better.any() else limit - 50.0)
    return out + [limit - 1.0]


def solve(car, curvature, step):
    """TUM's solver on a closed track given by curvature at equal steps"""
    n = len(curvature)
    track = SimpleNamespace(
        kappa=curvature, mu=np.ones(n), vel_lim=np.full(n, np.inf),
        drs=np.zeros(n, dtype=bool), stepsize=step, no_points=n,
        no_points_cl=n + 1, pars_track={"use_pit": False})
    driver = SimpleNamespace(
        carobj=CombustionCar(car), throttle_pos=np.ones(n),
        em_boost_use=np.zeros(n, dtype=bool),
        pars_driver={"vel_subtr_corner": DRIVER_MARGIN,
                     "initial_energy": 0.0, "em_strategy": "NONE",
                     "use_recuperation": False, "use_lift_coast": False})
    lap = Lap(driver, track,
              pars_solver={"series": "FSAE", "limit_braking_weak_side": None,
                           "v_start": 8.0, "find_v_start": True},
              debug_opts={"use_print": False})
    lap.simulate_lap()
    return lap


def simulate(car, track=TRACK):
    """car: dict of vehicle parameters -> lap and event results (SI units)"""
    dist, curvature = np.loadtxt(track).T
    step = dist[1] - dist[0]
    for start in START_M:
        try:
            lap = solve(car, np.roll(curvature, -int(round(start / step))), step)
            break
        except RuntimeError as e:  # a braking zone crosses this start point
            error = e
    else:
        raise error
    lap_m = float(len(curvature) * step)
    lap_s = float(lap.t_cl[-1])
    return {
        "lap_s": lap_s,
        "lap_m": lap_m,
        "event_s": lap_s * TOTAL_M / lap_m,
        "vmax": float(lap.vel_cl.max()),
    }


if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv) > 1 else EXAMPLE_CAR
    with open(path) as f:
        r = simulate(json.load(f))
    print(f"Lap: {r['lap_s']:.3f} s over {r['lap_m']:.1f} m, "
          f"top speed {r['vmax'] * 3.6:.1f} km/h")
    print(f"Endurance ({TOTAL_M / 1000:.0f} km): {r['event_s']:.1f} s "
          f"({r['event_s'] / 60:.1f} min)")
