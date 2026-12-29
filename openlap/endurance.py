"""Simulated endurance time for one car.

    python endurance.py [car.json]

Runs a flying lap of the endurance course (start speed = end speed) and
scales it to the full event distance.
"""
import contextlib
import io
import json
import os
import sys

import numpy as np

from AccEnvCalc import AccEnvCalc
from LapTimeSimCalc import LapTimeSimCalc

HERE = os.path.dirname(os.path.abspath(__file__))
TRACK = os.path.join(HERE, "endurance_track_mis2024.txt")
EXAMPLE_CAR = os.path.join(HERE, "example_car.json")
TOTAL_M = 22000  # Rules D.12.2.1


def simulate(car, track=TRACK):
    """car: dict of vehicle parameters -> lap and event results (SI units)"""
    with contextlib.redirect_stdout(io.StringIO()):
        envelope = AccEnvCalc(car)
        envelope.Run()
        # the first lap finds the speed at which the flying lap starts
        first = LapTimeSimCalc(track, envelope.accEnvDict, 10)
        first.Run()
        lap = LapTimeSimCalc(track, envelope.accEnvDict,
                             first.lapTimeSimDict["vxaccEnd"])
        lap.Run()
    dist = np.asarray(lap.lapTimeSimDict["dist"])
    lap_m = float(dist[-1] + dist[1] - dist[0])  # closes the loop
    lap_s = float(lap.lapTimeSimDict["laptime"])
    return {
        "lap_s": lap_s,
        "lap_m": lap_m,
        "event_s": lap_s * TOTAL_M / lap_m,
        "vmax": float(lap.lapTimeSimDict["vcarmax"]),
    }


if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv) > 1 else EXAMPLE_CAR
    with open(path) as f:
        r = simulate(json.load(f))
    print(f"Lap: {r['lap_s']:.3f} s over {r['lap_m']:.1f} m, "
          f"top speed {r['vmax'] * 3.6:.1f} km/h")
    print(f"Endurance ({TOTAL_M / 1000:.0f} km): {r['event_s']:.1f} s "
          f"({r['event_s'] / 60:.1f} min)")
