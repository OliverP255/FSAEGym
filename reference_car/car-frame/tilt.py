"""Tilt test: the angle at which the car rolls over, tallest driver and full tank aboard (V.1.3.1, IN.11.2.2: not at 60 deg).

    python3 reference_car/car-frame/tilt.py

Two angles: the car as a rigid body, and with its springs. At the point of tipping the uphill wheels carry nothing and
the downhill ones about their static load (m g cos 60), so the body rises on the uphill side to full droop: the sprung
mass moves up by half the droop and rolls downhill about the roll centres. The car pivots on the line through the
downhill tyres' contact centres; the tyre's width past that line is a margin that is not counted. The other half of
IN.11, no leaks at 45 deg, is a test on the car.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mass               # noqa: E402
import suspension as S    # noqa: E402

LIMIT = 60.0


def angles(half_front=None, half_rear=None, dz=0.0):
    """(rigid, with springs) in degrees, for the worse side; dz raises the CG, to see the sensitivity."""
    hf, hr = half_front or S.AXLES["front"]["half_track"], half_rear or S.AXLES["rear"]["half_track"]
    m, c, rear = mass.summary(mass.items() + [("driver", *mass.DRIVER)])
    half, h, off = hf * (1 - rear) + hr * rear, c[2] + dz, abs(c[1])
    rigid = math.degrees(math.atan((half - off) / h))
    ride = S.ride({"front": m * (1 - rear), "rear": m * rear})
    droop = sum(min(S.TRAVEL, ride[a]["sag"]) for a in ride) / 2
    rc = sum(r["rc"] for r in S.report().values()) / 2
    un = 4 * S.UNSPRUNG
    hs = (m * h - un * S.R_TYRE) / (m - un)              # sprung mass CG height
    f = (m - un) / m
    h2 = h + f * droop / 2
    y2 = off + f * (hs - rc) * droop / (2 * half)
    return rigid, math.degrees(math.atan((half - y2) / h2))


if __name__ == "__main__":
    r, s = angles()
    print(f"track {2 * S.AXLES['front']['half_track']:.0f} front, {2 * S.AXLES['rear']['half_track']:.0f} rear: rolls at {r:.1f} deg rigid, "
          f"{s:.1f} deg with the springs (limit {LIMIT:.0f}): {'ok' if s > LIMIT else 'FAILS'}")
    print(f"with the CG 10 mm higher than estimated: {angles(dz=10.0)[1]:.1f} deg")
