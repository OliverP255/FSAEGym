"""Brake sizing for the USD 20,000 car: can the parts-list hardware lock all four wheels (T.3.1.2.c)?

    python3 reference_car/car-frame/brakes.py

Hardware (parts list / components.csv): Wilwood GP200 calipers, 1.25 in pistons; two Wilwood
compact remote master cylinders, 0.625 in bore, one per circuit (T.3.1.3, T.3.1.4: front and rear
circuits, each with its own reservoir); fabricated pedal box with a balance bar; rotors "about 7 to
8.5 in". Car: mass, CG height and weight split from mass.py; tyre radius from layout.json; tyre grip from
inputs/wheels_tyres.csv and E-ROAD (inputs/README.md gives the formula).

Everything not in inputs/ is ESTIMATE: GP200 taken as two opposed 1.25 in pistons (one per pad),
rotor 7.0 in (the caliper then clears the 10 in rim by 9 mm; an 8 in rotor would leave almost no gap), pad friction
0.45, pedal ratio 4.8:1. Pad radius from Wilwood's drawing FL255: the piston's edge is flush with the rotor's. The pedal force to lock is the brake-test figure; T.3.2.2 (2000 N without failure) is a
strength requirement and is evidence, not computed here.
"""
import csv
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import mass as M  # noqa: E402

G = 9.81
INPUTS = os.path.join(os.path.dirname(os.path.dirname(HERE)), "inputs")
TYRE = "Hoosier FSAE 18.0x6.0-10 R20 (43100R20)"


def rows(name):
    with open(os.path.join(INPUTS, name), newline="") as f:
        return list(csv.DictReader(f))


RIG = next(r for r in rows("wheels_tyres.csv") if r["item"] == TYRE)
ROAD = float(next(r for r in rows("estimates_design.csv") if "E-ROAD" in r.values())["value"])


def grip(load, axis):
    """Friction coefficient on the road at a tyre load in N; axis x (braking, drive) or y (cornering)."""
    return ROAD * (float(RIG[f"rig_mu_{axis}"]) + float(RIG[f"rig_mu_{axis}_per_kn"]) * (load - 667) / 1000)


MU_TYRE = round(grip(667, "x"), 2)   # braking grip for all four tyres, taken at the test load; the heavier front tyres have a little less
IN = 25.4
PISTON_AREA = math.pi / 4 * (1.25 * IN) ** 2      # mm^2, per pad (components.csv: 1.25 in piston)
MC_AREA = math.pi / 4 * (0.625 * IN) ** 2         # mm^2 (components.csv: 0.625 in bore)
ROTOR_D = 7.0 * IN                 # ESTIMATE, within "about 7-8.5 in"
R_EFF = ROTOR_D / 2 - 1.25 * IN / 2   # piston centre (FL255)
MU_PAD = 0.45                      # ESTIMATE
PEDAL_ARM = 173.0                  # pedal pivot to pad centre, mm (car-assembly/parts.py draws it)
PEDAL_RATIO = 4.8                  # ESTIMATE: 36 mm from the pivot to the balance bar
DRIVER_FORCE = 500.0               # ESTIMATE pedal force a driver applies hard (not a rule value)


def car():
    its = M.items() + [("driver", *M.DRIVER)]
    m, c, rear = M.summary(its)
    wb = M.W["FL"][0] - M.W["RL"][0]
    return m, c[2], rear, wb, M.LAY["wheels"]["FL"]["radius"]


def lock():
    m, h, rear, wb, rt = car()
    w = m * G
    front_load = w * ((1 - rear) + MU_TYRE * h / wb)
    rear_load = w - front_load
    t_front = MU_TYRE * front_load * rt / 1000          # N m, both front wheels
    t_rear = MU_TYRE * rear_load * rt / 1000
    per_mpa = 2 * 2 * MU_PAD * PISTON_AREA * R_EFF / 1000   # N m per MPa, per axle (2 wheels x 2 pads)
    p_front, p_rear = t_front / per_mpa, t_rear / per_mpa   # MPa
    f_front, f_rear = p_front * MC_AREA, p_rear * MC_AREA   # N at each master cylinder
    bias = f_front / (f_front + f_rear)                    # balance bar share to the front
    pedal = (f_front + f_rear) / PEDAL_RATIO
    return dict(mass=m, cg_h=h, rear=rear, wb=wb, front_load=front_load, rear_load=rear_load,
                p_front=p_front, p_rear=p_rear, mc_front=f_front, mc_rear=f_rear, bias=bias, pedal=pedal)


if __name__ == "__main__":
    r = lock()
    print(f"car with driver {r['mass']:.1f} kg, CG height {r['cg_h']:.0f} mm, static rear {r['rear']:.3f}, wheelbase {r['wb']:.0f}")
    print(f"at {MU_TYRE} g: axle loads front {r['front_load']:.0f} N, rear {r['rear_load']:.0f} N")
    print(f"line pressure to lock: front {r['p_front']:.2f} MPa, rear {r['p_rear']:.2f} MPa")
    print(f"balance bar: {r['bias'] * 100:.0f}% front; pedal force to lock all four wheels {r['pedal']:.0f} N "
          f"(ESTIMATE driver force {DRIVER_FORCE:.0f} N: {'can' if r['pedal'] <= DRIVER_FORCE else 'cannot'} lock)")
