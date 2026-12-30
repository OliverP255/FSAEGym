"""Write reference_car/car-frame/suspension.json (format fsae-suspension, read by layout-check --suspension).

    python3 reference_car/car-frame/suspension_json.py

Per corner: wheel-centre heights at static, full bump and full droop (E-TRAVEL 28 mm each way, the
travel the dampers are sized for in suspension.py), the damper's eye-to-eye range, and for the front
wheels the kingpin's ground point, both ball joints, the tie rod ends, the largest steer each way,
the stop location and the design free play (steering.py). Trusted from this
model, not proved (the report says so).
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import steering as St  # noqa: E402
import suspension as S  # noqa: E402


def num(v):
    v = round(v, 6)
    return int(v) if v == int(v) else v


DRIVE = "RWD"                    # driven wheels: RWD, FWD or AWD
CHAIN_PITCH = 15.875             # 520 chain, 5/8 in pitch
CHAIN_WIDTH = 17.0               # ESTIMATE overall width of a 520 chain
CHAIN_HALF_HEIGHT = 8.0          # ESTIMATE half the plate height of a 520 chain: pitch line to the chain's outer edge
STEERING_STOPS = "rack"         # stop collars on the rack bar, set at the full-lock rack travel (steering.py)
FREE_PLAY_DEG = 3.0              # ESTIMATE design free play at the wheel: rack backlash + two u-joints (V.3.2.5 limit 7)
TEETH = {"drive": 14, "driven": 40}   # sizes on sale (inputs/README.md); the ratio is an ESTIMATE


def pitch_radius(teeth):
    return CHAIN_PITCH / (2 * math.sin(math.pi / teeth))


def chain():
    """Chain record: plane y, width, and both sprockets' centres and radii to the outer edge of the chain."""
    drive = S.LAY["points"]["engine output sprocket"]["at"]
    d = S.LAY["boxes"]["differential TRE MK2"]             # its axis stands below the wheels' (the half shafts slope up to them)
    dx, dz = ((d["min"][k] + d["max"][k]) / 2 for k in (0, 2))
    plane = drive[1]
    return {"planeY": num(plane), "widthMm": num(CHAIN_WIDTH),
            "drive": {"center": [num(c) for c in drive], "radius": num(pitch_radius(TEETH["drive"]) + CHAIN_HALF_HEIGHT),
                      "teeth": TEETH["drive"]},
            "driven": {"center": [num(dx), num(plane), num(dz)], "radius": num(pitch_radius(TEETH["driven"]) + CHAIN_HALF_HEIGHT),
                       "teeth": TEETH["driven"]}}


def corners():
    out = {}
    _, inner, outer = St.lock()
    lb, ub, _ = St.kingpin()
    t = (0 - lb[2]) / (ub[2] - lb[2])
    kp = (lb[0] + t * (ub[0] - lb[0]), lb[1] + t * (ub[1] - lb[1]))
    for pos, w in S.LAY["wheels"].items():
        z = w["center"][2]
        c = {"wheelZStatic": num(z), "wheelZFullBump": num(z + S.TRAVEL), "wheelZFullDroop": num(z - S.TRAVEL),
             "damperMinMm": num(S.DAMPER_LONG - S.DAMPER_STROKE), "damperMaxMm": num(S.DAMPER_LONG)}
        if pos in ("FL", "FR"):
            s = 1 if pos == "FL" else -1
            c["kingpinGround"] = [num(kp[0]), num(s * kp[1])]
            c["maxSteerLeftDeg"] = num(inner if pos == "FL" else outer)
            c["maxSteerRightDeg"] = num(outer if pos == "FL" else inner)
            m = lambda q: [num(q[0]), num(s * q[1]), num(q[2])]
            c["kingpinLower"], c["kingpinUpper"] = m(lb), m(ub)
            c["tieRodInner"], c["tieRodOuter"] = m(St.R_IN), m(St.arm_point())
            c["steeringStops"] = STEERING_STOPS
            c["steeringFreePlayDeg"] = num(FREE_PLAY_DEG)
        out[pos] = c
    return out


if __name__ == "__main__":
    doc = {"format": "fsae-suspension", "formatVersion": 1, "source": "suspension.py",
           "drive": DRIVE, "corners": corners(), "chain": chain()}
    path = os.path.join(HERE, "suspension.json")
    with open(path, "w") as f:
        json.dump(doc, f, indent=1)
    print("wrote", path)
    print(json.dumps(doc["corners"]["FL"]))
