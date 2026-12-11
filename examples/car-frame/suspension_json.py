"""Write examples/car-frame/suspension.json (format fsae-suspension, read by layout-check --suspension).

    python3 examples/car-frame/suspension_json.py

Per corner: wheel-centre heights at static, full bump and full droop (E-TRAVEL 28 mm each way, the
travel the dampers are sized for in suspension.py), the damper's eye-to-eye range, and for the front
wheels the kingpin's ground point and the largest steer each way (steering.py). Trusted from this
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
        out[pos] = c
    return out


if __name__ == "__main__":
    doc = {"format": "fsae-suspension", "formatVersion": 1, "source": "suspension.py", "corners": corners()}
    path = os.path.join(HERE, "suspension.json")
    with open(path, "w") as f:
        json.dump(doc, f, indent=1)
    print("wrote", path)
    print(json.dumps(doc["corners"]["FL"]))
