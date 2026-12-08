"""Mass, weight distribution and centre of gravity of the USD 20,000 car (estimate).

    python3 examples/car-frame/mass.py

Masses: examples/parts-selection/usd-20000/parts_list.csv (mass_kg; a blank mass is an ESTIMATE
below), frame tube mass from design.json member lengths x tubes.csv kg/m. Positions: the layout box
or point that holds the part (layout.json), the wheel centres for unsprung parts, the frame
members' midpoints. Driver: E-DRV-LM 95 kg. Targets (inputs/estimates_design.csv): E-MASS 230 kg
without driver, E-WDIST 0.53 rear with driver, E-CGH 300 mm with driver. No rule is checked.
"""
import csv
import json
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
LAY = json.load(open(os.path.join(REPO, "examples", "car-layout", "layout.json")))
FRAME = json.load(open(os.path.join(HERE, "design.json")))
PARTS = list(csv.DictReader(open(os.path.join(REPO, "examples", "parts-selection", "usd-20000", "parts_list.csv"))))
TUBES = list(csv.DictReader(open(os.path.join(REPO, "inputs", "tubes.csv"))))


def box(name):
    b = LAY["boxes"][name]
    return tuple((a + c) / 2 for a, c in zip(b["min"], b["max"]))


def point(name):
    return tuple(LAY["points"][name]["at"])


W = {k: tuple(v["center"]) for k, v in LAY["wheels"].items()}
FRONT = ((W["FL"][0], 0.0, W["FL"][2]), 2)        # (centre on the axle line, number of corners)
REAR = ((W["RL"][0], 0.0, W["RL"][2]), 2)
CORNERS = ("tyre", "rim", "hub and bearing", "upright", "brake rotor", "brake caliper", "wheel centre")

# category -> where its mass sits; ESTIMATE where no box or point holds it
WHERE = {
    "engine": box("engine CBR600RR"),
    "oil system modifications": box("engine CBR600RR"),
    "differential": box("differential TRE MK2"),
    "axles and CV/tripod joints": (W["RL"][0], 0.0, W["RL"][2]),
    "sprockets and chain": tuple((a + b) / 2 for a, b in zip(point("engine output sprocket"), box("differential TRE MK2"))),
    "fuel tank, lines, regulator": box("fuel tank"),
    "fuel pump": box("fuel pump"),
    "intake with restrictor": box("intake and plenum, 20 mm restrictor"),
    "exhaust and muffler": box("exhaust silencer (right)"),
    "cooling system": box("radiator (left side pod)"),
    "ECU": box("ECU"),
    "wideband sensor": box("exhaust silencer (right)"),
    "wiring, battery, switches, sensors": box("battery"),
    "seat": box("seat Kirkey 16"),
    "harness": box("seat Kirkey 16"),
    "arm restraints": box("seat Kirkey 16"),
    "pedal assembly": box("pedal box"),
    "master cylinder": box("master cylinder (front brakes)"),
    "brake pads, lines, fittings, bias bar": box("pedal box"),
    "steering rack": box("steering rack"),
    "steering wheel, column, u-joints, quick release": tuple((a + b) / 2 for a, b in zip(point("steering wheel centre"), box("steering rack"))),
    "impact attenuator and anti-intrusion plate": box("standard impact attenuator"),
    "fire extinguishers and kill switches": point("primary master switch"),
    "bodywork": (500.0, 0.0, 400.0),                         # ESTIMATE centroid of nose and side panels
    "firewall, floor, seat mounts, shields": (250.0, 0.0, 200.0),   # ESTIMATE
    "fasteners, tabs, bearings, consumables": None,          # at the frame's centroid
    "rod ends and spherical bearings": None,                 # split front/rear at the wishbones (below)
    "damper": None,                                          # split front/rear (below)
}
NOT_ON_CAR = {"driver suit, gloves, shoes, balaclava", "helmet", "shipping and sales tax allowance",
              "spares and contingency", "tooling and jig materials", "tubes", "wet tyre", "spring"}
BLANK = {   # mass not given in the parts list: ESTIMATE (kg, whole car)
    "differential": 8.0, "rim": 4 * 2.5, "master cylinder": 2 * 0.5,
}
DRIVER = (95.0, (LAY["driver95"]["hips"][0] + 150.0, 0.0, LAY["driver95"]["hips"][1] + 120.0))   # E-DRV-LM; CG ESTIMATE
FUEL = (8.9, box("fuel tank"))   # ESTIMATE 12 L x 0.745 kg/L


def frame_items():
    N = {n["id"]: (n["x"], n["y"], n["z"]) for n in FRAME["nodes"]}
    kgm = {float(t["wall_mm"]): float(t["mass_kg_per_m"]) for t in TUBES
           if t["tier"] == "medium" and float(t["od_mm"]) == 25.4}
    out = []
    for m in FRAME["members"]:
        pts, L = [], 0.0
        for s in m["segments"]:
            a, b = N[s["from"]], N[s["to"]]
            L += math.dist(a, b)            # chord: an arc is a few mm longer
            pts += [a, b]
        c = tuple(sum(p[k] for p in pts) / len(pts) for k in range(3))
        out.append((f"frame {m['id']}", kgm[m["section"]["wall"]] * L / 1000, c))
    return out


def items():
    out = frame_items()
    fc = tuple(sum(m * c[k] for _, m, c in out) / sum(m for _, m, _ in out) for k in range(3))
    for p in PARTS:
        cat = p["category"]
        if cat in NOT_ON_CAR:
            continue
        m = float(p["mass_kg"]) if p["mass_kg"] else BLANK.get(cat)
        if m is None:
            raise SystemExit(f"no mass for {cat!r}: add an ESTIMATE to BLANK")
        if cat in CORNERS or cat in ("rod ends and spherical bearings", "damper"):
            out += [(f"{cat} (front)", m / 2, FRONT[0]), (f"{cat} (rear)", m / 2, REAR[0])]
        elif WHERE.get(cat) is None:
            out.append((cat, m, fc))
        else:
            out.append((cat, m, WHERE[cat]))
    out.append(("fuel", *FUEL))
    return out


def summary(its):
    m = sum(i[1] for i in its)
    c = tuple(sum(i[1] * i[2][k] for i in its) / m for k in range(3))
    xf, xr = W["FL"][0], W["RL"][0]
    rear = (xf - c[0]) / (xf - xr)
    return m, c, rear


if __name__ == "__main__":
    car = items()
    m0, c0, r0 = summary(car)
    m1, c1, r1 = summary(car + [("driver", *DRIVER)])
    frame_kg = sum(i[1] for i in car if i[0].startswith("frame "))
    print(f"frame tubes {frame_kg:.1f} kg; parts and fuel {m0 - frame_kg:.1f} kg")
    print(f"car without driver: {m0:.1f} kg (E-MASS 230), CG x {c0[0]:.0f} z {c0[2]:.0f}, rear {r0:.3f}")
    print(f"with 95 kg driver:  {m1:.1f} kg, CG x {c1[0]:.0f} z {c1[2]:.0f} (E-CGH 300), rear {r1:.3f} (E-WDIST 0.53)")
    print("ESTIMATE masses:", ", ".join(f"{k} {v} kg" for k, v in BLANK.items()), "| fuel", FUEL[0], "kg | driver CG")
