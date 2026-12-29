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
CAR = os.path.dirname(HERE)          # the folder that holds the car: car-frame, car-layout, ...
REPO = os.path.dirname(CAR)
LAY = json.load(open(os.path.join(CAR, "car-layout", "layout.json")))
FRAME = json.load(open(os.path.join(HERE, "design.json")))
PARTS = list(csv.DictReader(open(os.path.join(CAR, "parts-selection", "usd-20000", "parts_list.csv"))))
TUBES = list(csv.DictReader(open(os.path.join(REPO, "inputs", "tubes.csv"))))


def box(name):
    b = LAY["boxes"][name]
    return tuple((a + c) / 2 for a, c in zip(b["min"], b["max"]))


def role_centre(role):
    """Volume-weighted centre of every box with this role (the intake is drawn as several parts)."""
    bs = [b for b in LAY["boxes"].values() if b["role"] == role]
    vol = [math.prod(c - a for a, c in zip(b["min"], b["max"])) for b in bs]
    return tuple(sum(v * (b["min"][k] + b["max"][k]) / 2 for v, b in zip(vol, bs)) / sum(vol) for k in range(3))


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
    "intake with restrictor": role_centre("airIntake"),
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
    "firewall, floor, seat mounts, shields": (514.0, 0.0, 180.0),   # area centre of the firewall and floor closeout boxes
    "fasteners, tabs, bearings, consumables": None,          # at the frame's centroid
    "rod ends and spherical bearings": None,                 # split front/rear at the wishbones (below)
    "damper": None,                                          # one quarter at each damper box
}
NOT_ON_CAR = {"driver suit, gloves, shoes, balaclava", "helmet", "shipping and sales tax allowance",
              "spares and contingency", "tooling and jig materials", "tubes", "wet tyre", "spring"}
BLANK = {   # mass not given in the parts list: ESTIMATE (kg, whole car)
    "differential": 8.0, "rim": 4 * 2.5, "master cylinder": 2 * 0.5,
}
def driver_cg():
    """95th percentile driver's CG from body segments placed on the template (side view).
    Segment mass fractions and positions are ESTIMATE; hips, shoulders and head are layout.json's
    template; the feet are at the pedal face, 915 mm ahead of the hips (F.5.6.6)."""
    (hx, hz), sh, hd = LAY["driver95"]["hips"], LAY["driver95"]["shoulder"], LAY["driver95"]["head"]
    pedal = hx + 915
    segs = [(0.50, ((hx + sh[0]) / 2, (hz + sh[1]) / 2)),   # trunk
            (0.08, tuple(hd)),                                # head and helmet
            (0.10, (sh[0] + 300, sh[1] - 150)),               # arms, hands on the wheel
            (0.20, (hx + 220, hz + 40)),                      # thighs
            (0.09, (pedal - 330, hz + 30)),                   # shanks
            (0.03, (pedal - 60, hz + 20))]                    # feet
    return (sum(f * p[0] for f, p in segs), 0.0, sum(f * p[1] for f, p in segs))


DRIVER = (95.0, driver_cg())   # E-DRV-LM; CG ESTIMATE (segments)
FUEL = (5.9, box("fuel tank"))   # ESTIMATE full tank: 7.9 L inside the 125 x 300 x 222 box x 0.745 kg/L
ROCKER_KG = 0.3                   # ESTIMATE each: plate rocker
# The parts list's 6.0 kg closeout line holds the firewall and floor panels alone (5.9 kg from the drawn boxes: 1.0 and
# 1.2 mm aluminium). What else its name covers is added here, both ESTIMATE.
ALSO = [("chain shield", 1.3, box("chain guard")),            # 2.66 mm steel, 60 mm wide, about 1 m round the chain
        ("seat mounts", 0.5, (380.0, 0.0, 76.0))]             # four brackets on the lower tubes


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
        if cat == "damper":
            out += [(f"damper {c}", m / 4, box(f"damper {c}")) for c in ("FL", "FR", "RL", "RR")]
        elif cat == "design growth":                                             # wishbones, pushrods, rod ends
            out += [(f"{p['item']} (front)", m / 2, (FRONT[0][0], 0.0, 170.0)), (f"{p['item']} (rear)", m / 2, (REAR[0][0], 0.0, 200.0))]
        elif cat in CORNERS or cat == "rod ends and spherical bearings":
            out += [(f"{cat} (front)", m / 2, FRONT[0]), (f"{cat} (rear)", m / 2, REAR[0])]
        elif WHERE.get(cat) is None:
            out.append((cat, m, fc))
        else:
            out.append((cat, m, WHERE[cat]))
    out.append(("fuel", *FUEL))
    for c in ("FL", "FR", "RL", "RR"):     # not in the parts list: ESTIMATE
        out.append((f"rocker {c}", ROCKER_KG, box(f"rocker {c}")))
    out += ALSO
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
    print("ESTIMATE masses:", ", ".join(f"{k} {v} kg" for k, v in BLANK.items()), "| fuel", FUEL[0],
          f"kg | rockers 4 x {ROCKER_KG} kg | driver CG")
