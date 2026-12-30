"""Choose a tier for every part category in inputs/ to fit a budget.

    python3 reference_car/parts-selection/select_parts.py --budget 20000 [--out DIR]

The budget is set by the user and differs between runs; nothing here assumes a value.
Only data in inputs/ is used. Choices and estimates made here are listed in the output.

Method:
  1. Start with every category at `low`.
  2. Walk UPGRADES in order. Each step moves a group of categories to a tier. Take it if
     the new total still fits the budget, otherwise skip it and try the next step.
  3. Freight and tax is not upgraded by choice. It follows spending (see freight_tier).
  4. An option that fails a rule in check_parts.py is never chosen.
"""
import argparse
import csv
import math
import os
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
CAR = os.path.dirname(HERE)          # the folder that holds the car: car-frame, car-layout, ...
REPO = os.path.dirname(CAR)
INPUTS = os.path.join(REPO, "inputs")
TIERS = ["low", "medium", "high"]

# Categories that must change tier together, because the parts only fit as a set.
GROUPS = {
    "wheels": ["rim", "tyre", "wet tyre", "wheel centre"],   # rim size must match tyre; low rims need the low centre
    "suspension": ["damper", "spring"],                       # high dampers need the high springs
    "tubes": ["tubes"],
    "engine": ["engine"],
}

# Upgrade order: a judgement for a first car with no previous car to build on.
# Finishing every dynamic event is worth more than peak performance, so risk and
# reliability come first, then the parts with the most lap time per dollar.
UPGRADES = [
    ("spares and contingency", "medium", "first car: breakages and mistakes are certain"),
    ("differential", "medium", "low option is an adapted ATV diff needing custom carriers: high risk"),
    ("ECU", "medium", "a proven tuning platform shortens engine set-up"),
    ("engine", "medium", "newer CBR600RR, priced on the listing; the F4i option is 20+ years old"),
    ("wheels", "medium", "4-lug rims need no in-house centres"),
    ("suspension", "medium", "low dampers are coil bicycle shocks of unchecked force range"),
    ("hub and bearing", "medium", "machined hubs instead of adapted used ATV hubs"),
    ("cooling system", "medium", "endurance is 22 km; overheating ends it"),
    ("brake plumbing and pads", "medium", "brake test must be passed"),
    ("fuel pump", "medium", "the car is laid out around it"),
    ("electrical package", "medium", "wiring faults are a common cause of retirement"),
    ("axles and CV/tripod joints", "medium", "drivetrain reliability"),
    ("intake with restrictor", "medium", "power under the restrictor"),
    ("upright", "medium", "mass and stiffness"),
    ("tubes", "medium", "4130 instead of DOM for the thin-wall sizes"),
    ("exhaust and muffler", "medium", "noise test must be passed"),
    ("oil system modifications", "medium", "oil surge under cornering"),
    ("pedal assembly", "medium", "bought assembly instead of fabricated"),
    ("steering column package", "medium", ""),
    ("brake rotor", "medium", ""),
    ("fuel tank and plumbing", "medium", ""),
    ("rod ends and spherical bearings", "medium", "PTFE-lined chromoly"),
    ("sprockets and chain", "medium", ""),
    ("impact attenuator and anti-intrusion plate", "medium", ""),
    ("hardware and welding consumables", "medium", ""),
    ("tooling and jig materials", "medium", ""),
    ("closeout panels", "medium", ""),
    ("bodywork", "medium", ""),
    # high tier: performance parts first
    ("suspension", "high", "Ohlins TTX25 FSAE dampers"),
    ("differential", "high", ""),
    ("wheels", "high", "13 in wheels, and the only wet tyre set"),
    ("ECU", "high", ""),
    ("upright", "high", ""),
    ("hub and bearing", "high", ""),
    ("spares and contingency", "high", ""),
]
# Categories not listed (safety equipment: every option is a rated item, so a dearer one does not
# make the car safer or faster) are upgraded last, only with budget that is left over.

# Parts the car is already drawn and checked around: leftover budget does not swap them.
HELD = {"seat", "steering rack"}    # rack: the go-kart unit that car-controls/ clamps. Seat: Kirkey 16 series: the layout's seat and its height over the side impact tube (T.1.5.1.a)

# Parts the detailed design needs beyond the quantities in inputs/ (reference_car/car-systems/systems.py). They are paid
# from the contingency line, so the total does not change. item, qty, USD each, kg each, why
CONTINGENCY = "spares and contingency"
FROM_CONTINGENCY = [
    ("Rod end / spherical bearing, carbon steel 3/8 in (8 more)", 8, 14.47, 0.06,
     "the design has 32 rod ends and 8 outboard spherical bearings; inputs/ allows for 32"),
    ("4130 5/8 in x 0.049 in link tube, 5.5 m", 1, 44.00, 2.2, "upper wishbones, pushrods, tie rods, toe links (4.8 m of tube, plus waste); price ESTIMATE"),
    ("4130 3/4 in x 0.065 in link tube, 2.7 m", 1, 27.00, 1.7, "lower wishbones, which the pushrods bend (2.4 m of tube, plus waste); price ESTIMATE"),
]
# Categories moved up a tier because the detailed design needs it; the difference is also paid from the contingency.
TIER_FROM_CONTINGENCY = {
    "tubes": ("medium", "4130: the strength of the frame at the suspension and engine mounts is calculated with it"),
    "hub and bearing": ("medium", "machined hubs on tapered roller bearings, designed in reference_car/car-corners/; the used ATV hubs fit neither the wheel nor the upright"),
    "axles and CV/tripod joints": ("high", "FSAE half shafts with tripod joints, designed in car-drivetrain/ (Taylor Race shafts and tripods, RCV outer housings)"),
}

# Short names for categories whose names in components.csv are long.
ALIASES = {
    "brake plumbing and pads": "brake pads, lines, fittings, bias bar",
    "steering column package": "steering wheel, column, u-joints, quick release",
    "fuel tank and plumbing": "fuel tank, lines, regulator",
    "electrical package": "wiring, battery, switches, sensors",
    "hardware and welding consumables": "fasteners, tabs, bearings, consumables",
    "closeout panels": "firewall, floor, seat mounts, shields",
    "tooling and jig materials": "tooling and jig materials",
}
FREIGHT = "shipping and sales tax allowance"

# Tube quantity. Estimates, stated in the output.
FRAME = os.path.join(CAR, "car-frame", "design.json")
FRAME_GROWTH = 1.0    # the car frame as drawn; mounts not yet drawn (engine, dampers, rack, attenuator) are not included
STOCK_FOR_SECTION = {(25.4, 2.413): (25.4, 2.413), (25.4, 1.651): (25.4, 1.651), (25.4, 1.245): (25.4, 1.245),
                     (25.4, 2.4): (25.4, 2.413), (25.4, 1.65): (25.4, 1.651),
                     (25.4, 1.25): (25.4, 1.245), (35.0, 1.2): (38.1, 1.245)}


def read(name):
    with open(os.path.join(INPUTS, name), newline="") as f:
        return list(csv.DictReader(f))


def frame_lengths_m():
    """Centreline length per stock size in the car frame, in metres."""
    import json
    d = json.load(open(FRAME))
    nodes = {n["id"]: (n["x"], n["y"], n["z"]) for n in d["nodes"]}
    out = Counter()
    for m in d["members"]:
        length = 0.0
        for s in m["segments"]:
            a, b = nodes[s["from"]], nodes[s["to"]]
            if s["kind"] == "line":
                length += math.dist(a, b)
            else:
                v = (s["via"]["x"], s["via"]["y"], s["via"]["z"])
                av, vb, ab = math.dist(a, v), math.dist(v, b), math.dist(a, b)
                s_ = (av + vb + ab) / 2
                area = math.sqrt(max(s_ * (s_ - av) * (s_ - vb) * (s_ - ab), 0))
                r = av * vb * ab / (4 * area)
                length += r * (2 * math.asin(min(1, av / (2 * r))) + 2 * math.asin(min(1, vb / (2 * r))))
        sec = (m["section"]["od"], m["section"]["wall"])
        out[STOCK_FOR_SECTION[sec]] += length / 1000
    return out


class Catalogue:
    def __init__(self):
        self.options = {}          # category -> tier -> list of line dicts
        waste = float(next(r["value"] for r in read("estimates_design.csv") if r["id"] == "E-WASTE"))
        self.notes = [f"Tube length: reference_car/car-frame/design.json centreline x {FRAME_GROWTH} "
                      f"x {waste} (E-WASTE). Mounts not yet drawn (engine, dampers, rack, attenuator) "
                      f"are not included: rerun after adding them."]
        for r in read("components.csv"):
            self._add(r["category"], r["tier"], r["item"], int(r["qty_per_car"]), float(r["price_usd"]),
                      float(r["mass_kg"]) if r["mass_kg"] else None)
        for r in read("wheels_tyres.csv"):
            self._add(r["type"], r["tier"], r["item"], int(r["qty_per_car"]), float(r["price_usd"]),
                      float(r["mass_kg"]) if r["mass_kg"] else None)
        for r in read("engines.csv"):
            self._add("engine", r["tier"], r["item"], 1, float(r["price_usd"]), float(r["engine_mass_kg"]))
        lengths = frame_lengths_m()
        tubes = read("tubes.csv")
        for tier in TIERS:
            for (od, wall), centre in sorted(lengths.items()):
                row = next(t for t in tubes if t["tier"] == tier and float(t["od_mm"]) == od
                           and float(t["wall_mm"]) == wall)
                metres = round(centre * FRAME_GROWTH * waste, 1)
                self._add("tubes", tier, f"{row['item']} ({metres} m)", 1,
                          round(metres * float(row["price_usd_per_m"]), 2),
                          round(centre * FRAME_GROWTH * float(row["mass_kg_per_m"]), 1))

    def _add(self, cat, tier, item, qty, price, mass):
        base = item.rsplit(" (", 1)[0] if cat == "tubes" else item
        self.options.setdefault(cat, {}).setdefault(tier, []).append(
            {"category": cat, "tier": tier, "item": item, "base": base, "qty": qty, "unit_usd": price,
             "line_usd": round(qty * price, 2), "mass_kg": None if mass is None else round(qty * mass, 2)})

    def cost(self, choice, cats=None):
        return sum(l["line_usd"] for c in (cats or choice) for l in self.options[c][choice[c]])


def freight_tier(cat, choice):
    """Freight and tax follows spending: the cheapest tier whose allowance is at least the
    low tier's ratio (low allowance / all-low parts cost) applied to the current parts cost."""
    parts = [c for c in choice if c != FREIGHT]
    all_low = {c: "low" for c in parts}
    rate = cat.options[FREIGHT]["low"][0]["line_usd"] / cat.cost(all_low)
    need = rate * cat.cost(choice, parts)
    for t in TIERS:
        if cat.options[FREIGHT][t][0]["line_usd"] >= need:
            return t
    return "high"


def failing(cat, choice, cats):
    """Rules (from check_parts.py) failed by the parts chosen for these categories."""
    return sorted({f"{l['item']}: {r}" for c in cats for l in cat.options[c][choice[c]]
                   for r in cat.fails.get((l["base"], choice[c]), [])})


def select(budget):
    import check_parts
    cat = Catalogue()
    cat.fails = {}
    for r in check_parts.checks():
        if r["verdict"] == "fail":
            cat.fails.setdefault((r["item"], r["tier"]), []).append(r["rule"])
    choice = {c: "low" for c in cat.options}
    for c, opts in cat.options.items():
        assert set(opts) == set(TIERS), f"{c}: tiers {sorted(opts)}"
    choice[FREIGHT] = freight_tier(cat, choice)
    log = []
    bad = failing(cat, choice, list(choice))
    if bad:
        raise SystemExit("low-tier parts fail the rules, fix inputs/ first: " + "; ".join(bad))
    if cat.cost(choice) > budget:
        log.append(("all low", "low", "OVER BUDGET: no selection fits", cat.cost(choice) - budget,
                    "even the cheapest option in every category is over the budget"))
    listed = {(n, t) for n, t, _ in UPGRADES}
    grouped = {c for cs in GROUPS.values() for c in cs}
    rest = [(c, t, "remaining budget") for t in ("medium", "high")
            for c in [n for n, _, _ in UPGRADES] + sorted(cat.options, key=str.lower)
            if c != FREIGHT and c not in HELD and c not in grouped - set(GROUPS) and (c, t) not in listed]
    seen = set()
    for name, tier, why in UPGRADES + rest:
        key = (GROUPS.get(name) and name) or ALIASES.get(name, name), tier
        if key in seen:
            continue
        seen.add(key)
        cats = GROUPS.get(name, [ALIASES.get(name, name)])
        for c in cats:
            assert c in cat.options, f"unknown category {c}"
        if all(TIERS.index(choice[c]) >= TIERS.index(tier) for c in cats):
            continue
        items = lambda ch: [(l["item"], l["line_usd"]) for c in cats for l in cat.options[c][ch[c]]]
        trial = dict(choice, **{c: tier for c in cats})
        if items(trial) == items(choice):
            continue   # same parts at both tiers: keep the lower label
        bad = failing(cat, trial, cats)
        if bad:
            log.append((name, tier, "skipped: fails " + "; ".join(bad), 0, why))
            continue
        trial[FREIGHT] = freight_tier(cat, trial)
        delta = cat.cost(trial) - cat.cost(choice)
        if trial[FREIGHT] != choice[FREIGHT]:
            fd = cat.cost(trial, [FREIGHT]) - cat.cost(choice, [FREIGHT])
            why = (why + "; " if why else "") + f"includes freight and tax {fd:+,.0f} (now {trial[FREIGHT]})"
        if cat.cost(trial) <= budget:
            choice = trial
            log.append((name, tier, "taken", delta, why))
        else:
            log.append((name, tier, "skipped: over budget", delta, why))
    return cat, choice, log


def write(cat, choice, log, budget, out):
    os.makedirs(out, exist_ok=True)
    final = dict(choice, **{c: t for c, (t, _) in TIER_FROM_CONTINGENCY.items() if TIERS.index(t) > TIERS.index(choice[c])})
    moved = {c: cat.cost(final, [c]) - cat.cost(choice, [c]) for c in final if final[c] != choice[c]}
    total = cat.cost(choice)
    lines = [dict(l) for c in sorted(final, key=str.lower) for l in cat.options[c][final[c]]]
    reserve = next(l for l in lines if l["category"] == CONTINGENCY)
    for item, qty, unit, kg, _ in FROM_CONTINGENCY:
        lines.append({"category": "design growth", "tier": "from contingency", "item": item, "qty": qty, "unit_usd": unit,
                      "line_usd": round(qty * unit, 2), "mass_kg": round(qty * kg, 2)})
    reserve["line_usd"] = reserve["unit_usd"] = round(reserve["line_usd"] - sum(q * u for _, q, u, _, _ in FROM_CONTINGENCY) - sum(moved.values()), 2)
    if reserve["line_usd"] < 0:
        raise SystemExit("the contingency does not cover the design growth")
    with open(os.path.join(out, "parts_list.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, ["category", "tier", "item", "qty", "unit_usd", "line_usd", "mass_kg"],
                           extrasaction="ignore", lineterminator="\n")
        w.writeheader()
        w.writerows(lines)
    car = [l for l in lines if l["mass_kg"] is not None]
    mass = sum(l["mass_kg"] for l in car)
    tiers = Counter(final.values())
    md = [f"# Parts selection for a USD {budget:,.0f} budget", "",
          "Generated by `select_parts.py` from `inputs/` only. Rerun it with the user's budget.", "",
          "| | USD |", "|---|---|",
          f"| budget | {budget:,.0f} |", f"| selected | {total:,.2f} |", f"| left | {budget - total:,.2f} |", "",
          f"Categories by tier: {', '.join(f'{t} {tiers[t]}' for t in TIERS)}. "
          f"Registration (USD 3,100) is outside the budget.", "",
          f"Mass of listed parts with a mass: {mass:.0f} kg (target E-MASS 230 kg for the whole car; "
          f"helmets and apparel have no car mass, and many lines are estimates).", "",
          "## Upgrades", "", "| step | tier | result | change USD | reason |", "|---|---|---|---|---|"]
    md += [f"| {s} | {t} | {r} | {d:+,.0f} | {why} |" for s, t, r, d, why in log]
    md += ["", "## Chosen tier per category", "", "| category | tier | USD |", "|---|---|---|"]
    md += [f"| {c} | {final[c]} | {cat.cost(final, [c]):,.2f} |" for c in sorted(final, key=str.lower)]
    md += ["", "## Paid from the contingency", "", f"USD {reserve['line_usd']:,.2f} of the contingency is left.", "",
           "| part | qty | USD | reason |", "|---|---|---|---|"]
    md += [f"| {i} | {q} | {q * u:,.2f} | {why} |" for i, q, u, _, why in FROM_CONTINGENCY]
    md += [f"| {c}: {choice[c]} to {final[c]} tier | 1 | {d:,.2f} | {TIER_FROM_CONTINGENCY[c][1]} |" for c, d in moved.items()]
    md += ["", "## Estimates and assumptions", ""] + [f"- {n}" for n in cat.notes] + [
        "- Freight and tax follows spending: the cheapest allowance at least the low tier's ratio "
        "of freight to parts cost.",
        "- Categories not in the upgrade list, including safety equipment, are upgraded only with budget left at the end.",
        "- The upgrade order is a judgement for a first car: reliability and risk first, then lap time per dollar.",
        "- Options that fail a rule in `../parts_rule_check.md` are never chosen. Parts marked 'buy' there "
        "must be bought to the stated spec; parts marked 'design' are checked at design stage.",
        "- Prices from `inputs/`; many are estimates and none include tax or shipping (covered by the allowance)."]
    with open(os.path.join(out, "selection.md"), "w") as f:
        f.write("\n".join(md) + "\n")
    return total


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--budget", type=float, required=True, help="total budget in USD, set by the user")
    p.add_argument("--out", default=None, help="output folder (default: reference_car/parts-selection/usd-<budget>)")
    a = p.parse_args()
    out = a.out or os.path.join(HERE, f"usd-{a.budget:.0f}")
    cat, choice, log = select(a.budget)
    total = write(cat, choice, log, a.budget, out)
    print(f"selected USD {total:,.2f} of {a.budget:,.0f}; wrote {out}")
    if total > a.budget:
        raise SystemExit("over budget: even the all-low selection does not fit")


if __name__ == "__main__":
    main()
