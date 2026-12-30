"""Check every part option in inputs/ against the Formula SAE Rules 2027 V1.0, once, before design.

    python3 reference_car/parts-selection/check_parts.py

These are checks on the parts themselves, which do not change with the design, so they are done
here and not in Lean. Writes parts_rule_check.csv and parts_rule_check.md next to this file.

Verdicts:
  pass    the data in inputs/ shows the rule is met
  fail    the data in inputs/ shows the rule is not met: select_parts.py will not pick it
  buy     the rule sets what must be bought (a label or rating); nothing in inputs/ contradicts it,
          but the data does not prove it. Check it when buying.
  design  the rule depends on how the part is fitted or on the car's geometry: check at design
          stage (candidates for Lean checks)
Categories with no row have no rule on the part itself.
"""
import csv
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
INPUTS = os.path.join(os.path.dirname(os.path.dirname(HERE)), "inputs")
RULES = "Formula SAE Rules 2027 V1.0"

# F.3.4.1: (moment of inertia mm^4, area mm^2, OD mm, wall mm)
F341 = {"A": (11320, 173, 25.0, 2.0), "B": (8509, 114, 25.0, 1.2),
        "C": (6695, 91, 25.0, 1.2), "D": (18015, 126, 35.0, 1.2)}

# Per category: (rule, verdict, reason). Applies to every option unless ITEM overrides.
CATEGORY = {
    "harness": [
        ("T.2.2.1", "buy", "must be a 5, 6 or 7 point harness to SFI 16.1, SFI 16.5 or FIA 8853/2016"),
        ("T.2.2.2-3", "buy", "original labels with expiry no earlier than 2027"),
        ("T.2.3.2", "buy", "lap belts must have tilt lock (quick) adjusters"),
        ("T.2.3.3", "buy", "separate over-the-shoulder straps; no Y type"),
        ("T.2.3.1", "pass", "6-point, so also allowed in a reclined driving position"),
    ],
    "helmet": [("VE.3.2.1-2", "buy", "closed face with chin guard and visor, labelled to an approved standard")],
    "driver suit, gloves, shoes, balaclava": [
        ("VE.3.3", "buy", "suit SFI 3.2A/5 or 3.4/5 or FIA 8856; shoes SFI 3.3 or FIA 8856; "
                          "flame resistant gloves, balaclava and socks. Price is an estimate for such a set")],
    "arm restraints": [("VE.3.3.7.b", "pass", "SFI 3.3 certified arm restraints meet the rule")],
    "fire extinguishers and kill switches": [
        ("VE.2.3", "buy", "two hand-held extinguishers: 0.9 kg, dry chemical, gauge, rated 10BC or 1A 10BC"),
        ("T.9.3, IC.9.3", "buy", "Primary Master Switch: rotary mechanical, direct acting"),
        ("IC.9.4.1", "buy", "Cockpit Main Switch: push-pull or push-rotate, 24 mm diameter or more"),
        ("T.9.3.1, IC.9.4.2", "design", "switch locations")],
    "wiring, battery, switches, sensors": [
        ("T.3.3", "buy", "Brake Over Travel Switch: mechanical SPST, latching, analog circuit"),
        ("T.3.4", "buy", "brake light: red on black, 15 cm2 or more"),
        ("T.9.4", "buy", "inertia switch (should, for IC): resettable automotive crash sensor, 8-11 g"),
        ("T.9.2", "buy", "battery with overcurrent protection; lithium needs a rigid nonflammable or OEM case"),
        ("IC.8.1", "buy", "onboard starter (the engines' own starter)"),
        ("T.9.2.1", "design", "battery mounted below the shoulder belt mount")],
    "brake caliper": [("T.3.1.2", "design", "four calipers bought, so all four wheels can be braked")],
    "master cylinder": [
        ("T.3.1.3", "pass", "two master cylinders bought: two independent hydraulic circuits possible"),
        ("T.3.1.4", "buy", "each circuit needs its own reservoir")],
    "brake pads, lines, fittings, bias bar": [("T.3.1.7", "buy", "no unarmored plastic brake lines")],
    "pedal assembly": [("T.3.2.2", "design", "must withstand 2000 N")],
    "steering rack": [("V.3.2.5", "design", "free play under 7 degrees at the steering wheel"),
                      ("V.3.2.4", "design", "positive steering stops, on the rack or uprights")],
    "steering wheel, column, u-joints, quick release": [
        ("V.3.3.2", "buy", "quick disconnect (included in the package)"),
        ("V.3.3.4", "buy", "near circular or oval wheel, no cutouts")],
    "rod ends and spherical bearings": [("V.3.1.5", "design", "double shear or captured by a washer or head")],
    "damper": [("V.3.1.1", "design", "50 mm usable wheel travel with a driver seated: depends on motion ratio")],
    "intake with restrictor": [("IC.2.4.3", "pass", "20 mm restrictor equals the 20.0 mm gasoline maximum; "
                                                    "use 19.0 mm or less on E85"),
                               ("IC.3.3.2", "buy", "two or more throttle return springs at the throttle body")],
    "ECU": [("IC.4", "design", "if used for electronic throttle control, all of IC.4 applies; "
                               "a cable throttle avoids it")],
    "impact attenuator and anti-intrusion plate": [
        ("F.8.4.1", "buy", "an approved Standard Impact Attenuator from the event website (estimate "
                           "assumes this; a custom one needs testing)"),
        ("F.8.2.1", "buy", "plate 1.5 mm solid steel or 4.0 mm solid aluminium"),
        ("F.8.4.3", "design", "with the Standard Honeycomb, the front bulkhead needs a diagonal or X brace")],
    "sprockets and chain": [("T.5.2.7", "buy", "chain scatter shield of 2.66 mm steel, 3x chain width "
                                               "(material in closeout panels)")],
    "firewall, floor, seat mounts, shields": [("T.1.8.3", "buy", "rigid nonflammable firewall material"),
                                             ("T.1.7.3", "buy", "solid, non brittle floor closeout")],
    "exhaust and muffler": [("IC.7.5", "design", "noise test")],
    "fuel tank, lines, regulator": [("IC.5", "design", "tank mounting, filler neck, sight tube, venting")],
    "seat": [("T.1.5.1", "design", "seat position relative to the lowest structural tube")],
    "rim": [("V.4.2.1", "design", "single centre nut needs a retaining device; lug rims do not")],
    "tyre": [("V.4.3.1", "pass", "dry tyres may be any size or type")],
}
ITEM = {
    "RaceQuip SFI 16.1 6-point camlock harness": [("T.2.2.1", "pass", "6-point, SFI 16.1")],
    "Zamp RZ-18H SA2020": [("VE.3.2.2", "pass", "Snell SA2020 is on the approved list")],
    "Zamp RZ-38 SA2025": [("VE.3.2.2", "pass", "Snell SA2025 is on the approved list")],
    "Bell M.8 carbon SA2020": [("VE.3.2.2", "pass", "Snell SA2020 is on the approved list")],
    "No wet tyre set (run dry tyres only)": [("V.4.3", "pass", "wet tyres are optional ('may have')")],
    "Goodyear Eagle F1 FSAE rain 20x7-13": [("V.4.3.2", "buy", "manufacturer-moulded tread, 2.4 mm or deeper")],
    "Fabricated pedal box (materials) plus balance bar": [("T.3.2.1", "buy", "brake pedal fabricated from steel or aluminium")],
    "Wilwood floor mount triple pedal 340-12410": [("T.3.2.1", "buy", "brake pedal of steel or aluminium (confirm material)")],
    "Wilwood floor mount pedals with throttle linkage 340-12411": [("T.3.2.1", "buy", "brake pedal of steel or aluminium (confirm material)")],
    "Spring included with damper (coil or air)": [("V.3.1.1", "design", "spring is part of the damper")],
}


def read(name):
    with open(os.path.join(INPUTS, name), newline="") as f:
        return list(csv.DictReader(f))


def tube_sizes(od, wall):
    i_d = od - 2 * wall
    inertia = math.pi / 64 * (od ** 4 - i_d ** 4)
    area = math.pi / 4 * (od ** 2 - i_d ** 2)
    met = [s for s, (i, a, d, w) in F341.items() if inertia >= i and area >= a and od >= d and wall >= w]
    return met, inertia, area


def checks():
    out = []
    add = lambda f, c, item, tier, rule, v, why: out.append(
        {"file": f, "category": c, "item": item, "tier": tier, "rule": rule, "verdict": v, "reason": why})
    for r in read("engines.csv"):
        cc = float(r["displacement_cc"])
        add("engines.csv", "engine", r["item"], r["tier"], "IC.1.1.1", "pass" if cc <= 710 else "fail",
            f"four-stroke piston engine, {cc:g} cc (limit 710 cc)")
    for r in read("tubes.csv"):
        od, wall = float(r["od_mm"]), float(r["wall_mm"])
        met, inertia, area = tube_sizes(od, wall)
        claimed = r["meets_sizes"].split()
        ok = set(claimed) <= set(met)
        add("tubes.csv", "tube", r["item"], r["tier"], "F.3.4.1", "pass" if ok else "fail",
            f"{od:g} x {wall:g} mm: I {inertia:.0f} mm4, A {area:.1f} mm2, meets {' '.join(met) or 'none'}"
            f" (listed {' '.join(claimed)})")
        add("tubes.csv", "tube", r["item"], r["tier"], "F.3.4.2", "pass",
            f"{r['grade']} steel: the rule gives every steel the same properties")
    for f, catcol in (("components.csv", "category"), ("wheels_tyres.csv", "type")):
        for r in read(f):
            c = r[catcol]
            if c == "rim" and r["rim_diameter_in"]:
                d = float(r["rim_diameter_in"]) * 25.4
                add(f, c, r["item"], r["tier"], "V.4.1", "pass" if d >= 203.2 else "fail",
                    f"{d:.1f} mm diameter (minimum 203.2 mm)")
            item_rules = ITEM.get(r["item"], [])
            overridden = {rule for rule, _, _ in item_rules}
            for rule, v, why in CATEGORY.get(c, []):
                if rule not in overridden:
                    add(f, c, r["item"], r["tier"], rule, v, why)
            for rule, v, why in item_rules:
                add(f, c, r["item"], r["tier"], rule, v, why)
    return out


def main():
    rows = checks()
    with open(os.path.join(HERE, "parts_rule_check.csv"), "w", newline="") as f:
        w = csv.DictWriter(f, list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    count = lambda v: sum(r["verdict"] == v for r in rows)
    md = [f"# Parts rule check ({RULES})", "",
          "Generated by `check_parts.py`. These rules are about the parts themselves, so they are checked "
          "once here, not in Lean. Full list: `parts_rule_check.csv`.", "",
          f"{len(rows)} checks: {count('pass')} pass, {count('fail')} fail, {count('buy')} buy to spec, "
          f"{count('design')} depend on the design.", ""]
    in_cat = {}
    for r in rows:
        in_cat.setdefault(r["category"], set()).add(r["item"])
    for v, title in (("fail", "Fail"), ("pass", "Pass"), ("buy", "Buy to spec (check when buying)"),
                     ("design", "Depends on the design (check at design stage)")):
        groups = {}
        for r in rows:
            if r["verdict"] == v:
                key = (r["category"], r["rule"], r["reason"])
                groups.setdefault(key, [])
                if r["item"] not in groups[key]:
                    groups[key].append(r["item"])
        lines = []
        for (c, rule, why), items in groups.items():
            what = "all options" if set(items) == in_cat[c] and len(items) > 1 else "; ".join(items)
            lines.append(f"| {c} | {what} | {rule} | {why} |")
        md += [f"## {title}", ""]
        md += ["| category | item | rule | reason |", "|---|---|---|---|"] + lines if lines else ["None."]
        md.append("")
    with open(os.path.join(HERE, "parts_rule_check.md"), "w") as f:
        f.write("\n".join(md))
    print(f"{len(rows)} checks: {count('pass')} pass, {count('fail')} fail, {count('buy')} buy, "
          f"{count('design')} design")
    return rows


if __name__ == "__main__":
    main()
