"""The reference car as a chain of design tasks: briefs, starting files and pass conditions.

    python3 reference_car/tasks/tasks.py --start T08 DIR            # car as it stands before T08 (tasks in order)
    python3 reference_car/tasks/tasks.py --start T08 DIR --single   # finished car without T08's parts (one task alone)
    python3 reference_car/tasks/tasks.py --grade T08 DIR            # run the checkers on DIR; exit 1 if a rule due is not met
    python3 reference_car/tasks/tasks.py --write                    # replay every stage, write tasks.json and README.md

Each task owns named parts of the car's data. Every part belongs to exactly one task (checked on every run), so
the car can be taken apart and rebuilt task by task. The rules due at each task are not chosen by hand: --write
replays the reference car stage by stage and records what the Lean checkers pass.
"""
import argparse
import concurrent.futures
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
EX = os.path.dirname(HERE)
BIN = os.path.join(os.path.dirname(EX), ".lake", "build", "bin")
FILES = {"layout": "car-layout/layout.json", "frame": "car-frame/design.json",
         "suspension": "car-frame/suspension.json", "circuit": "electrical/circuit.json",
         "systems": "car-systems/systems.json"}
PARTS = "parts-selection/usd-20000/parts_list.csv"
STEER_KEYS = ("kingpinGround", "maxSteerLeftDeg", "maxSteerRightDeg", "kingpinLower", "kingpinUpper", "tieRodInner",
              "tieRodOuter", "steeringStops", "steeringFreePlayDeg")

# own: what the task adds. Keys are the kinds listed in all_parts(). "rest" takes what no other task names.
TASKS = [
 dict(id="T01", title="Choose the parts", after=[], own={"parts": ["parts_list.csv"]},
  brief="Choose one option for every part category in inputs/ so that the car costs no more than USD 20,000. First check "
        "every option against the rules that concern a part on its own, and drop those that cannot comply. Spend money where "
        "it lowers the risk of a first car not finishing. Keep contingency for parts found necessary later.",
  done=["total is USD 20,000 or less", "exactly one option per category",
        "rims, tyres, wheel centres, dampers and springs fit each other",
        "the tube quantities are estimates until T03 and T18 correct them"],
  ref="USD 19,975.45, of which USD 84 is unspent contingency (after later tasks drew on it)",
  redo="Tube lengths, rod ends, link tube and machined hubs changed this list after T03, T08, T16 and T19."),
 dict(id="T02", title="Lay out the car", after=["T01"],
  own={"wheels": ["*"], "driver": ["*"],
       "boxes": ["engine CBR600RR", "differential TRE MK2", "seat Kirkey 16", "pedal box", "battery",
                 "anti-intrusion plate 2.0 mm steel", "standard impact attenuator"],
       "points": ["engine output sprocket", "steering wheel centre", "brake light", "primary master switch"]},
  brief="Place the four wheels, the 95th percentile driver template and the large parts: engine, differential, seat, pedal "
        "box, battery, Anti Intrusion Plate and Impact Attenuator. Place the brake light, primary master switch, steering "
        "wheel centre and engine output sprocket as points. Leave room for the tank, intake, exhaust and radiator.",
  done=["the engine output sprocket and the differential line up for a chain",
        "no two parts overlap", "every size not from inputs/ is marked ESTIMATE"],
  ref="wheelbase 1840 mm, track 1296 mm front and 1256 mm rear",
  redo="The front axle moved 200 mm forward for weight on the rear wheels, the rear axle moved back 110 mm for the exhaust "
       "and then 50 mm forward for the real engine shape, and both tracks were widened for the tilt test."),
 dict(id="T03", title="Design the frame", after=["T02"], own={"members": ["rest"]},
  brief="Design the welded steel tube frame around the layout: Main Hoop, Front Hoop, Front Bulkhead, side impact structure, "
        "braces and their supports, Shoulder Harness Bar and the rear frame. Use tube sizes from the parts list. "
        "Triangulate every bay that carries load.",
  done=["torsional stiffness calculated and compared with E-TORS", "tube lengths fed back to the parts list"],
  ref="with the later tubes: 61 tubes, 34.9 kg, about 1350 N m/deg (E-TORS asks 1500)",
  redo="Hoops were widened for the cockpit templates; the nose was raised 20 mm for ground clearance under dive."),
 dict(id="T04", title="Design the suspension", after=["T03"],
  own={"members": ["RDX", "RDB_L", "RDB_R", "FRB_L", "FRB_R", "FRP_L", "FRP_R"], "boxes": [f"{p} {c}" for p in ("damper", "rocker", "damper reservoir") for c in ("FL", "FR", "RL", "RR")],
       "suspension": ["corners", "drive"], "systems": ["suspension"]},
  brief="Design double wishbones, pushrods, rockers and dampers at all four corners, with pick-ups on frame tubes. Use the "
        "chosen damper's real stroke and spring. Aim for the roll centres, camber, kingpin and caster in "
        "inputs/estimates_design.csv. Choose which wheels are driven and state it as drive in suspension.json.",
  done=["at least 50 mm of wheel travel with the driver aboard, spring sag included",
        "ball joints and their bolts fit inside the rim and can be assembled",
        "wishbone pivots leave room for the rod ends beside the tubes",
        "pushrods clear the wishbones and half shafts over the full travel",
        "the frame tubes that carry the rockers and dampers do not yield in a 3 g bump, by calculation"],
  ref="56 mm travel; roll centres 35 mm front and 55 mm rear; wheel rates 23 to 24 N/mm; 2.9 Hz",
  redo="The front lower ball joint and pivots were raised once the real rim was measured in T19."),
 dict(id="T05", title="Design the steering", after=["T04"],
  own={"boxes": ["steering rack", "steering rack pinion", "steering rack pinion shaft", "steering rack beam", "steering column",
                 "steering column support"], "steering": ["corners"], "systems": ["steering"]},
  brief="Place the steering rack, column and tie rods. Steer the front wheels to E-STEER with mechanical stops that act "
        "before anything touches. Keep the toe change over wheel travel small.",
  done=["toe change (bump steer) calculated over the full wheel travel",
        "tyres clear the frame, bodywork and links at full lock and full travel"],
  ref="28 degrees at the inner wheel, 0.2 degrees of bump steer, 59% Ackermann",
  redo="Refitted when the track changed and when the ball joint moved."),
 dict(id="T06", title="Fit and restrain the driver", after=["T05"],
  own={"members": ["ASB_X", "HRS_L", "HRS_R"], "boxes": ["head restraint"],
       "points": ["groin"] + [f"{b} belt anchor {s}" for b in ("lap", "shoulder", "anti-submarine") for s in "LR"],
       "systems": ["harness", "headRestraint", "rollBarPadding", "cockpit"],
       "fasteners": ["lap belt bolts", "seat mounting bolts", "head restraint bolts"], "brackets": ["lap belt tabs"]},
  brief="Fit the driver: pass both cockpit templates, place the harness anchors, and design the belt mounts, head restraint "
        "and its structure, and roll bar padding. Add frame tubes where the belts or head restraint need them.",
  done=["belt angles calculated for the driver template", "belt and head restraint mounts checked against the loads in the rules"],
  ref="6-point SFI 16.1 harness, seat back at 20 degrees, head restraint 12.6 mm from the helmet",
  redo="The seat clears T.1.5.1 by only 0.6 mm: measure the real seat."),
 dict(id="T07", title="Design the brakes", after=["T06"],
  own={"boxes": ["master cylinder (front brakes)", "master cylinder (rear brakes)", "brake fluid reservoir (front)",
                 "brake fluid reservoir (rear)", "master cylinder pushrod (front brakes)", "master cylinder pushrod (rear brakes)",
                 "pedal sled", "pedal rails"], "points": ["brake over travel switch"], "systems": ["brakes"],
       "fasteners": ["brake pedal pivot bolt", "balance bar pivot bolt", "master cylinder bolts", "pedal box to frame bolts",
                     "caliper mounting bolts", "brake rotor bolts"], "brackets": ["brake pedal pivot lugs"]},
  brief="Size and place the brake system: pedal, balance bar, two master cylinders with separate reservoirs, calipers and "
        "rotors, in two independent circuits. Place the brake over travel switch.",
  done=["all four wheels can lock, by calculation, with a pedal force a driver can hold",
        "pedal, mounts and lines survive the 2000 N pedal load",
        "caliper and rotor fit inside the rim, from the makers' dimensions"],
  ref="475 N on the pedal locks all four wheels at 1.53 g, with 77% front bias",
  redo="Recalculate when mass, wheelbase or caliper radius changes."),
 dict(id="T08", title="Mount the engine and drive", after=["T07"],
  own={"members": ["EMA_L", "EMA_R", "EMF_L", "EMF_R", "EMR_X", "REAR_XL"],
       "boxes": ["engine mount front L", "engine mount front R", "engine mount rear lower", "engine mount rear upper", "differential carrier L",
                 "differential carrier R", "chain guard"],
       "suspension": ["chain"], "systems": ["chainGuard"],
       "fasteners": ["engine mount bolts, rear", "engine mount bolts, front", "differential carrier bolts", "chain adjuster pinch bolts",
                     "sprocket bolts", "chain guard bolts"]},
  brief="Mount the engine and differential on the frame. Take the engine's shape and mounting points from CAD or a "
        "measurement, not a box estimate, and record which. Brace the engine bay. Design the chain drive and its guard. "
        "State both sprockets' tooth counts in suspension.json.",
  done=["the engine model clears every tube and can be put in and taken out",
        "the engine model's source and generation are recorded"],
  ref="four mounts; two crossed braces each side; 14/40 tooth chain drive with eccentric adjusters; the left differential carrier bolts to the engine, so the chain's pull does not go through the frame; guard in 2.66 mm steel (car-drivetrain/)",
  redo="Replacing the box with the real engine shape moved the rear axle and added tubes, which cost money in T01."),
 dict(id="T09", title="Design the fuel system", after=["T08"],
  own={"boxes": ["fuel tank", "fuel pump", "fuel filler neck riser", "fuel filler neck run", "fuel filler neck"],
       "systems": ["fuel"], "fasteners": ["fuel rail bolts"]},
  brief="Design the tank, filler neck, sight tube, pump and fuel rail mounting. Keep the tank inside the protected part of "
        "the frame and make it large enough for the 22 km endurance event.",
  done=["tank volume and expected fuel use stated"],
  ref="7.8 L, between the seat back firewall and the Main Hoop (car-engine/)",
  redo="The tank moved to leave room for the floor and its drain holes."),
 dict(id="T10", title="Design the intake", after=["T09"],
  own={"boxes": ["air filter", "throttle body", "restrictor", "plenum", "runners"], "systems": ["intake", "throttle"],
       "fasteners": ["intake manifold bolts"]},
  brief="Design the air intake: filter, cable operated throttle, restrictor, plenum and runners, in the order the rules "
        "allow. Keep it inside the protected envelope of the frame.",
  done=["restrictor size matches the chosen fuel"],
  ref="20 mm restrictor and 3.2 L plenum over the cam cover (car-engine/)",
  redo="The intake moved with the engine."),
 dict(id="T11", title="Design the exhaust and cooling", after=["T10"],
  own={"boxes": ["exhaust headers", "exhaust headers (merge)", "exhaust collector and link pipe", "exhaust link pipe (lateral)",
                 "exhaust link pipe (riser)", "exhaust silencer (right)", "radiator (left side pod)", "catch can coolant",
                 "catch can engine oil"],
       "points": ["exhaust outlet"], "systems": ["exhaust", "cooling"]},
  brief="Route the exhaust from the engine's ports to a legal outlet. Place the radiator and the catch cans for coolant "
        "and engine oil. Keep hot parts away from the driver, fuel, wiring and lines.",
  done=["exhaust starts at the engine's real exhaust ports", "exhaust clears the suspension over the full wheel travel"],
  ref="low on the right to a silencer above the rear suspension; radiator in the left side pod",
  redo="Forward facing headers pushed the rear of the car back; the silencer moved to clear a pushrod."),
 dict(id="T12", title="Design the firewall and floor", after=["T11"],
  own={"boxes": ["firewall seat back", "firewall shelf", "firewall main hoop", "firewall radiator wing", "firewall filler neck",
                 "firewall filler side", "firewall filler floor", "firewall upper return", "firewall upper",
                 "floor closeout (fuel bay)", "floor closeout (cockpit)", "floor closeout (footwell)"],
       "points": ["drain hole L", "drain hole R"], "systems": ["firewall"]},
  brief="Design the firewall panels between the driver and every fuel, oil, coolant and hot part, and the floor from the "
        "foot area to the firewall, with drain holes.",
  done=["no straight line runs from the driver to a fuel, oil or coolant part without meeting a panel",
        "panels clear the belts, head restraint and tubes"],
  ref="1.0 mm aluminium panels; two 28 mm drain holes",
  redo="Extended twice when lines of sight were checked, and stepped clear of the head restraint."),
 dict(id="T13", title="Design the bodywork and jacking point", after=["T12"],
  own={"boxes": ["nose cone", "side pod nose (left)", "side pod (left)", "jacking point"]
              + [f"cockpit side panel {s}" for s in "LR"]
              + [f"front body {p} ({w} front axle)" for p in ("side L", "side R", "top") for w in ("aft of", "ahead of")],
       "systems": ["jackingPoint", "pushBar"]},
  brief="Design the nose, side panels and side pod within the bodywork zones, with safe edge radii and clear of the tyres. "
        "Add the rear jacking point and the push bar.",
  done=["bodywork clears the steered tyres", "panels can be removed for inspection"],
  ref="no aerodynamic devices (E-AERO)", redo="None after it was drawn."),
 dict(id="T14", title="Design the electrical system", after=["T13"],
  own={"circuit": ["*"], "boxes": ["ECU"], "points": ["cockpit main switch", "inertia switch"], "systems": ["electrical"]},
  brief="Design the low voltage system and the Shutdown Circuit as a netlist: battery, master switches, brake over travel "
        "switch, inertia switch, relays, fuses, ECU and loads. Place the ECU and the remaining switches.",
  done=["every fuse is rated below what its wire can carry"],
  ref="12 V; cockpit switch, brake over travel switch and inertia switch in series on the run relay coil",
  redo="The cockpit switch moved outboard to clear the cockpit template."),
 dict(id="T15", title="Route the lines and wiring", after=["T14"], own={"lines": ["*"]},
  brief="Route every brake, fuel, vent, coolant, oil and cable line and the main wiring as centreline paths, with sizes, "
        "construction, fittings, clamps and firewall grommets.",
  done=["brake hoses reach at full steer and full wheel travel", "lines keep clear of the exhaust, chain and moving links"],
  ref="25 lines", redo="Brake hoses were refitted when the track changed."),
 dict(id="T16", title="Size the links and fasteners", after=["T15"],
  own={"links": ["*"], "fasteners": ["rest"], "brackets": ["suspension pick-up tabs"],
       "systems": ["frameDetails", "attenuator"]},
  brief="Calculate the load in every suspension and steering link for cornering, braking, combined and bump cases. Size the "
        "links, joints, tabs and bolts. Specify every remaining critical fastener, and the plate welds and attenuator bond.",
  done=["load cases stated: the tyre's road grip (inputs/wheels_tyres.csv, E-ROAD), 3 g bump, times 1.3",
        "yield and buckling checked for every link", "extra rod ends and tube added to the parts list"],
  ref="lowest link safety factor 1.7 (bending of the front lower wishbone tubes by the pushrod); 3/4 x 0.065 in lower wishbone tubes, 5/8 x 0.049 in for the rest, 3/8 in joints in double shear",
  redo="Recalculate when any hard point moves."),
 dict(id="T17", title="Specify wheels, equipment and markings", after=["T16"],
  own={"systems": ["wheels", "tyres", "identification", "extinguishers", "camera", "driverEquipment"]},
  brief="Specify the wheels, tyres, wheel nuts, car number and logos, fire extinguishers, camera mounts and driver equipment.",
  done=["the tyre maker's permitted pressure range is found, or recorded as missing"],
  ref="Hoosier 43100 on 7 in Keizer rims at 83 kPa; the permitted range (V.4.3.4) was never found",
  redo="The first tyre was no longer available: the new one is 49 mm taller, so the wheels, wishbone aims, brakes and uprights were redone."),
 dict(id="T18", title="Check mass, balance and stability", after=["T17"], own={"systems": ["massProperties"]},
  brief="Calculate the car's mass, weight distribution and centre of gravity from the design, with and without the driver, "
        "then the tilt angle at which it rolls over. If a target is missed, change the part of the design responsible and "
        "repeat the checks that the change affects.",
  done=["does not roll over at 60 degrees with the tallest driver and a full tank, with some allowance for mass error",
        "mass, weight split and centre of gravity compared with E-MASS, E-WDIST and E-CGH",
        "spring sag and brake balance recalculated with the final mass"],
  ref="252.5 kg (target 230); 50.5% rear and centre of gravity 326 mm high with the driver; rolls at about 62 degrees",
  redo="The tilt test failed late and widened the track. Do a rough version of this check in T02."),
 dict(id="T19", title="Design the front corner in detail", after=["T18"],
  own={"corners": ["front_corner.py", "upright_fea.py", "front_hub.step", "front_upright.step", "front_rotor.step"]},
  brief="Design the made parts of the front corner as solids: hub, upright and rotor, with the caliper bracket, around bought "
        "wheels, bearings, calipers and joints. Use makers' CAD or drawings for the bought parts. Export STEP files.",
  done=["nothing touches over full steer and full wheel travel", "bearing safety factor and hub stress calculated",
        "upright stress analysed for the T16 load cases", "parts can be made and assembled",
        "the car's data updated, and every earlier rule still passes"],
  ref="hub 0.57 kg, upright 1.86 kg, rotor 1.04 kg; tightest gap 2.4 mm (tie rod to upright)",
  redo="Not finished: welds, press fits, stud preload and fatigue are not calculated."),
 dict(id="T20", title="Finish and check the whole car", after=["T19"], own={},
  brief="Bring every file up to date with the final design: parts list, mass, loads and systems data. Run all three checkers "
        "together, fix anything that fails, and write a summary of the design, its margins and what must be settled before "
        "building.",
  done=["cost is still USD 20,000 or less", "the files agree with each other",
        "the summary lists every estimate the design depends on"],
  ref="all three checkers: no failures; only V.4.3.4 undecided", redo="None."),
]
ORDER = [t["id"] for t in TASKS]


def load():
    return {k: json.load(open(os.path.join(EX, p))) for k, p in FILES.items()}


def all_parts(car):
    """Every separately owned part of the car: kind -> names."""
    s = car["systems"]
    return {"parts": ["parts_list.csv"], "wheels": ["*"], "driver": ["*"], "circuit": ["*"], "lines": ["*"], "links": ["*"],
            "boxes": list(car["layout"]["boxes"]), "points": list(car["layout"]["points"]),
            "members": [m["id"] for m in car["frame"]["members"]], "suspension": ["corners", "chain", "drive"], "steering": ["corners"],
            "fasteners": [f["id"] for f in s["fasteners"]], "brackets": [b["id"] for b in s["brackets"]],
            "systems": [k for k, v in s.items() if isinstance(v, dict)],
            "corners": sorted(f for f in os.listdir(os.path.join(EX, "car-corners")) if f.endswith((".py", ".step")) and not f.startswith("rear_"))}    # the rear corner is not a task yet


def owners(car):
    """(kind, name) -> task id. Raises if a part has no owner, two owners, or a task names a part that is not there."""
    parts, own = all_parts(car), {}
    for t in TASKS:
        for kind, names in t["own"].items():
            for n in names:
                if n == "rest":
                    continue
                if n not in parts[kind]:
                    raise SystemExit(f"{t['id']} owns {kind} '{n}', which is not in the car")
                if (kind, n) in own:
                    raise SystemExit(f"{kind} '{n}' is owned by {own[kind, n]} and {t['id']}")
                own[kind, n] = t["id"]
    for t in TASKS:
        for kind, names in t["own"].items():
            if "rest" in names:
                own.update({(kind, n): t["id"] for n in parts[kind] if (kind, n) not in own})
    missing = [(k, n) for k in parts for n in parts[k] if (k, n) not in own]
    if missing:
        raise SystemExit(f"no task owns {missing}")
    return own


def state(car, own, done):
    """The car's files holding only the parts whose owner is in done. A file with nothing in it is left out."""
    has = lambda kind, n="*": own[kind, n] in done  # noqa: E731
    out = {}
    if has("wheels"):
        lay = dict(car["layout"])
        for kind in ("boxes", "points"):
            lay[kind] = {n: v for n, v in lay[kind].items() if has(kind, n)}
        out["layout"] = lay
    members = [m for m in car["frame"]["members"] if has("members", m["id"])]
    if "T03" in done:
        used = {s[e] for m in members for s in m["segments"] for e in ("from", "to")}
        out["frame"] = dict(car["frame"], members=members, nodes=[n for n in car["frame"]["nodes"] if n["id"] in used])
    if has("suspension", "corners"):
        sus = dict(car["suspension"])
        if not has("steering", "corners"):
            sus["corners"] = {c: {k: v for k, v in d.items() if k not in STEER_KEYS} for c, d in sus["corners"].items()}
        if not has("suspension", "chain"):
            del sus["chain"]
        out["suspension"] = sus
    if has("circuit"):
        out["circuit"] = car["circuit"]
    sysd = {}
    for k, v in car["systems"].items():
        if isinstance(v, dict):
            if has("systems", k):
                sysd[k] = v
        elif k in ("lines", "links"):
            if has(k):
                sysd[k] = v
        elif k in ("fasteners", "brackets"):
            rows = [r for r in v if has(k, r["id"])]
            if rows:
                sysd[k] = rows
        else:
            sysd[k] = v
    if any(isinstance(v, (dict, list)) for v in sysd.values()):
        out["systems"] = sysd
    return out


def write_state(st, own, done, folder):
    os.makedirs(folder, exist_ok=True)
    if os.listdir(folder):
        raise SystemExit(f"{folder} is not empty")
    for k, v in st.items():
        with open(os.path.join(folder, os.path.basename(FILES[k])), "w") as f:
            json.dump(v, f, indent=1)
    if own["parts", "parts_list.csv"] in done:
        shutil.copy(os.path.join(EX, PARTS), folder)
    for (kind, n), t in own.items():
        if kind == "corners" and t in done:
            shutil.copy(os.path.join(EX, "car-corners", n), folder)


def commands(folder):
    """The checker commands that the files in folder allow."""
    p = {k: os.path.join(folder, os.path.basename(f)) for k, f in FILES.items()}
    have = {k: f for k, f in p.items() if os.path.exists(f)}
    opt = [a for k in ("frame", "suspension") if k in have for a in (f"--{k}", have[k])]
    cmds = {}
    if "frame" in have:
        cmds["fsae-check"] = [have["frame"]]
    if "layout" in have:
        cmds["layout-check"] = [have["layout"]] + opt + (["--circuit", have["circuit"]] if "circuit" in have else [])
        if "systems" in have and "frame" in have:   # systems-check needs both
            cmds["systems-check"] = [have["systems"], "--layout", have["layout"]] + opt
    return cmds


def run(job):
    """(checker, arguments) -> rule id -> (status, some reading shown to hold)."""
    name, args = job
    r = subprocess.run([os.path.join(BIN, name), *args, "--json"], capture_output=True, text=True, timeout=600)
    try:
        rules = json.loads(r.stdout)["rules"]
    except ValueError:
        raise SystemExit(f"{name} could not read {args[0]}: {(r.stderr or r.stdout)[:500]}")
    return {x["id"]: (x["status"], any(y["verdict"] == "yes" for y in x["readings"]),
                      any(y["verdict"] == "no" for y in x["readings"])) for x in rules}


def met(res):
    """'checker rule' for each rule that passes, or that needs evidence but has a reading the checker shows to hold."""
    return {f"{c} {i}" for c, d in res.items() for i, (s, yes, no) in d.items()
            if s == "pass" or (s == "needs_evidence" and yes and not no)}


def broken(res):
    return {f"{c} {i}" for c, d in res.items() for i, (s, _, no) in d.items() if s == "fail" or no}


def replay(car, own, tmp):
    """Rules due after each task, from the reference car built up one task at a time."""
    jobs, seen, stages = {}, {}, {}
    for i, t in enumerate(ORDER):
        folder = os.path.join(tmp, t)
        write_state(state(car, own, ORDER[:i + 1]), own, ORDER[:i + 1], folder)
        stages[t] = {}
        for name, args in commands(folder).items():
            key = (name, tuple(open(a).read() if os.path.exists(a) else a for a in args))   # same files: run once
            seen.setdefault(key, (name, args))
            stages[t][name] = key
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for key, res in zip(seen, pool.map(run, seen.values())):
            jobs[key] = res
    return {t: {n: jobs[k] for n, k in st.items()} for t, st in stages.items()}


def due(results):
    """Task -> rules that become due there: met at that stage and at every later one."""
    out, prev = {}, set()
    for i, t in enumerate(ORDER):
        now = set.intersection(*(met(results[u]) for u in ORDER[i:]))
        out[t] = sorted(now - prev)
        prev |= now
    return out


def rules_text(rs):
    by = {}
    for r in rs:
        c, i = r.split(" ", 1)
        by.setdefault(c, []).append(i)
    return "; ".join(f"`{c}`: {', '.join(v)}" for c, v in by.items())


def readme(new, early):
    total = sum(map(len, new.values()))
    L = ["# The reference car as design tasks", "",
         "The design work so far, split into 20 tasks. A model that does them in order ends with a complete car that meets the "
         "same rules and budget as the reference car. It will not be an identical car: the briefs fix the kind of car, not its "
         "dimensions.", "",
         "Generated by `tasks.py`; edit that file, then run `python3 reference_car/tasks/tasks.py --write`.", "",
         "**This page shows the reference car's results, so do not give it to the model being tested.** Give it the task's brief from "
         "`tasks.json`, [FORMATS.md](FORMATS.md), the starting files, `inputs/`, `rules/`, `docs/`, `schema/` and the checkers. Hide the rest of "
         "`reference_car/`, this folder's `tasks.py` and the git history.", "",
         "## Use", "", "```bash",
         "python3 reference_car/tasks/tasks.py --start T08 car            # the car before T08, for doing the tasks in order",
         "python3 reference_car/tasks/tasks.py --start T08 car --single   # the finished car without T08's parts, for one task alone",
         "python3 reference_car/tasks/tasks.py --grade T08 car            # check against the rules due up to T08",
         "python3 reference_car/tasks/tasks.py --grade T20 car            # check against every rule: use this after --single", "```", "",
         "In order, each task starts from the model's own previous result, and `--start` is needed only to join part way. "
         "`--single` removes one subsystem from the finished car, as the benchmark document's category C does. It works for T03 to T17, "
         "each graded with `--grade T20`. Doing all 20 from an empty folder is category D.", "",
         "For the judgement tasks (category A), also hide the \"reference car\" column of `docs/rules-covered.md`.", "",
         "A task passes when every rule due so far is met, no other rule fails that the reference car did not also fail at that "
         "stage, and the \"also needed\" points hold. "
         f"The checkers decide {total} rule results over the 20 tasks. The \"also needed\" points are not graded automatically yet.",
         "", "Later tasks may change earlier parts. The real design did so often, and \"what was redone\" says where.", "",
         "## Tasks", "", "| task | what | new rules due |", "|---|---|---|"]
    L += [f"| [{t['id']}](#{t['id'].lower()}) | {t['title']} | {len(new[t['id']])} |" for t in TASKS]
    for t in TASKS:
        L += ["", f"### {t['id']}", "", f"**{t['title']}.** {t['brief']}", "", "Also needed:"]
        L += [f"- {d}" for d in t["done"]]
        own = "; ".join(f"{k}: {'all' if v == ['*'] else 'all not named by another task' if v == ['rest'] else ', '.join(v)}"
                        for k, v in t["own"].items())
        L += ["", f"- **Reference result:** {t['ref']}", f"- **What was redone:** {t['redo']}"]
        if own:
            L += [f"- **Parts of the car it adds:** {own}"]
        if new[t["id"]]:
            L += [f"- **New rules due:** {rules_text(new[t['id']])}"]
        if early[t["id"]]:
            L += [f"- **Allowed to fail for now:** {rules_text(early[t['id']])}"]
    L += ["", "## Not yet tasks", "",
          "These parts of the car are not designed in detail, so there is no reference result to compare with: rear corner; "
          "brackets as solids; intake, exhaust and cooling as real shapes; bodywork surfaces; the wiring harness.", ""]
    return "\n".join(L)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--start", nargs=2, metavar=("TASK", "DIR"))
    g.add_argument("--grade", nargs=2, metavar=("TASK", "DIR"))
    g.add_argument("--write", action="store_true")
    ap.add_argument("--single", action="store_true", help="with --start: every task done except this one")
    a = ap.parse_args()
    if (a.start or a.grade) and (a.start or a.grade)[0] not in ORDER:
        ap.error(f"the tasks are {ORDER[0]} to {ORDER[-1]}")
    if a.grade:
        task, folder = a.grade
        spec = json.load(open(os.path.join(HERE, "tasks.json")))["tasks"][:ORDER.index(task) + 1]
        cmds = commands(folder)
        with concurrent.futures.ThreadPoolExecutor(3) as pool:
            res = dict(zip(cmds, pool.map(run, cmds.items())))
        want = {r for t in spec for r in t["rulesDue"]}
        unmet, fails = sorted(want - met(res)), sorted(broken(res) - set(spec[-1]["mayFail"]))
        print(f"{task}: {len(want) - len(unmet)} of {len(want)} rules due are met; {len(fails)} fail")
        for name, rs in (("not met", unmet), ("fails", fails)):
            for r in rs:
                print(f"  {name}: {r}")
        print("Check by hand:", *(f"  - {d}" for d in spec[-1]["alsoNeeded"]), sep="\n")
        sys.exit(1 if unmet or fails else 0)
    car = load()
    own = owners(car)
    if a.start:
        task, folder = a.start
        i = ORDER.index(task)
        if a.single and not 2 <= i <= 16:
            ap.error("--single works for T03 to T17: the others remove nothing a checker reads, or the layout itself")
        done = [t for t in ORDER if t != task] if a.single else ORDER[:i]
        write_state(state(car, own, done), own, done, folder)
        print(f"{folder}: {', '.join(sorted(os.listdir(folder))) or 'empty (first task)'}")
        return
    with tempfile.TemporaryDirectory() as tmp:
        results = replay(car, own, tmp)
    new, early = due(results), {t: sorted(broken(r)) for t, r in results.items()}
    if early[ORDER[-1]]:
        raise SystemExit(f"the finished car fails {early[ORDER[-1]]}")
    spec = [dict(id=t["id"], title=t["title"], after=t["after"], brief=t["brief"], alsoNeeded=t["done"],
                 rulesDue=new[t["id"]], mayFail=early[t["id"]]) for t in TASKS]
    with open(os.path.join(HERE, "tasks.json"), "w") as f:
        json.dump({"format": "fsae-design-tasks", "formatVersion": 1, "tasks": spec}, f, indent=1)
        f.write("\n")
    with open(os.path.join(HERE, "README.md"), "w") as f:
        f.write(readme(new, early))
    for t in ORDER:
        print(t, len(new[t]), "new;", "may fail:", early[t])


if __name__ == "__main__":
    main()
