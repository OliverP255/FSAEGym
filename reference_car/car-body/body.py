"""Bodywork, nose, side pod, firewalls, floor and head restraint, as parts to make.

    python3 body.py [--export]

Front body and cockpit sides: a 1.5 mm glass fibre skin that runs from tube to tube and wraps round each one, so every panel is flat
between its tubes and every edge has a tube's radius. Its sections are the hull of circles round the tubes' centres, so it follows
../car-frame/design.json. The suspension's brackets come out through openings cut round each of them; the dampers are outside.
Nose: 2 mm glass fibre over the attenuator, 40 mm radius all round its front (T.7.2.4), its skirt held behind the Anti Intrusion Plate.
Side pod: a rounded fairing ahead of the firewall's wing and a shell round the radiator behind it, louvres in its outer face, open to
the engine bay. Firewalls: 1 mm aluminium with a grommet
round every line and an opening round every frame tube, joined by riveted angles. Floor: 1.2 mm aluminium, cut to the frame's outline.
Panels are held by quarter-turn fasteners on tabs welded to the tubes.
"""
import json
import math
import os
import re
import sys

from build123d import (Align, Axis, Box, Circle, Compound, Cylinder, Plane, Polyline, Pos, Rot, Vector, export_step, extrude, fillet, loft,
                       make_face, make_hull)

HERE = os.path.dirname(os.path.abspath(__file__))
CAR = os.path.dirname(HERE)
for d in ("car-frame", "car-drivetrain", "car-suspension"):
    sys.path.insert(0, os.path.join(CAR, d))
import drivetrain as D  # noqa: E402
import suspension_parts as SP  # noqa: E402

LAYOUT = json.load(open(os.path.join(CAR, "car-layout", "layout.json")))
LINES = json.load(open(os.path.join(CAR, "car-systems", "systems.json")))["lines"]
BOX = LAYOUT["boxes"]
MIN = (Align.CENTER, Align.CENTER, Align.MIN)
GAP, SKIN = 14.2, 1.5                                     # skin's inside from a tube's centre, and its thickness
STEP = (1110.0, 1132.0, 496.0)                            # the hood's step: its top and foot along the car, and the level part's height
JOINT = 1150.0                                            # the front body splits just behind the front axle's plane, x 1160, where the height limit starts
HOOP, BULKHEAD = 900.0, 1637.0
RADIUS = 40.0                                             # nose, all round its front


def block(lo, hi):
    return Pos(*[(a + b) / 2 for a, b in zip(lo, hi)]) * Box(*[b - a for a, b in zip(lo, hi)])


def on_tube(name, x):
    a, b = D.frame_line(name)
    return a + (b - a) * ((x - a.X) / (b.X - a.X))


# ------------------------------------------------------------------ skin over the frame
def section(x, tubes, r):
    """The hull of circles round the tubes at one x, both sides of the car, as a face."""
    at = Plane((x, 0, 0), x_dir=(0, 1, 0), z_dir=(1, 0, 0))
    pts = [on_tube(t, x) for t in tubes]
    return at * make_hull([e for p in pts for s in (-1, 1) for e in (Pos(s * p.Y, p.Z) * Circle(r)).edges()])


def skin(x0, x1, tubes):
    outer = loft([section(x0, tubes, GAP + SKIN), section(x1, tubes, GAP + SKIN)], ruled=True)
    return outer - loft([section(x0, tubes, GAP), section(x1, tubes, GAP)], ruled=True)


FRONT = ("FBS_L_L", "FBS_U_L", "FHB_L")


def openings():
    """Solids that the front skin is cut by: room for each suspension bracket, the tie rods and the brake hoses."""
    out = []
    names = [n for n in SP.FRAME_TABS if n.startswith("front")]
    for n in names:
        b = SP.inner_bracket(n).bounding_box()
        out.append(("bracket", (b.min.X - 5, b.min.Y - 40, b.min.Z - 5), (b.max.X + 5, b.max.Y + 10, b.max.Z + 5)))
    for f in (SP.front_rocker_mount, SP.front_damper_mount):
        solids = sorted(f().solids(), key=lambda s: -s.volume)
        for s in solids[:1 if f is SP.front_rocker_mount else 2]:
            b = s.bounding_box()
            if f is SP.front_damper_mount and s is solids[1]:
                out.append(("rod", s))
            else:
                out.append(("bracket", (b.min.X - 5, b.min.Y - 5, b.min.Z - 5), (b.max.X + 5, b.max.Y + 5, b.max.Z + 5)))
    a, b, _ = SP.link("front tie rod")
    u = (b - a).normalized()
    out.append(("bracket", tuple(a + u * 25 - Vector(22, 0, 20)), tuple(a + u * 85 + Vector(22, 0, 24))))
    return out


def cutters(x0, x1):
    out = []
    for kind, *g in openings():
        if kind == "bracket":
            lo, hi = g
            if hi[0] < x0 or lo[0] > x1:
                continue
            c = block(lo, hi)
            c = fillet(c.edges().filter_by(Axis.Y), 6)
        else:
            s = g[0]
            b = s.bounding_box()
            if b.max.X < x0 or b.min.X > x1:
                continue
            c = grown(s)
        out += [c, c.mirror(Plane.XZ)]
    a, b = D.frame_line("FRB_L")                            # the rocker's brace goes through the hood
    if x0 < a.X < x1:
        c = D.bar(a, b, 12.7 + 5)
        out += [c, c.mirror(Plane.XZ)]
    for k in LINES:
        if k["id"].startswith("brake front") and k["id"].endswith("hose"):
            p, q = [Vector(*v) for v in k["path"][:2]]
            out.append(D.bar(p, q, k["odMm"] / 2 + 3))
    return out


def grown(rod):
    """A cylinder 5 mm clear of a round strut."""
    f = max((f for f in rod.faces() if f.geom_type.name == "CYLINDER"), key=lambda f: f.area)
    ax = f.axis_of_rotation
    c, u = Vector(*ax.position), Vector(*ax.direction)
    ts = [(Vector(*v) - c).dot(u) for v in rod.vertices()]
    return D.bar(c + u * (min(ts) - 12), c + u * (max(ts) + 12), 15.875 / 2 + 5)


def below(x0, z0, x1, z1):
    """Everything under a plane that is level across the car."""
    pts = [(x0 - 60, z0 - 60 * (z1 - z0) / (x1 - x0)), (x1 + 60, z1 + 60 * (z1 - z0) / (x1 - x0)), (x1 + 60, -200), (x0 - 60, -200)]
    return D.plate(make_face(Polyline(*pts, close=True)), -500, 500)


def on_brace(a, b, x):
    return a + (b - a) * ((x - a.X) / (b.X - a.X))


def hood(t):
    """Everything under the hood, its surface moved in by t. Ahead of the front axle bodywork may be 500 mm high at most (T.7.7.1.b),
    so the hood leaves the Front Hoop Braces, comes down over 40 mm radii and runs level until the braces have come down to it."""
    (xa, xb, z), za = STEP, 640.0
    r = GAP + SKIN - t
    n = math.hypot(za - z, xb - xa)
    nx, nz = (za - z) / n, (xb - xa) / n                   # the step's normal
    slope = (za - z) / (xb - xa)
    foot = xb + (t - t * nz) / slope - t * nx              # where the moved step meets the moved level part
    a, b = D.frame_line("FHB_L")
    fall = (a.Z - b.Z) / (b.X - a.X)

    def crown(x):                                          # the surface over the braces, 0.2 mm down so that the cut is clean
        return a.Z - (x - a.X) * fall + r * math.hypot(1, fall) - 0.2
    c = xb - t * nx - t * nz / slope                       # crown(x) = z - (x - c) * slope
    crest = (crown(0) - z - c * slope) / (fall - slope)
    pts = [(700.0, crown(700.0)), (crest, crown(crest)), (foot, z - t), (1700.0, z - t), (1700.0, -100.0), (700.0, -100.0)]
    face = make_face(Polyline(*pts, close=True))
    for x, q, rad in ((crest, crown(crest), RADIUS - t), (foot, z - t, RADIUS + t)):
        face = fillet(min(face.vertices(), key=lambda v: abs(v.X - x) + abs(v.Y - q)), rad)
    s = D.plate(face, -400, 400)
    return loft([section(HOOP, FRONT, r), section(BULKHEAD, FRONT, r)], ruled=True) & s


def front_body():
    """{layout name: solid}: each half is one hood with its two cheeks, and a side panel on each side, split along the upper support tube."""
    out = {}
    shell = hood(0.0) - hood(SKIN)
    for k in (-1, 1):                                      # the Front Hoop Braces come out through the step
        a, b = D.frame_line("FHB_L" if k > 0 else "FHB_R")
        shell -= D.bar(on_brace(a, b, STEP[0] - 25), on_brace(a, b, 1500.0), D.TUBE_R + 1.5)
    for tag, x0, x1 in (("aft of", HOOP + 14.0, JOINT), ("ahead of", JOINT, BULKHEAD)):
        s = (shell & block((x0, -500, -200), (x1, 500, 900))) - below(HOOP, on_tube("FBS_L_L", HOOP).Z - 7, BULKHEAD, on_tube("FBS_L_L", BULKHEAD).Z - 7)
        for c in cutters(x0, x1):
            s -= c
        a, b = on_tube("FBS_U_L", x0), on_tube("FBS_U_L", x1)
        split = below(x0, a.Z - 6, x1, b.Z - 6)
        low, top = s & split, s - split
        out[f"front body top ({tag} front axle)"] = [q for q in top.solids() if q.volume > 500]
        for side, k in (("L", 1), ("R", -1)):
            out[f"front body side {side} ({tag} front axle)"] = [q for q in low.solids() if q.volume > 500 and q.center().Y * k > 0]
    # joint strips behind the split, and the two corners of the Front Hoop outside the cheeks, closed by flat plates
    strip = inner_strip(JOINT - 20, JOINT + 9)
    for q in strip:
        c = q.center()
        z = on_tube("FBS_U_L", JOINT).Z - 6
        name = f"front body side {'L' if c.Y > 0 else 'R'} (aft of front axle)" if c.Z < z - 1 else "front body top (aft of front axle)"
        out[name].append(q)
    out["front body top (aft of front axle)"] += hoop_corners()
    return {n: Compound(children=v) for n, v in out.items()}


def inner_strip(x0, x1):
    """The joggled lap under the joint between the two halves."""
    outer = loft([section(x0, FRONT, GAP - 0.05), section(x1, FRONT, GAP - 0.05)], ruled=True)
    s = outer - loft([section(x0, FRONT, GAP - 1.25), section(x1, FRONT, GAP - 1.25)], ruled=True)
    s -= below(HOOP, on_tube("FBS_L_L", HOOP).Z - 7, BULKHEAD, on_tube("FBS_L_L", BULKHEAD).Z - 7)
    for t in FRONT:
        for n in (t, t[:-1] + "R"):
            a, b = D.frame_line(n)
            s -= D.bar(a, b, 12.75)
    for c in cutters(x0, x1):
        s -= c
    z = on_tube("FBS_U_L", JOINT).Z - 6
    lower, upper = s & block((x0, -500, -200), (x1, 500, z - 0.5)), s & block((x0, -500, z + 0.5), (x1, 500, 900))
    return [q for part in (lower, upper) for q in part.solids() if q.volume > 100]


def hoop_corners():
    """The Front Hoop stands wider than the cheeks at its shoulders: one flat plate each side, ahead of the hoop, closes that corner."""
    x = HOOP + 12.75
    at = Plane((x, 0, 0), x_dir=(0, 1, 0), z_dir=(1, 0, 0))
    ring = [on_tube("FBS_U_L", HOOP), Vector(HOOP, 255, 620), Vector(HOOP, 175, 700)]
    face = make_hull([e for p in ring for e in (Pos(p.Y, p.Z) * Circle(10.0)).edges()])
    plate = at * extrude(face, 1.2)
    plate -= loft([section(HOOP, FRONT, GAP - 1.0), section(HOOP + 40, FRONT, GAP - 1.0)], ruled=True)
    for n in ("FHG_L", "FHB_L", "FBS_U_L"):
        a, b = D.frame_line(n)
        plate -= D.bar(a, b, 13.0)
    q = [s for s in plate.solids() if s.volume > 200]
    return q + [s.mirror(Plane.XZ) for s in q]


def cockpit_side(side):
    """From the lower to the upper side impact tube, over the top of the upper one, Main Hoop to Front Hoop."""
    x0, x1 = 14.0, HOOP + 14.0
    tubes = ("SIL_L", "SIU_L")
    s = skin(x0, x1, tubes)
    s -= below(0.0, on_tube("SIL_L", 0).Z - 7, HOOP, on_tube("SIL_L", HOOP).Z - 7)
    a, b = on_tube("SIU_L", x0 - 1), on_tube("SIU_L", x1 + 1)
    inner = extrude(make_face(Polyline((a.X, a.Y - 4), (b.X, b.Y - 4), (b.X, -500), (a.X, -500), close=True)), 800)
    s = max((s - inner).solids(), key=lambda q: q.volume)
    s -= block((HOOP - D.TUBE_R - 1.0, 0, 340), (HOOP + 30, 270, 400))                                    # the Front Hoop rises through its rear edge
    s = max(s.solids(), key=lambda q: q.volume)
    return s if side == "L" else s.mirror(Plane.XZ)


# ------------------------------------------------------------------ nose
def rounded(x, w, z0, z1, r):
    at = Plane((x, 0, 0), x_dir=(0, 1, 0), z_dir=(1, 0, 0))
    return at * make_hull([e for y in (-w + r, w - r) for z in (z0 + r, z1 - r) for e in (Pos(y, z) * Circle(r)).edges()])


NOSE = ((1622.0, 1652.0, 1850.0, 1892.0), 122.0, (93.0, 268.0))      # skirt's edge, plate's front, last section and tip; half width and heights at the front


def nose_solid(t):
    """The nose, shrunk by t on every side: the skirt follows the body, then a straight loft to the front, whose edge is a 40 mm radius."""
    (xs, x0, x1, x2), w, (z0, z1) = NOSE
    r = GAP + SKIN + 0.4 + 2.0 - t
    skirt = loft([section(xs - (1 if t else 0), FRONT, r), section(BULKHEAD, FRONT, r)], ruled=True)
    p, q = on_tube("FBS_L_L", BULKHEAD), on_tube("FBS_U_L", BULKHEAD)
    base = (p.Y + r, p.Z - r, q.Z + r)
    mid = extrude(rounded(BULKHEAD, base[0], base[1], base[2], r), x0 - BULKHEAD)
    body = loft([rounded(x0, base[0], base[1], base[2], r), rounded(x1, w - t, z0 + t, z1 - t, RADIUS + 4 - t)], ruled=True)
    tip = extrude(rounded(x1, w - t, z0 + t, z1 - t, RADIUS + 4 - t), x2 - t - x1)
    tip = fillet(tip.edges().filter_by(lambda e: abs(e.center().X - (x2 - t)) < 1e-3 and e.bounding_box().size.X < 1e-3), RADIUS - t)
    return skirt + mid + body + tip


def nose():
    s = nose_solid(0.0) - nose_solid(2.0)
    s = max(s.solids(), key=lambda q: q.volume)
    return Compound(children=[s, *[q for sgn in (-1, 1) for z in (150.0, 360.0) for q in quarter_turn((1629.0, sgn * (on_tube("FBS_U_L", 1629).Y + GAP + SKIN + 2.4), z), (0, sgn, 0))]])


def quarter_turn(at, out, grip=4.0):
    """A quarter-turn fastener: its head outside a panel, its stud and receptacle inside."""
    pl = Plane(at, z_dir=out)
    head = pl * (Cylinder(7.5, 1.6, align=MIN) - Pos(0, 0, 1.0) * Box(9, 1.6, 2, align=MIN))
    stud = pl * Pos(0, 0, -grip - 4) * Cylinder(2.8, grip + 4, align=MIN)
    clip = pl * Pos(0, 0, -grip - 3.0) * (Cylinder(6.0, 1.0, align=MIN) - Cylinder(2.8, 5))
    return [*(head + stud).solids(), *clip.solids()]


# ------------------------------------------------------------------ side pod
def side_pod():
    """A 2 mm shell behind the firewall's wing, louvres in its outer face, open inboard to the engine bay. Its top comes down over a
    38 mm radius to below the top of the fairing ahead of it."""
    b = BOX["side pod (left)"]
    lo, hi = b["min"], b["max"]

    def shell(t):
        s = block((lo[0] + t, lo[1] - (20 if t else 0), lo[2] + t), (hi[0] + (20 if t else 0), hi[1] - t, hi[2] - t))
        if not t:
            s = fillet(s.edges().filter_by(Axis.Y).filter_by(lambda e: abs(e.center().X - hi[0]) < 1 and e.center().Z > hi[2] - 1), 38.0)
        else:                                              # the inside keeps its opening at the front and comes down with the outside
            s -= D.plate(make_face(Polyline((hi[0] - 38, hi[2] - t), (hi[0] - 19, hi[2] - 7.1), (hi[0] - 6, hi[2] - 21), (hi[0] - 1, hi[2] - 40), (hi[0] + 30, hi[2] - 40), (hi[0] + 30, hi[2] + 5), (hi[0] - 38, hi[2] + 5), close=True)), 200, 600)
        s = fillet(s.edges().filter_by(Axis.Z).filter_by(lambda e: abs(e.center().X - lo[0] - t) < 1 and abs(e.center().Y - hi[1] + t) < 1), 25.0 - t)
        rim = s.edges().filter_by(Axis.X).filter_by(lambda e: abs(e.center().Y - hi[1] + t) < 1 and e.length > 200)
        return fillet(rim, 20.0 - t)
    s = shell(0.0) - shell(2.0)
    x0, x1, z0, z1 = lo[0] + 45, hi[0] - 45, lo[2] + 45, hi[2] - 55
    n = 6
    pitch = (x1 - x0) / n
    slats = []
    for k in range(n):
        a = x0 + k * pitch
        cut = block((a + 6, hi[1] - 8, z0), (a + pitch - 6, hi[1] + 5, z1))
        s -= fillet(cut.edges().filter_by(Axis.Y), 5)
        slat = extrude(make_face(Polyline((a + pitch - 7, hi[1] - 0.6), (a + 14, hi[1] - 12.0), (a + 14, hi[1] - 13.6), (a + pitch - 4.5, hi[1] - 1.9), close=True)), z1 - z0 + 8)
        slats.append(Pos(0, 0, z0 - 4) * slat)
    for q in slats:
        s += q
    s = max(s.solids(), key=lambda q: q.volume)
    for k in LINES:                                        # hoses through the shell
        if k["id"] in ("fuel tank vent",):
            for p, q in zip(k["path"], k["path"][1:]):
                s -= D.bar(p, q, k["odMm"] / 2 + 2)
    s = max(s.solids(), key=lambda q: q.volume)
    flange = [block((x, lo[1], z), (x + 24, lo[1] + 1.5, z + 18)) for x in (-380.0, -46.0) for z in (lo[2] + 2.1, hi[2] - 20.1)]
    return Compound(children=[s, *flange])


def pod_fairing():
    """The side pod's front, ahead of the firewall's wing and bolted to it: 38 mm radii along its front's top, side and bottom (T.7.2.4)."""
    b = BOX["side pod nose (left)"]
    lo, hi = b["min"], b["max"]

    def solid(t):
        s = block((lo[0] - (5 if t else 0), lo[1] + t, lo[2] + t), (hi[0] - t, hi[1] - t, hi[2] - t))
        front = [e for e in s.edges() if abs(e.center().X - hi[0] + t) < 1e-3 and e.center().Y > lo[1] + t + 1]
        return fillet(front, 38.0 - t)
    s = solid(0.0) - solid(2.0)
    tabs = []
    for z in (lo[2] + 60, hi[2] - 60):
        t = block((lo[0], hi[1] - 22, z - 10), (lo[0] + 1.5, hi[1] - 1.9, z + 10)) - D.bar((lo[0] - 5, hi[1] - 11, z), (lo[0] + 5, hi[1] - 11, z), 2.6)
        tabs.append(t)
    for t in tabs:
        s += t
    return max(s.solids(), key=lambda q: q.volume)


# ------------------------------------------------------------------ firewalls and floor
def circles(name):
    """Holes of one firewall panel: [(u, v, radius of the hole, the line's diameter and path or None, the name of the line or
    tube)], u and v its two in-plane axes."""
    b = BOX[name]
    k = min(range(3), key=lambda i: b["max"][i] - b["min"][i])
    u, v = [i for i in range(3) if i != k]
    mid = (b["min"][k] + b["max"][k]) / 2
    out = []
    for ln in LINES:
        for p, q in zip(ln["path"], ln["path"][1:]):
            if (p[k] - mid) * (q[k] - mid) < 0:
                t = (mid - p[k]) / (q[k] - p[k])
                c = [p[i] + t * (q[i] - p[i]) for i in range(3)]
                if b["min"][u] < c[u] < b["max"][u] and b["min"][v] < c[v] < b["max"][v]:
                    slope = abs(q[k] - p[k]) / math.dist(p, q)
                    r = ln["odMm"] / 2 / slope
                    out.append((c[u], c[v], r + 3.0, ln["odMm"], ln["path"], "line " + ln["id"]))
    for m in D.FRAME["members"]:
        at = {n["id"]: (n["x"], n["y"], n["z"]) for n in D.FRAME["nodes"]}
        for g in m["segments"]:
            p, q = at[g["from"]], at[g["to"]]
            if abs(q[k] - p[k]) < 1:                       # runs along the panel
                continue
            t = (mid - p[k]) / (q[k] - p[k])
            if -0.02 < t < 1.02:
                c = [p[i] + t * (q[i] - p[i]) for i in range(3)]
                r = m["section"]["od"] / 2 / (abs(q[k] - p[k]) / math.dist(p, q)) + 1.5
                off = [c[i] - min(max(c[i], b["min"][i]), b["max"][i]) for i in (u, v)]
                far = math.hypot(*off)
                if far < r - 1.5:                          # the tube itself reaches the panel
                    out.append((c[u], c[v], r, None, (Vector(*p), Vector(*q), m["section"]["od"]), "frame " + m["id"]))
                elif far < r:                              # it passes just off the edge: no hole, but a bead of sealant
                    out.append((c[u], c[v], r - 1.5, None, (Vector(*p), Vector(*q), m["section"]["od"]), None))
    return k, u, v, mid, out


def tubes_near(c, reach):
    """[(end, end, diameter)] of the frame's straight tubes within `reach` of a point."""
    at = {n["id"]: Vector(n["x"], n["y"], n["z"]) for n in D.FRAME["nodes"]}
    out = []
    for m in D.FRAME["members"]:
        for g in m["segments"]:
            p, q = at[g["from"]], at[g["to"]]
            t = min(1.0, max(0.0, (c - p).dot(q - p) / (q - p).dot(q - p)))
            if (p + (q - p) * t - c).length < reach:
                out.append((p, q, m["section"]["od"]))
    return out


def firewall(name):
    """(the panel with its holes, a rubber grommet for each hole that a line passes)."""
    b = BOX[name]
    k, u, v, mid, holes = circles(name)
    s = block(b["min"], b["max"])
    axis = Vector(*[1 if i == k else 0 for i in range(3)])
    rubber = []
    for cu, cv, r, od, path, _ in holes:
        c = [0, 0, 0]
        c[k], c[u], c[v] = mid, cu, cv
        c = Vector(*c)
        s -= D.bar(c - axis * 10, c + axis * 10, r)
        if od:
            g = D.bar(c - axis * 3.5, c + axis * 3.5, r + 2.5) - (D.bar(c - axis * 0.55, c + axis * 0.55, r + 5) - D.bar(c - axis, c + axis, r - 0.05))
            for p, q in zip(path, path[1:]):               # the line may bend near the panel
                g -= D.bar(p, q, od / 2 + 0.05)
            rubber += g.solids()
        else:                                              # a bead of fire sealant round a frame tube, both sides of the panel
            g = D.bar(c - axis * 3.5, c + axis * 3.5, r + 2.5) - (D.bar(c - axis * 0.55, c + axis * 0.55, r + 5) - D.bar(c - axis, c + axis, r - 0.05))
            for p, q, d in tubes_near(c, 80.0):
                g -= D.bar(p, q, d / 2 + 0.05)
            g &= block([t - (4 if i == k else 0) for i, t in enumerate(b["min"])], [t + (4 if i == k else 0) for i, t in enumerate(b["max"])])
            rubber += [q for q in g.solids() if q.volume > 5]
    return max(s.solids(), key=lambda q: q.volume), rubber


def solid_cells(name):
    """(boxes wholly inside a flat panel, that fill it but for the square round each hole; [(that square, what passes through it)])."""
    b = BOX[name]
    k, u, v, _, holes = circles(name)
    holes = [h for h in holes if h[-1]]
    lo, hi = b["min"], b["max"]

    def spread(u0, u1, v0, v1):
        p, q = list(lo), list(hi)
        p[u], q[u], p[v], q[v] = u0, u1, v0, v1
        return tuple(p), tuple(q)

    def bite(cu, cv, r):
        """The smallest rectangle round the part of a hole that is on the panel."""
        out = []
        for c, l, h, o in ((cu, lo[u], hi[u], cv - min(max(cv, lo[v]), hi[v])), (cv, lo[v], hi[v], cu - min(max(cu, lo[u]), hi[u]))):
            half = math.sqrt(max(r * r - o * o, 0.0))
            out += [max(l, c - half), min(h, c + half)]
        return tuple(out)
    squares = [bite(*h[:3]) for h in holes]
    us, vs = (sorted({lo[i], hi[i], *[q[j] for q in squares for j in js]}) for i, js in ((u, (0, 1)), (v, (2, 3))))
    rows = []                                              # [v from, v to, [runs of u that are solid there]]
    for v0, v1 in zip(vs, vs[1:]):
        runs = []
        for u0, u1 in zip(us, us[1:]):
            if any(a < (u0 + u1) / 2 < c and d < (v0 + v1) / 2 < e for a, c, d, e in squares):
                continue
            if runs and runs[-1][1] == u0:
                runs[-1] = (runs[-1][0], u1)
            else:
                runs.append((u0, u1))
        if rows and rows[-1][2] == runs:
            rows[-1][1] = v1
        else:
            rows.append([v0, v1, runs])
    return [spread(*r, v0, v1) for v0, v1, runs in rows for r in runs], [(spread(*q), h[-1]) for q, h in zip(squares, holes)]


FIREWALLS = [n for n, b in BOX.items() if b["role"] == "firewall"]
FLOORS = [n for n, b in BOX.items() if b["role"] == "floorCloseout"]


def half_width(x):
    """The floor's half width: the outside of the lower frame tubes and 2 mm."""
    x = max(-21.0, min(BULKHEAD, x))
    n = "FBS_L_L" if x > HOOP else "SIL_L"
    y = on_tube(n, max(x, 0.0)).Y if x > 0 else 305.0
    return y + D.TUBE_R + 1.0


def floor(name):
    """A sheet under the frame, cut to the frame's outline, with the drain holes; the footwell's rises with the lower support tubes."""
    b = BOX[name]
    (x0, _, z0), (x1, _, z1) = b["min"], b["max"]
    xs = sorted({x0, x1, *[x for x in (0.0, HOOP, BULKHEAD) if x0 < x < x1]})
    plan = make_face(Polyline(*[(x, half_width(x)) for x in xs], *[(x, -half_width(x)) for x in reversed(xs)], close=True))
    if z1 - z0 < 2:
        s = Pos(0, 0, z0) * extrude(plan, z1 - z0)
    else:
        side = D.plate(make_face(Polyline((x0, z0), (x1, z1 - 1.2), (x1, z1), (x0, z0 + 1.2), close=True)), -400, 400)
        s = side & extrude(plan, 200)
        s = max(s.solids(), key=lambda q: q.volume)
    for p in LAYOUT["points"].values():
        if p.get("role") == "drainHole" and x0 < p["at"][0] < x1:
            s -= Pos(p["at"][0], p["at"][1], z0) * Cylinder(drain_radius(p), 20)
    return s


def drain_radius(p):
    return (p.get("diameterMm") or 25.0) / 2


def floor_cells(name):
    b = BOX[name]
    (x0, _, z0), (x1, _, z1) = b["min"], b["max"]
    if z1 - z0 < 2:                                        # flat: strips across the car, each as wide as its narrow end, round the drain holes
        drains = [(p["at"][0], p["at"][1], drain_radius(p)) for p in LAYOUT["points"].values() if p.get("role") == "drainHole" and x0 < p["at"][0] < x1]
        cuts = {x0, x1, *[x for x in (0.0,) if x0 < x < x1], *[q for x, _, r in drains for q in (x - r, x + r)]}
        cuts = sorted(cuts | {x for x in range(math.ceil(x0), int(x1), 50)})
        out = []
        for a, b in zip(cuts, cuts[1:]):
            w = min(half_width(a), half_width(b)) - 0.01
            edges = [-w, *[q for x, y, r in sorted(drains, key=lambda d: d[1]) if x - r < (a + b) / 2 < x + r for q in (y - r, y + r)], w]
            out += [((a, c, z0), (b, d, z1)) for c, d in zip(edges[::2], edges[1::2])]
        return out
    n = 40
    rise, step = (z1 - z0 - 1.2) / n, (x1 - x0) / n
    return [((x0 + i * step, -w, z0 + (i + 1) * rise), (x0 + (i + 1) * step, w, z0 + 1.2 + i * rise))
            for i in range(n) for w in [min(half_width(x0 + i * step), half_width(x0 + (i + 1) * step)) - 0.01]]


def joint_angles():
    """1.2 mm aluminium angles, 15 mm legs, riveted behind the joints of the firewall panels and to the floor."""
    seat, shelf, main = BOX["firewall seat back"], BOX["firewall shelf"], BOX["firewall main hoop"]
    t, w = 1.2, 15.0
    out = []

    def angle(x, z, dx, dz, y0, y1, holes=()):
        """Corner at (x, z), one leg along x by dx, one along z by dz."""
        a = block((min(x, x + dx), y0, min(z, z + math.copysign(t, dz))), (max(x, x + dx), y1, max(z, z + math.copysign(t, dz))))
        a += block((min(x, x + math.copysign(t, dx)), y0, min(z, z + dz)), (max(x, x + math.copysign(t, dx)), y1, max(z, z + dz)))
        out.append(a)
    xs, zs = seat["min"][0] - 0.05, shelf["min"][2] - 0.05
    angle(xs, zs, -w, -w, -255.0, 255.0)                                                    # seat back to shelf
    angle(xs, BOX["floor closeout (fuel bay)"]["max"][2] + 0.05, -w, w, -240.0, 240.0)       # seat back to floor
    xm = main["max"][0] + 0.05
    angle(xm, BOX["floor closeout (fuel bay)"]["max"][2] + 0.05, 7.0, 9.0, -240.0, 240.0)       # main panel to floor, ahead of it, short of the hoop's base
    ret, up = BOX["firewall upper return"], BOX["firewall upper"]
    angle(ret["min"][0] + 1.05, ret["max"][2] + 0.05, w, w, -200.0, 200.0)                  # return to the upper strip
    angle(main["min"][0] - 0.05, ret["min"][2] - 0.05, -w, -w, -200.0, 200.0)               # main panel to return
    return Compound(children=out)


# ------------------------------------------------------------------ head restraint
def head_restraint():
    """{name: solid}: the CONFOR pad in its cover, its 3 mm plate, and four split clamps on the restraint's struts."""
    b = BOX["head restraint"]
    lo, hi = b["min"], b["max"]
    pad = block(lo, hi)
    pad = fillet(pad.edges().filter_by(Axis.X), 8.0)
    pad = fillet(pad.edges().filter_by(lambda e: abs(e.center().X - hi[0]) < 1e-3), 6.0)
    ys = D.frame_line("HRS_L")[0].Y
    z0, z1 = lo[2], hi[2]
    xp = lo[0]
    plate = block((xp - 3, -ys - 8, z0), (xp - 0.05, ys + 8, z1))
    plate = fillet(plate.edges().filter_by(Axis.X), 12.0) - Pos(xp, 0, (z0 + z1) / 2) * Rot(0, 90, 0) * Cylinder(10.0, 20)      # the 20 mm hole through which the foam is inspected
    clamps, bolts = [], []
    for s in (-1, 1):
        for z in (z0 + 35, z1 - 35):
            c = Plane((0, s * ys, z), z_dir=(0, 0, 1))
            ring_ = c * (Cylinder(15.7, 16) - Cylinder(12.75, 40))
            tab = block((-15.95, s * ys - 26, z - 8), (-12.9, s * ys + 26, z + 8)) + block((-15.95, s * ys - 10, z - 8), (-10.0, s * ys + 10, z + 8))
            q = (ring_ + tab) - c * Cylinder(12.75, 40) - block((-60, -400, 0), (-15.95, 400, 2000))
            for k in (-1, 1):
                y = s * ys + k * 21.0
                hole = D.bar((-40, y, z), (10, y, z), 2.6)
                q -= hole
                if abs(y) < ys + 8 - 5:
                    plate -= hole
                    bolts += D.bolt(5.0, (-12.85, y, z), (-26.0, y, z), (xp - 3.05, y, z))
            clamps.append(max(q.solids(), key=lambda t: t.volume))
    return {"head restraint": pad, "head restraint plate": Compound(children=[*plate.solids(), *clamps, *bolts])}


def intrusion_plate():
    """The 2 mm steel plate, its corners rounded to the bulkhead tubes' outside, welded round its edge."""
    b = BOX["anti-intrusion plate 2.0 mm steel"]
    s = block(b["min"], b["max"])
    return fillet(s.edges().filter_by(Axis.X), D.TUBE_R)


def plate_cells():
    (x0, y0, z0), (x1, y1, z1) = BOX["anti-intrusion plate 2.0 mm steel"]["min"], BOX["anti-intrusion plate 2.0 mm steel"]["max"]
    r = D.TUBE_R
    return [((x0, y0 + r, z0), (x1, y1 - r, z1)), ((x0, y0, z0 + r), (x1, y0 + r, z1 - r)), ((x0, y1 - r, z0 + r), (x1, y1, z1 - r))]


# ------------------------------------------------------------------ all
def fasteners():
    """Quarter-turn fasteners along the panels' tubes, each on a 1.5 mm tab welded to the tube."""
    out = []

    def one(tube, x, along, normal):
        """Beside a tube at x: `along` leads from the tube over the panel, `normal` points out of the car."""
        c = on_tube(tube, x)
        for s in (1, -1):
            m = lambda v: Vector(v.X, s * v.Y, v.Z)      # noqa: E731
            a, n = m(along).normalized(), m(normal).normalized()
            p = m(c)
            tab = Plane(p + a * 22 + n * (GAP - 0.85), z_dir=n, x_dir=a) * Box(30, 18, 1.5)
            u, v = D.frame_line(tube)
            tab -= D.bar(m(u), m(v), 12.72)
            q = quarter_turn(tuple(p + a * 28 + n * (GAP + SKIN + 0.02)), tuple(n))
            tab -= Plane(p + a * 28 + n * GAP, z_dir=n) * Cylinder(3.0, 10)
            out.append(max(tab.solids(), key=lambda t: t.volume))
            out.extend(q)
    for x in (120.0, 450.0, 800.0):
        d = on_tube("SIL_L", HOOP) - on_tube("SIL_L", 0)
        n = Vector(d.Y, -d.X, 0)
        n = n if n.Y > 0 else -n
        one("SIL_L", x, Vector(0, 0, 1), n)
        one("SIU_L", x, Vector(0, 0, -1), n)
    d = on_tube("FBS_L_L", BULKHEAD) - on_tube("FBS_L_L", HOOP)
    n = Vector(d.Y, -d.X, 0)
    n = n if n.Y > 0 else -n
    for x in (1022.0, 1120.0, 1200.0, 1518.0):
        one("FBS_L_L", x, Vector(0, 0, 1), n)
    for x in (1030.0, 1100.0, 1590.0):
        one("FBS_U_L", x, Vector(0, 0, -1), n)
    a, b = D.frame_line("FHB_L")
    f = (b - a).normalized()
    up = Vector(0, -1, 0)
    n = f.cross(up)
    n = n if n.Z > 0 else -n
    for x in (960.0, 1100.0, 1230.0, 1590.0):
        one("FHB_L", x, Vector(0, -1, 0), n)
    return Compound(children=out)


def made():
    """({name: solid}, {name: boxes inside it}) in car axes."""
    out = {f"cockpit side panel {s}": cockpit_side(s) for s in "LR"}
    out.update(front_body())
    out["nose cone"], out["side pod nose (left)"], out["side pod (left)"] = nose(), pod_fairing(), side_pod()
    walls = {n: firewall(n) for n in FIREWALLS}
    out.update({n: w[0] for n, w in walls.items()})
    out["firewall grommets and seals"] = Compound(children=[q for w in walls.values() for q in w[1]])
    out.update({n: floor(n) for n in FLOORS})
    out.update(head_restraint())
    out["anti-intrusion plate 2.0 mm steel"] = intrusion_plate()
    out["firewall joint angles"], out["body fasteners"] = joint_angles(), fasteners()
    filled = {n: solid_cells(n)[0] for n in FIREWALLS} | {n: floor_cells(n) for n in FLOORS}
    filled["anti-intrusion plate 2.0 mm steel"] = plate_cells()
    b = BOX["head restraint"]
    filled["head restraint"] = [((b["min"][0], b["min"][1] + 9, b["min"][2] + 9), (b["max"][0] - 6.1, b["max"][1] - 9, b["max"][2] - 9))]
    return out, filled


if __name__ == "__main__":
    parts, _ = made()
    grams = 0.0
    for n, s in parts.items():
        v = sum(q.volume for q in s.solids()) / 1000
        dense = 7.85 if "intrusion" in n else 1.2 if "grommets" in n else 2.7 if n.startswith(("firewall", "floor", "head restraint plate")) else 0.1 if n == "head restraint" else 1.8
        grams += v * dense
        print(f"{n}: {v:.0f} cm3, {v * dense / 1000:.2f} kg")
    print(f"all: {grams / 1000:.1f} kg")
    if "--export" in sys.argv:
        for n, s in parts.items():
            if not n.endswith(("R", "R (aft of front axle)", "R (ahead of front axle)")):
                export_step(s if isinstance(s, Compound) else Compound(children=[s]), os.path.join(HERE, re.sub(r"[^a-zA-Z0-9]+", "_", n).strip("_") + ".step"))
