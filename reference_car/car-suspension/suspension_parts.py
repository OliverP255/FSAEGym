"""Wishbones, pushrods, tie rods, rockers and their frame brackets, as parts to make.

    python3 suspension_parts.py [--export]

Everything is drawn for the left side and mirrored for the right. Points come from ../car-frame/suspension.py,
frame tubes from ../car-frame/design.json, tube sizes and loads from ../car-systems/systems.json, so the parts follow the geometry when it changes.

Links: 4130 tube, 3/4 x 0.065 in for the lower wishbones and 5/8 x 0.049 in for the rest, with a welded threaded bung, a jam nut and a 3/8 in male rod end (25.4 mm head,
12.7 mm ball) at each adjustable end. Wishbones end in a welded cup with a pressed 3/8 in spherical bearing
(COM-6 size). A lower wishbone's outer end is a machined 4130 knuckle, because the pushrod's eye stands over the
place where its two tubes meet. Every frame bracket is a pair of 3.2 mm 4130 plates, square to the bolt, that lie in the plane
of the link's pull. Rockers are two 7075 plates on a bushed hub.
"""
import json
import math
import os
import re
import sys

from build123d import (Align, Axis, Box, Circle, Compound, Cylinder, Plane, Polyline, Pos, RegularPolygon, Rot, Sphere, Vector, export_step,
                       extrude, make_face, make_hull, mirror)

HERE = os.path.dirname(os.path.abspath(__file__))
CAR = os.path.dirname(HERE)
for d in ("car-frame", "car-systems", "car-drivetrain", "car-corners"):
    sys.path.insert(0, os.path.join(CAR, d))
import drivetrain as D  # noqa: E402
import front_corner as FC  # noqa: E402
import rear_corner as RC  # noqa: E402
import suspension as S  # noqa: E402

SYSTEMS = json.load(open(os.path.join(CAR, "car-systems", "systems.json")))
FRAME = D.FRAME
MIN = (Align.CENTER, Align.CENTER, Align.MIN)
Z = Vector(0, 0, 1)

BOLT = 9.525                                              # 3/8 in, every link joint
HEAD_R, HEAD_W, BALL_W, SHANK = 12.7, 10.31, 12.7, 41.3    # 3/8 in male rod end
NUT, SHOULDER, PLUG = 22.0, 28.0, 50.0                     # jam nut from, bung shoulder from, bung end, from the eye's centre
CUP_R, CUP_H, RACE_R, RACE_W = 14.0, 12.0, 10.32, 10.31    # spherical bearing 20.64 mm outside
SPACER, TAB = 3.2, 3.2                                    # beside the ball, and the bracket plates
KNUCKLE = 62.0                                            # wishbone tubes start this far from the ball joint
ROCKER_T, ROCKER_GAP = 4.0, 15.2                          # plates, and the gap for the 15 mm damper eye
DAMPER_BOLT = 8.0
FRAME_TABS = {                                            # the frame tubes each inner bracket is welded to
    "front lower fore": ("FBS_L_L", "FBS_D_L"), "front lower aft": ("FBS_L_L", "FSD_L"), "front upper fore": ("FBS_D_L", "FSU_L"), "front upper aft": ("FSU_L",),
    "rear lower fore": ("RL_L", "EMA_L"), "rear lower aft": ("RV_L",), "rear upper fore": ("MHBS_U_L",), "rear upper aft": ("MHBS_L_L", "MHBS_U_L"), "rear toe link": ("RV_L",)}

SKEW = {"rear upper aft": 10.0}                          # degrees off square, so that the bolt's head clears the brace support tube; within the rod end's range


def tube_of(name):
    m = next(m for m in FRAME["members"] if m["id"] == name)
    at = {n["id"]: Vector(n["x"], n["y"], n["z"]) for n in FRAME["nodes"]}
    return [(at[g["from"]], at[g["to"]]) for g in m["segments"]], m["section"]["od"] / 2


def cope(shape, names=()):
    """Cut a bracket to the outside of the frame tubes it meets, and of any other within its reach."""
    box = shape.bounding_box()
    near = [m["id"] for m in FRAME["members"] if m["id"] not in names and any(
        all(min(a, b) - 13 < hi and max(a, b) + 13 > lo for a, b, lo, hi in zip(p, q, box.min, box.max)) for p, q in tube_of(m["id"])[0])]
    for n in (*names, *near):
        segs, r = tube_of(n)
        for a, b in segs:
            shape -= D.bar(a, b, r + 0.02)
    return shape


def slab(at, outline, t0, t1):
    """The convex hull of circles (x, y, r) in a plane, between two offsets along its normal."""
    face = make_hull([e for x, y, r in outline for e in (Pos(x, y) * Circle(r)).edges()])
    return at * Pos(0, 0, t0) * extrude(face, t1 - t0)


def ring(at, r, bore, t0, t1):
    return at * Pos(0, 0, t0) * (Cylinder(r, t1 - t0, align=MIN) - Cylinder(bore, 3 * (t1 - t0)))


def link(name):
    k = next(k for k in SYSTEMS["links"] if k["id"] == f"{name} L")
    return Vector(*k["from"]), Vector(*k["to"]), k


def square(u, about):
    """The bolt axis square to a link: `about` with its part along the link taken out."""
    return (about - u * about.dot(u)).normalized()


# ------------------------------------------------------------------ links
def rod_end(eye, u, axis, k):
    """Rod end, jam nut and bung for a tube that leaves `eye` along u: [rod end, nut, bung]."""
    at, along = Plane(eye, z_dir=axis), Plane(eye, z_dir=u)
    head = at * Cylinder(HEAD_R, HEAD_W) - at * Cylinder(8.0, 30)
    head += along * Pos(0, 0, HEAD_R - 1.5) * Cylinder(6.6, 7.0, align=MIN) + along * Pos(0, 0, HEAD_R) * Cylinder(BOLT / 2, SHANK - HEAD_R, align=MIN)
    head -= at * Cylinder(8.0, 30)
    ball = at * (Sphere(8.0) & Box(30, 30, BALL_W)) - at * Cylinder(BOLT / 2 + 0.02, 40)
    nut = along * Pos(0, 0, NUT) * (extrude(RegularPolygon(14.3 / 2 / math.cos(math.pi / 6), 6), SHOULDER - NUT - 0.05) - Cylinder(BOLT / 2 + 0.02, 40))
    r, wall = k["odMm"] / 2, k["wallMm"]
    bung = along * Pos(0, 0, SHOULDER) * (Cylinder(r, 2.0, align=MIN) + Cylinder(r - wall - 0.02, PLUG - SHOULDER, align=MIN) - Cylinder(BOLT / 2 + 0.02, 60))
    return [head, ball, nut, bung]


def bearing(at):
    race = at * (Cylinder(RACE_R, RACE_W) - Sphere(8.0))
    ball = at * ((Sphere(7.98) & Box(30, 30, BALL_W)) - Cylinder(BOLT / 2 + 0.02, 40))
    return [race, ball]


def bracket_axis(name):
    a, b, _ = link(name)
    u = (b - a).normalized()
    if FRAME_TABS.get(name, ("",))[0] == "RV_L":
        return Z                                          # plates square to the upright tube; the link tilts within the rod end's range
    square_on = Z.cross(u).normalized()                    # level and square to the link
    return square_on.rotate(Axis.Z, SKEW.get(name, 0.0))


def tubes(name, start, end):
    a, b, k = link(name)
    u, r = (b - a).normalized(), k["odMm"] / 2
    p, q = a + u * start, b - u * end
    return D.bar(p, q, r) - D.bar(p - u, q + u, r - k["wallMm"])


def outer_axis(axle, which):
    lean = (FC if axle == "front" else RC).joints()[which][1]
    return Vector(0, -math.sin(math.radians(lean)), math.cos(math.radians(lean)))


def wishbone(axle, which):
    """{name: solid} of one wishbone: its two tubes with their rod ends, and the outer end that joins them."""
    out, inner = {}, []
    for leg in ("fore", "aft"):
        n = f"{axle} {which} {leg}"
        a, b, k = link(n)
        inner.append(a)
        u = (b - a).normalized()
        out[n] = Compound(children=[tubes(n, SHOULDER + 2.0, KNUCKLE if which == "lower" else 0.0), *rod_end(a, u, bracket_axis(n), k)])
    joint = b
    cup = Plane(joint, z_dir=outer_axis(axle, which))
    d = [(p - joint).normalized() for p in inner]
    normal = d[0].cross(d[1]).normalized()
    normal = normal if normal.Z > 0 else -normal
    arm = Plane(joint, z_dir=normal, x_dir=(d[0] + d[1]).normalized())
    flat = [arm.to_local_coords(joint + v * KNUCKLE) for v in d]
    if which == "upper":                                  # tubes coped to the cup, and a web between them
        legs = []
        for leg in ("fore", "aft"):
            n = f"{axle} {which} {leg}"
            parts = list(out[n].children)
            legs.append(max((parts[0] - cup * Cylinder(CUP_R, 60)).solids(), key=lambda s: s.volume))
            out[n] = parts[1:]
        web = slab(arm, [(0, 0, 9.0), *[(p.X, p.Y, 1.5) for p in flat]], -1.25, 1.25)
        body = (legs[0] + legs[1] + web) - cup * Cylinder(CUP_R - 0.5, 60) + ring(cup, CUP_R, RACE_R, -CUP_H / 2, CUP_H / 2)
        for leg in ("fore", "aft"):                       # nothing of the web is left inside a tube
            a, b, k = link(f"{axle} {which} {leg}")
            u = (b - a).normalized()
            body -= D.bar(a, b - u * (CUP_R + 9.0), k["odMm"] / 2 - k["wallMm"])
        out[f"{axle} upper fore"] = Compound(children=out[f"{axle} upper fore"])
        out[f"{axle} upper aft"] = Compound(children=out[f"{axle} upper aft"])
        out[f"{axle} upper wishbone"] = Compound(children=[*body.solids(), *bearing(cup)])
        return out
    eye, top, _ = link(f"{axle} pushrod")                    # k is still the lower wishbone's
    v = (top - eye).normalized()
    pin = square(v, Vector(1, 0, 0))
    e = arm.to_local_coords(eye)
    r, wall = k["odMm"] / 2, k["wallMm"]
    body = slab(arm, [(0, 0, CUP_R), (e.X, e.Y, 15.0), *[(p.X, p.Y, r) for p in flat]], -r, r)
    side = Plane(eye, z_dir=pin, x_dir=v)                 # x along the pushrod
    foot = [side.to_local_coords(eye - arm.z_dir * e.Z + arm.x_dir * s) for s in (-17.0, 17.0)]
    ears = slab(side, [(0, 0, 10.0), *[(f.X, f.Y, 5.0) for f in foot]], -13.6, 13.6)
    body += ears
    body -= slab(side, [(0, 0, 14.0), (60, 0, 14.0)], -ROCKER_GAP / 2, ROCKER_GAP / 2)
    body -= side * Cylinder(BOLT / 2 + 0.05, 80)
    body -= cup * Cylinder(RACE_R, 60)
    for s in (-1, 1):                                     # the upright's clevis plates close over the cup
        body -= cup * Pos(0, 0, s * (CUP_H / 2 + 20)) * Cylinder(CUP_R + 3, 40)
    for a in inner:                                       # spigots into the tubes
        u = (a - joint).normalized()
        body -= Plane(joint + u * KNUCKLE, z_dir=u) * Cylinder(40, 60, align=MIN)
        body += D.bar(joint + u * (KNUCKLE - 2), joint + u * (KNUCKLE + 18), r - wall - 0.02) - D.bar(joint + u * (KNUCKLE - 1), joint + u * (KNUCKLE + 20), 4.0)
    bolt = D.bolt(BOLT, eye - pin * 13.65, eye + pin * 27.0, eye + pin * 13.65, nut=8.0)
    washers = [ring(Plane(eye, z_dir=pin), 6.8, BOLT / 2 + 0.03, s0, s1) for s0, s1 in ((-7.55, -6.4), (6.4, 7.55))]
    out[f"{axle} lower knuckle"] = Compound(children=[*body.solids(), *bearing(cup), *bolt, *washers])
    return out


def rod(name, axis_a, axis_b):
    a, b, k = link(name)
    u = (b - a).normalized()
    return Compound(children=[tubes(name, SHOULDER + 2.0, SHOULDER + 2.0), *rod_end(a, u, axis_a, k), *rod_end(b, -u, axis_b, k)])


def links():
    """{name: solid}, left side."""
    out = {}
    for axle in ("front", "rear"):
        for which in ("lower", "upper"):
            out.update(wishbone(axle, which))
        a, b, _ = link(f"{axle} pushrod")
        r = S.dampers()[axle]
        out[f"{axle} pushrod"] = rod(f"{axle} pushrod", square((b - a).normalized(), Vector(1, 0, 0)), Vector(*S.damper_geometry(axle, r["rd"])[6]).normalized())
    tie = "front tie rod"
    a, b, _ = link(tie)
    out[tie] = rod(tie, square((b - a).normalized(), Z), outer_axis("front", "tie"))
    out["rear toe link"] = rod("rear toe link", bracket_axis("rear toe link"), outer_axis("rear", "tie"))
    return out


# ------------------------------------------------------------------ inner brackets
RACK_BEAM = (1060.0, 131.6)                               # x, z of the rack's cross tube, ../car-controls/controls.py


def inner_bracket(name):
    """Two plates from the frame tubes to a link's inner rod end, with the bolt, nut and the spacers beside the ball."""
    a, b, _ = link(name)
    u, axis = (b - a).normalized(), bracket_axis(name)
    flat = u - axis * u.dot(axis)
    at = Plane(a, z_dir=axis, x_dir=flat)
    g = BALL_W / 2 + SPACER
    plates = []
    for s in (-1, 1):
        mid = s * (g + TAB / 2)
        outline = [(0, 0, 11.0)]
        for n in FRAME_TABS[name]:
            segs, r = tube_of(n)
            p, q = [at.to_local_coords(c) for c in segs[0]]
            w = q - p
            if abs(w.Z) / w.length < 0.05:
                raise ValueError(f"{name}: {n} lies along the plate")
            c = p + w * ((mid - p.Z) / w.Z)
            away = Vector(c.X, c.Y, 0).normalized()
            across = Vector(-away.Y, away.X, 0)
            if len(FRAME_TABS[name]) > 1:
                outline += [(c.X, c.Y, 9.0)]
            else:
                outline += [(c.X + across.X * k, c.Y + across.Y * k, 5.0) for k in (-14.0, 14.0)]
        t = sorted((s * g, s * (g + TAB)))
        plates.append(cope(slab(at, outline, *t) - at * Cylinder(BOLT / 2 + 0.05, 80), FRAME_TABS[name]))
        plates[-1] = max(plates[-1].solids(), key=lambda q: q.volume)
        if name == "front lower aft":                      # the rack's cross tube passes beside this bracket
            plates[-1] = max((plates[-1] - Pos(RACK_BEAM[0], 0, RACK_BEAM[1]) * Rot(90, 0, 0) * Cylinder(12.7 + 1.0, 900)).solids(), key=lambda q: q.volume)
    spacers = [ring(at, 7.2, BOLT / 2 + 0.03, *t) for t in ((-g + 0.02, -BALL_W / 2 - 0.02), (BALL_W / 2 + 0.02, g - 0.02))]
    e = g + TAB + 0.05
    bolt = D.bolt(BOLT, a - axis * e, a + axis * (e + 11.5), a + axis * e, nut=8.0)
    return Compound(children=[*plates, *spacers, *bolt])


# ------------------------------------------------------------------ rockers
HUB_R, BUSH_R, SLEEVE_R = 13.0, 7.94, 6.35
CLEVIS = ROCKER_GAP / 2 + ROCKER_T + 1.0                   # frame plates about a rocker start this far from its middle


def rocker_frame(axle):
    """Plane at the pivot, z along its bolt, and the pushrod's, damper's and frame's points."""
    r = S.dampers()[axle]
    ax = Vector(*S.damper_geometry(axle, r["rd"])[6]).normalized()
    return Plane(Vector(*r["P"]), z_dir=ax, x_dir=(1, 0, 0) if axle == "front" else (0, 1, 0)), r


def rocker(axle):
    """Two plates and a hub bolted as one, turning on bronze bushes about a clamped steel sleeve, with the pushrod's and the damper's bolts."""
    at, r = rocker_frame(axle)
    p, d = [at.to_local_coords(Vector(*r[k])) for k in ("Rp", "Rd")]
    g = ROCKER_GAP / 2
    outline = [(0, 0, HUB_R), (p.X, p.Y, 11.0), (d.X, d.Y, 11.0)]
    plates = [slab(at, outline, *t) for t in ((-g - ROCKER_T, -g), (g, g + ROCKER_T))]
    c = Vector((p.X + d.X) / 3, (p.Y + d.Y) / 3, 0)
    near = min(c.length - BUSH_R, (c - Vector(p.X, p.Y, 0)).length - BOLT / 2, (c - Vector(d.X, d.Y, 0)).length - 4) - 7
    cuts = [(0, 0, BUSH_R), (p.X, p.Y, BOLT / 2 + 0.03), (d.X, d.Y, DAMPER_BOLT / 2 + 0.03)]
    if near > 5:
        cuts.append((c.X, c.Y, min(near, 14.0)))
    for x, y, rad in cuts:
        plates = [q - at * Pos(x, y, 0) * Cylinder(rad, 60) for q in plates]
    hub = ring(at, HUB_R, BUSH_R, -g, g)
    e = g + ROCKER_T
    bushes = [ring(at, BUSH_R, SLEEVE_R, -e - 0.9, -1), ring(at, BUSH_R, SLEEVE_R, 1, e + 0.9)]
    sleeve = ring(at, SLEEVE_R, BOLT / 2 + 0.03, -CLEVIS, CLEVIS)
    pin = [at.from_local_coords(Vector(p.X, p.Y, z)) for z in (-e - 0.05, e + 12.5, e + 0.05)]
    eye = [at.from_local_coords(Vector(d.X, d.Y, z)) for z in (-e - 0.05, e + 10.5, e + 0.05)]
    washers = [ring(at * Pos(p.X, p.Y, 0), 6.8, BOLT / 2 + 0.03, *t) for t in ((-g + 0.02, -BALL_W / 2 - 0.02), (BALL_W / 2 + 0.02, g - 0.02))]
    return Compound(children=[*plates, hub, *bushes, sleeve, *D.bolt(BOLT, *pin, nut=8.0), *D.bolt(DAMPER_BOLT, *eye), *washers])


def pivot_bolt(at):
    e = CLEVIS + TAB + 0.05
    return D.bolt(BOLT, *[at.from_local_coords(Vector(0, 0, z)) for z in (-e, e + 11.5, e)], nut=8.0)


def tube(p, q, od, wall):
    u = (q - p).normalized()
    return D.bar(p, q, od / 2) - D.bar(p - u, q + u, od / 2 - wall)


def along_tube(name, x):
    """The point of a frame tube's axis at one x."""
    a, b = tube_of(name)[0][0]
    return a + (b - a) * ((x - a.X) / (b.X - a.X))


def front_rocker_mount():
    """A machined 4130 clevis on a boxed foot welded to the bulkhead's upper support tube and to the brace FRB that rises from it."""
    at, r = rocker_frame("front")
    out = at.y_dir if at.y_dir.Y > 0 else -at.y_dir         # in the rocker's plane, outboard and down: the only side with no arm
    at = Plane(at.origin, x_dir=(1, 0, 0), z_dir=Vector(1, 0, 0).cross(out))                      # x forward, y outboard and down, z up along the bolt or down
    down = -1 if at.z_dir.Z > 0 else 1
    g, t = CLEVIS, 5.0
    foot = at.to_local_coords(along_tube("FBS_U_L", r["P"][0]))
    lower, upper = down * g, -down * g

    def level(z):                                          # z along the bolt, counted from the pivot towards the frame
        return down * z
    plates = []
    for a, b in ((g, g + t), (-g - t, -g)):
        plates.append(slab(at, [(0, 0, 12.0), (-28, 20, 2.0), (26, 20, 2.0)], *sorted((level(a), level(b)))))
    wall = slab(at, [(-28, 18, 4.0), (26, 18, 4.0)], *sorted((level(-g - t), level(g + t))))
    side = Plane(at.origin, x_dir=(1, 0, 0), z_dir=at.y_dir)
    half = 12.7 + 2.5
    k = side.to_local_coords(at.from_local_coords(Vector(0, 0, down))).Y                           # +1 or -1: the way to the frame in this plane
    depth = abs(foot.Z)

    def prism(x0, x1, top, x2, x3, bottom, y0, y1):
        pts = [(x0, k * top), (x1, k * top), (x3, k * bottom), (x2, k * bottom)]
        return side * Pos(0, 0, y0) * extrude(make_face(Polyline(*pts, close=True)), y1 - y0)
    y0, y1 = foot.Y - half, foot.Y + half
    box = prism(-24, 26, g + t, -50, 62, depth, y0, y1) - prism(-20.5, 22.5, g + t + 9, -45, 57, depth + 1, y0 + 2.5, y1 - 2.5)
    lid = slab(at, [(-22, y0 + 3, 3.0), (24, y0 + 3, 3.0), (-22, y1 - 3, 3.0), (24, y1 - 3, 3.0)], *sorted((level(g), level(g + t))))
    body = plates[0] + plates[1] + wall + box + lid
    e = g + t + 0.05
    body -= at * Cylinder(BOLT / 2 + 0.05, 100)
    body -= at * Pos(0, 0, level(g + t + 6)) * Cylinder(10.5, 12)                                  # the nut sits in the foot
    body -= Plane(at.from_local_coords(Vector(0, 0, level(g + t + 5))), z_dir=-at.y_dir, x_dir=(1, 0, 0)) * Box(21, 11.9, 60, align=MIN)     # and goes in from the inboard side
    body = cope(body, ("FBS_U_L", "FRB_L"))
    bolt = D.bolt(BOLT, *[at.from_local_coords(Vector(0, 0, level(z))) for z in (-e, e + 9.5, e)], nut=8.0)
    return Compound(children=[max(body.solids(), key=lambda s: s.volume), *bolt])


def front_damper_mount():
    """The damper's frame end: a clevis on a plate that ties the bulkhead's upper support to the Front Hoop Bracing, with a strut forward against the damper's push."""
    at, r = rocker_frame("front")
    at = Plane(Vector(*r["D"]), z_dir=at.z_dir, x_dir=(1, 0, 0))
    g, x0 = ROCKER_GAP / 2, r["D"][0] + 19.0
    web = Plane((x0, 0, 0), z_dir=(1, 0, 0), x_dir=(0, 1, 0))
    low, high = along_tube("FBS_U_L", x0), along_tube("FHB_L", x0)
    y, z = r["D"][1:]
    tie = slab(web, [(y, z, 13.0), (low.Y + 4, low.Z + 8, 9.0), (high.Y + 4, high.Z - 8, 9.0)], 0, TAB)
    tie -= web * Pos((y + low.Y + high.Y) / 3 - 4, (z + low.Z + high.Z) / 3, 0) * Cylinder(17, 20)
    clevis = [slab(at, [(0, 0, 11.0), (24.0, 0, 11.0)], *t) for t in ((-g - TAB, -g), (g, g + TAB))]
    clevis = [q - Pos(x0 + TAB + 50, y, z) * Box(100, 90, 90) for q in clevis]
    body = tie + clevis[0] + clevis[1] - at * Cylinder(DAMPER_BOLT / 2 + 0.05, 80)
    end = along_tube("FBS_U_L", 1520.0)
    strut = tube(Vector(x0 + TAB - 1, y - 2, z - 1), end, 15.875, 1.245) - Pos(x0 + TAB - 25, y, z) * Box(50, 90, 90)
    e = g + TAB + 0.05
    bolt = D.bolt(DAMPER_BOLT, *[at.from_local_coords(Vector(0, 0, q)) for q in (-e, e + 10.5, e)])
    body = cope(body, ("FBS_U_L", "FHB_L"))
    return Compound(children=[*body.solids(), max(cope(strut, ("FBS_U_L",)).solids(), key=lambda q: q.volume), *bolt])


REAR_STRUT = ((46.0, 414.0), (250.0, 362.5))              # y, z of the strut from the centre bracket to the rocker's bracket


def rear_rocker_mount():
    """Two plates on the rear cross tube, either side of the rocker, with the strut to the centre bracket between them."""
    at, r = rocker_frame("rear")
    x, y, z = r["P"]
    zt = tube_of("RDX")[0][0][0].Z
    side = Plane((x, 0, 0), z_dir=(1, 0, 0), x_dir=(0, 1, 0))                                                    # its x is y, its y is z
    out = []
    for t in ((-CLEVIS - TAB, -CLEVIS), (CLEVIS, CLEVIS + TAB)):
        s = slab(side, [(y, z, 12.0), (188.0, zt, 3.0), (250.0, zt, 3.0), (REAR_STRUT[1][0], REAR_STRUT[1][1], 8.0)], *t) - at * Cylinder(BOLT / 2 + 0.05, 80)
        out += cope(s, ("RDX", "MHBS_U_L")).solids()
    u = Vector(0, REAR_STRUT[1][0] - REAR_STRUT[0][0], REAR_STRUT[1][1] - REAR_STRUT[0][1]).normalized()
    a, b = [Vector(x, *q) for q in REAR_STRUT]
    strut = tube(a - u * 14, b + u * 6, 15.875, 1.245)
    for s in (-1, 1):                                     # 5 mm packers weld the strut to both plates
        for yy in (205.0, 240.0):
            c = a + u * ((yy - a.Y) / u.Y)
            q = Plane(c, z_dir=(s, 0, 0)) * Box(14, 14, CLEVIS, align=MIN) - D.bar(a, b + u * 20, 15.875 / 2)
            out.append(max(q.solids(), key=lambda q: q.volume))
    return Compound(children=[*out, strut, *pivot_bolt(at)])


def rear_centre_mount():
    """One pair of plates holds both rear dampers' frame ends, so that they push on each other, and stands on the rear cross tube."""
    at, r = rocker_frame("rear")
    x, y, z = r["D"]
    zt = tube_of("RDX")[0][0][0].Z
    side = Plane((x, 0, 0), z_dir=(1, 0, 0), x_dir=(0, 1, 0))
    g = ROCKER_GAP / 2
    out = []
    for t in ((-g - TAB, -g), (g, g + TAB)):
        s = slab(side, [(s_ * y, z, 11.0) for s_ in (-1, 1)] + [(s_ * 42.0, zt, 4.0) for s_ in (-1, 1)], *t)
        for c in (-y, y):
            s -= side * Pos(c, z, 0) * Cylinder(DAMPER_BOLT / 2 + 0.05, 80)
        s -= side * Pos(0, 380, 0) * Cylinder(17, 80)
        for k in (-1, 1):
            a, b = [Vector(x, k * q[0], q[1]) for q in REAR_STRUT]
            s -= D.bar(a + (a - b).normalized() * 14, b, 15.875 / 2)
        out += cope(s, ("RDX",)).solids()
    e = g + TAB + 0.05
    for k in (-1, 1):
        out += D.bolt(DAMPER_BOLT, (x - e, k * y, z), (x + e + 10.5, k * y, z), (x + e, k * y, z))
    return Compound(children=out)


# ------------------------------------------------------------------ all
def left():
    out = {f"link {n}": s for n, s in links().items()}
    for a, k in (("front", "F"), ("rear", "R")):
        out[f"rocker {k}"] = rocker(a)
    for n in FRAME_TABS:
        out[f"bracket {n}"] = inner_bracket(n)
    out["bracket front rocker"] = front_rocker_mount()
    out["bracket front damper"] = front_damper_mount()
    out["bracket rear rocker"] = rear_rocker_mount()
    return out


def made():
    out = {}
    for n, s in left().items():
        j = "" if n.startswith("rocker") else " "
        out[f"{n}{j}L"] = s
        out[f"{n}{j}R"] = mirror(s, Plane.XZ)
    out["bracket rear dampers"] = rear_centre_mount()
    return out


def bending():
    """The pushrod stands inboard of the lower ball joint, so it also bends the lower wishbone. Returns rows of (axle, MPa in the worse tube)."""
    rows = []
    for axle in ("front", "rear"):
        eye, top, k = link(f"{axle} pushrod")
        push = max(k["compressionN"], k["tensionN"])
        up = push * abs((top - eye).normalized().Z)
        legs = [link(f"{axle} lower {n}") for n in ("fore", "aft")]
        joint = legs[0][1]
        span = [(j - a).length for a, j, _ in legs]
        mean = sum(span) / 2
        inboard = joint.Y - eye.Y
        inner = sum(a.Y for a, _, _ in legs) / 2
        react = up * inboard / (joint.Y - inner)            # vertical force at the two inner rod ends together
        for (a, j, q), length in zip(legs, span):
            d, w = q["odMm"], q["wallMm"]
            area, z = math.pi / 4 * (d ** 2 - (d - 2 * w) ** 2), math.pi / 32 * (d ** 4 - (d - 2 * w) ** 4) / d
            m = react / 2 * (length - KNUCKLE)
            axial = max(q["compressionN"], q["tensionN"])
            rows.append((q["id"], m / 1000, m / z, axial / area, m / z + axial / area))
    return rows


if __name__ == "__main__":
    for n, m, b, a, t in bending():
        print(f"{n}: pushrod bends its tube with {m:.0f} N m ({b:.0f} MPa) at the knuckle, plus {a:.0f} MPa of its own largest load: {t:.0f} MPa of 435 yield")
    if "--export" in sys.argv:
        for n, s in {**left(), "bracket rear dampers": rear_centre_mount()}.items():
            export_step(s, os.path.join(HERE, re.sub(r"[^a-zA-Z0-9]+", "_", n).strip("_") + ".step"))
