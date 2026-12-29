"""Every part of the car as a placed solid, in car axes (mm; x forward, y left, z up, ground z 0, Main Hoop x 0).

`catalogue()` gives {name: Part}. A part that has a box in ../car-layout/layout.json carries the same name. Bought parts
come from CAD files in inputs/cad/ (see SOURCES.md there), which are not in the repository because their makers' terms do
not allow it or were not reviewed. When a file is missing, the part falls back to the plain shape in its `else_` function,
so the car can always be built.

geometry: makerCad, communityCad (GrabCAD users' models), teamCad (designed here in detail), simplified (a plain shape)
match:    exact (the part in the parts list), standIn (a similar part), simplified
"""
import json
import math
import os
import sys
from dataclasses import dataclass, field

HERE = os.path.dirname(os.path.abspath(__file__))
CAR = os.path.dirname(HERE)
CAD = os.path.join(os.path.dirname(CAR), "inputs", "cad")
CACHE = os.path.join(CAD, ".cache")                      # converted copies of the CAD files, so that they load quickly
for d in ("car-frame", "car-systems", "car-corners"):
    sys.path.insert(0, os.path.join(CAR, d))
import front_corner as F    # noqa: E402
import rear_corner as R     # noqa: E402
import suspension as S      # noqa: E402
from build123d import (Align, Axis, Box, Compound, Cylinder, Plane, Polyline, Pos, Rot, Shape, Solid, Sphere, Vector, Wire, extrude,   # noqa: E402
                       import_step, make_face, make_hull, revolve, sweep, Circle, Edge, ThreePointArc, Line)
from OCP.BinTools import BinTools                         # noqa: E402
from OCP.BRepAlgoAPI import BRepAlgoAPI_Common, BRepAlgoAPI_Cut   # noqa: E402
from OCP.BRepBuilderAPI import BRepBuilderAPI_GTransform, BRepBuilderAPI_Transform   # noqa: E402
from OCP.gp import gp_GTrsf, gp_Mat, gp_Trsf, gp_XYZ      # noqa: E402
from OCP.IGESControl import IGESControl_Reader            # noqa: E402
from OCP.STEPControl import STEPControl_Reader            # noqa: E402
from OCP.TopoDS import TopoDS_Shape                       # noqa: E402

LAYOUT = json.load(open(os.path.join(CAR, "car-layout", "layout.json")))
FRAME = json.load(open(os.path.join(CAR, "car-frame", "design.json")))
SYSTEMS = json.load(open(os.path.join(CAR, "car-systems", "systems.json")))
CHAIN = json.load(open(os.path.join(CAR, "car-frame", "suspension.json")))["chain"]
BOX, POINT = LAYOUT["boxes"], LAYOUT["points"]


@dataclass
class Part:
    shape: Shape
    group: str
    geometry: str = "simplified"
    match: str = "simplified"
    source: str = ""
    wheel: str = ""                 # FL, FR, RL or RR for a part with at least one end that moves with that wheel
    body: bool = False              # a part with no layout box that is at least partly fixed to the car
    filled: list = field(default_factory=list)      # boxes (lo, hi) wholly inside the solid; plain boxes get theirs in build.py
    ends: list = field(default_factory=list)        # where a line joins its fittings


# ------------------------------------------------------------------ reading CAD files
def read(path, cut=None):
    """The shape in a STEP or IGES file under inputs/cad, or None if the file is not there. `cut`: a function applied once."""
    src = os.path.join(CAD, path)
    if not os.path.exists(src):
        return None
    key = path.replace("/", "_").replace(" ", "_") + (f".{cut.__name__}" if cut else "") + ".bin"
    out = os.path.join(CACHE, key)
    if not os.path.exists(out) or os.path.getmtime(out) < os.path.getmtime(src):
        r = (IGESControl_Reader if src.lower().endswith((".igs", ".iges")) else STEPControl_Reader)()
        r.ReadFile(src)
        r.TransferRoots()
        shape = r.OneShape()
        if cut:
            shape = cut(Compound(shape)).wrapped
        os.makedirs(CACHE, exist_ok=True)
        BinTools.Write_s(shape, out)
    shape = TopoDS_Shape()
    BinTools.Read_s(shape, out)
    return Compound(shape)


def place(shape, origin, x, y, z=None):
    """Move a shape so that its own axes point along car vectors x, y (and z = x cross y) with its origin at `origin`."""
    x, y = Vector(*x).normalized(), Vector(*y).normalized()
    z = x.cross(y)
    origin = tuple(Vector(*origin)) if not isinstance(origin, Vector) else tuple(origin)
    t = gp_Trsf()
    t.SetValues(x.X, y.X, z.X, origin[0], x.Y, y.Y, z.Y, origin[1], x.Z, y.Z, z.Z, origin[2])
    return Compound(BRepBuilderAPI_Transform(shape.wrapped, t, True).Shape())


def mirrored(shape):
    return shape.mirror(Plane.XZ)


def common(a, b):
    """The part of a inside b, as a Compound; it may be empty."""
    return Compound(BRepAlgoAPI_Common(a.wrapped, b.wrapped).Shape())


def minus(a, b):
    return Compound(BRepAlgoAPI_Cut(a.wrapped, b.wrapped).Shape())


def mesh(shape, deflection=0.3, angle=0.35):
    """Triangles of a shape's surface: (vertices n x 3, triangles m x 3), outward wound."""
    import numpy as np
    from OCP.BRep import BRep_Tool
    from OCP.BRepMesh import BRepMesh_IncrementalMesh
    from OCP.TopAbs import TopAbs_FACE, TopAbs_REVERSED
    from OCP.TopExp import TopExp_Explorer
    from OCP.TopLoc import TopLoc_Location
    from OCP.TopoDS import TopoDS
    BRepMesh_IncrementalMesh(shape.wrapped, deflection, False, angle, True)
    V, T, n = [], [], 0
    e = TopExp_Explorer(shape.wrapped, TopAbs_FACE)
    while e.More():
        face, loc = TopoDS.Face_s(e.Current()), TopLoc_Location()
        m = BRep_Tool.Triangulation_s(face, loc)
        if m is not None:
            t = loc.Transformation()
            pts = [m.Node(i).Transformed(t) for i in range(1, m.NbNodes() + 1)]
            V.append(np.array([(p.X(), p.Y(), p.Z()) for p in pts]))
            tri = np.array([m.Triangle(i).Get() for i in range(1, m.NbTriangles() + 1)]) - 1
            T.append((tri[:, ::-1] if face.Orientation() == TopAbs_REVERSED else tri) + n)
            n += len(pts)
        e.Next()
    return np.vstack(V), np.vstack(T)


# ------------------------------------------------------------------ plain shapes
def boxed(name, *_):
    b = BOX[name]
    return block(b["min"], b["max"])


def block(lo, hi):
    return Pos(*((a + b) / 2 for a, b in zip(lo, hi))) * Box(*(b - a for a, b in zip(lo, hi)))


def shell(name, t, open_faces=()):
    """A thin-walled box: walls t thick inside the layout box; open_faces like ('-x', '+z')."""
    lo, hi = list(BOX[name]["min"]), list(BOX[name]["max"])
    a, b = [c + t for c in lo], [c - t for c in hi]
    for f in open_faces:
        k = "xyz".index(f[1])
        if f[0] == "-":
            a[k] = lo[k] - 1
        else:
            b[k] = hi[k] + 1
    return block(lo, hi) - block(a, b)


def cyl(p, q, r, ri=0.0):
    """Cylinder from p to q; ri makes it a tube."""
    d = Vector(*q) - Vector(*p)
    at = Plane(origin=p, z_dir=d)
    out = Solid.make_cylinder(r, d.length, at)
    if ri:
        out = out - Solid.make_cylinder(ri, d.length + 2, Plane(origin=Vector(*p) - d.normalized(), z_dir=d))
    return out


def pipe(points, r):
    """A round bar through points, with ball corners."""
    out = None
    for a, b in zip(points, points[1:]):
        if math.dist(a, b) < 0.5:
            continue
        c = cyl(a, b, r)
        out = c if out is None else out + Pos(*a) * Sphere(r) + c
    return out


def centre(name):
    b = BOX[name]
    return [(p + q) / 2 for p, q in zip(b["min"], b["max"])]


# ------------------------------------------------------------------ frame
def member_path(m, nodes):
    edges = []
    for s in m["segments"]:
        a, b = nodes[s["from"]], nodes[s["to"]]
        edges.append(Edge.make_line(a, b) if s["kind"] == "line" else Edge.make_three_point_arc(a, tuple(s["via"][k] for k in "xyz"), b))
    return edges


def frame_tubes():
    """Each tube hollow, its ends notched to the tubes it meets. The heavier tube runs through; equal tubes by order."""
    nodes = {n["id"]: (n["x"], n["y"], n["z"]) for n in FRAME["nodes"]}
    order = sorted(FRAME["members"], key=lambda m: (-len(m["segments"]), -m["section"]["wall"],
                                                    -sum(e.length for e in member_path(m, nodes))))
    done, out = [], {}
    for m in order:
        r, t = m["section"]["od"] / 2, m["section"]["wall"]
        edges = member_path(m, nodes)
        if len(edges) == 1:
            a, b = edges[0] @ 0, edges[0] @ 1
            solid, bore = cyl(a, b, r), cyl(a, b, r - t)
        else:
            path = Wire(edges)
            at = Plane(origin=path @ 0, z_dir=path % 0)
            solid, bore = sweep(at * Circle(r), path=path), sweep(at * Circle(r - t), path=path)
        tube = minus(solid, bore)
        ends = [Vector(*nodes[m["segments"][0]["from"]]), Vector(*nodes[m["segments"][-1]["to"]])]
        for other, near in done:
            if any(e.distance_to(p) < 1.0 for e in near for p in ends):
                tube = minus(tube, other)
        pieces = tube.solids()
        out[m["id"]] = max(pieces, key=lambda s: s.volume)
        done.append((solid, edges))
    return out


# ------------------------------------------------------------------ corners
OUTER, INNER, CENTRE = (f"wheel_keizer_10in_4lug/{p}" for p in (
    "outer/Outer Half - 10x1.25-8 - CAD Files/Outer Half - 10x2 - CAD Files/Outer Half - 10x2.STEP",
    "inner/Inner Half - 10x3-6 - CAD Files/Inner Half - 10x6 - CAD Files/Inner Half - 10x6.STEP",
    "centre/Center - CAD Files/Center.IGS"))
KEIZER = "Keizer 10 in FSAE 4-lug wheel, maker's CAD"


def corner(axle):
    """{part: (shape, geometry, match, source, group)} in corner axes: origin at the wheel centre, x forward, y outboard, z up."""
    M = {"front": F, "rear": R}[axle]
    out = {}
    for n in ("hub", "upright", "rotor"):
        out[n] = (import_step(os.path.join(CAR, "car-corners", f"{axle}_{n}.step")), "teamCad", "exact", f"car-corners/{axle}_{n}.step", "corners")
    axial = dict(x=(1, 0, 0), y=(0, 0, 1))                 # file z outboard; file x forward, so file y points up or down
    for n, path, y in (("rim outer half", OUTER, F.SEAM), ("rim inner half", INNER, F.SEAM), ("wheel centre", CENTRE, F.FACE + 19.81)):
        s = read(path)
        if s:
            s = place(s, (0, y, 0), (1, 0, 0), (0, 0, -1))    # x cross y = +y: file z points outboard
            out[n] = (s, "makerCad", "exact", KEIZER, "wheels")
    if "rim outer half" not in out:
        out["rim outer half"] = (F.rim(), "simplified", "simplified", "drawing", "wheels")
    w = LAYOUT["wheels"]["FL"]
    rt, half = w["radius"], w["width"] / 2
    tyre = F.turned([(124, -98), (150, -half), (rt - 45, -half), (rt - 12, -half + 14), (rt, -half + 32), (rt, half - 32), (rt - 12, half - 14),
                     (rt - 45, half), (150, half), (124, 98), (134, 90), (150, half - 8), (rt - 47, half - 8), (rt - 20, half - 22),
                     (rt - 9, half - 38), (rt - 9, -half + 38), (rt - 20, -half + 22), (rt - 47, -half + 8), (150, -half + 8), (134, -90)])
    out["tyre"] = (tyre, "simplified", "simplified", "Hoosier 43075 at the layout's size", "tyres")
    out["caliper"] = caliper()
    if axle == "front":
        out["bearings"] = (Compound(children=F.bearings()), "simplified", "simplified", "SKF JL 26749 sizes", "corners")
    else:
        out["bearings"] = (Compound(children=[Pos(0, dy, 0) * b for dy, b in zip((0, 0, 6.0, 6.0), F.bearings())]), "simplified", "simplified",
                           "SKF JL 26749 sizes", "corners")
        out["half shaft outer joint"] = (R.outer_joint(), "simplified", "simplified", "VW Golf Mk1 joint envelope", "drivetrain")
    return out


def caliper():
    return (F.caliper(), "simplified", "simplified", "Wilwood flyer FL255", "corners")


# ------------------------------------------------------------------ bought parts from CAD files
def engine_cut(s):
    """The engine without its airbox and throttle bodies, and with the sump cut flat, as in the parts list."""
    lo, hi = 60.0 - 320.0, 535.0 - 320.0
    keep, out = block((0, 0, lo), (1500, 1500, hi)), []
    for b in s.solids():
        whole = common(b, keep).solids()
        if whole:
            out += whole
            continue
        for f in b.faces():                                # the block is not a valid solid in this file: trim it face by face
            z = f.bounding_box()
            if z.min.Z >= lo and z.max.Z <= hi:
                out.append(f)
            elif z.max.Z > lo and z.min.Z < hi:
                out += common(f, keep).faces()
    return Compound(children=out)


def engine():
    s = read("engine_cbr600rr/CBR600RRFusionCopy.stp", engine_cut)
    # file x -> car y, file y -> car -x: fitted to the mount bosses, crankshaft and output sprocket to 0.5 mm
    return s and place(s, (350.0, -727.0, 320.0), (0, 1, 0), (-1, 0, 0))


def differential():
    s = read("differential_quaife/Quaife LSD differential.stp")
    c = centre("differential TRE MK2")
    return s and place(s, (c[0], BOX["differential TRE MK2"]["max"][1] - 62.4, c[2]), (0, 1, 0), (0, 0, 1))


def master_cut(s):
    return common(s, block((-60, -60, -44.7), (60, 60, 90)))      # the pushrod cut to 45 mm, as in the layout


def master(name):
    s = read("master_cylinder/Master Cylinder.STEP", master_cut)
    c = centre(name)
    return s and place(s, (BOX[name]["min"][0] + 44.7, c[1], c[2]), (0, 1, 0), (0, 0, 1))


def ecu():
    s = read("ecu/EMU Black.IGS")
    b = BOX["ECU"]
    return s and place(s, ((b["min"][0] + b["max"][0]) / 2, b["max"][1] - 23.0, b["min"][2] + 8.0), (0, -1, 0), (1, 0, 0))


CUT, SHORTER = 45.0, 210.0 - S.DAMPER_STATIC["rear"]      # the model is 210 mm eye to eye; the damper stands shorter


def damper_short(s):
    """The damper at its ride length: a piece of bare shaft taken out and the spring pressed shorter."""
    parts = s.solids()
    body = max(parts, key=lambda b: b.volume)
    spring = sorted(parts, key=lambda b: b.volume)[-2]
    rest = [b for b in parts if b not in (body, spring)]
    left = common(body, block((-200, -100, -100), (CUT, 100, 100)))
    right = common(body, block((CUT + SHORTER, -100, -100), (200, 100, 100)))
    lo, hi = -55.0, 77.0
    k = (hi - SHORTER - lo) / (hi - lo)
    g = gp_GTrsf(gp_Mat(k, 0, 0, 0, 1, 0, 0, 0, 1), gp_XYZ(lo * (1 - k), 0, 0))
    pressed = Compound(BRepBuilderAPI_GTransform(spring.wrapped, g, True).Shape())
    return Compound(children=[left, pressed] + [Pos(-SHORTER, 0, 0) * b for b in [right] + rest])


RESERVOIR = 29.6                                          # the model's y above which only the reservoir is left


def damper(axle, reservoir=False):
    """Left damper, or its reservoir: the reservoir end at the frame, the shaft end at the rocker."""
    s = read("damper_dnm_rcp2s/DNM Burner RCP-2S.STEP", damper_short)
    r = S.dampers()[axle]
    D, Rd = Vector(*r["D"]), Vector(*r["Rd"])
    if not s:
        return boxed(f"damper reservoir {axle[0].upper()}L") if reservoir else cyl(D, Rd, 25.0)
    s = common(s, block((-200, RESERVOIR, -100), (200, 200, 100)) if reservoir else block((-200, -200, -100), (200, RESERVOIR, 100)))
    along = (Rd - D).normalized()
    side = Vector(0, 0, 1) if axle == "rear" else Vector(0, 0, -1)      # reservoir above at the rear, below at the front
    side = (side - along * side.dot(along)).normalized()
    return place(s, D + along * 105.0, along, side)


# ------------------------------------------------------------------ made parts, plain shapes for now
def rocker(axle):
    """Two plates round the pivot, the pushrod eye and the damper eye."""
    r = S.dampers()[axle]
    ax = Vector(*S.damper_geometry(axle, r["rd"])[6]).normalized()
    at = Plane(origin=r["P"], z_dir=ax, x_dir=(Vector(*r["Rd"]) - Vector(*r["P"])).normalized())
    pts = [at.to_local_coords(Vector(*r[k])) for k in ("P", "Rp", "Rd")]
    flat = make_hull([e for p in pts for e in (Pos(p.X, p.Y) * Circle(11.0)).edges()])
    holes = [Pos(p.X, p.Y) * Circle(4.8) for p in pts]
    for h in holes:
        flat -= h
    return Compound(children=[at * Pos(0, 0, z) * extrude(flat, 4.0) for z in (8.0, -12.0)])


def chain_guard():
    b = BOX["chain guard"]
    a, c = CHAIN["drive"], CHAIN["driven"]
    def ring(extra, y0, y1):
        flat = make_hull([e for k in (a, c) for e in (Pos(k["center"][0], k["center"][2]) * Circle(k["radius"] + extra)).edges()])
        return extrude(Plane((0, y1, 0), x_dir=(1, 0, 0), z_dir=(0, -1, 0)) * flat, y1 - y0)
    y0, y1 = b["min"][1], b["max"][1]
    return (ring(9.26, y0, y1) - ring(6.6, y0 - 1, y1 + 1)) & boxed("chain guard")


def sprocket(which, teeth):
    k = CHAIN[which]
    r, y = 15.875 / (2 * math.sin(math.pi / teeth)), CHAIN["planeY"]
    c = k["center"]
    return cyl((c[0], y - 2.9, c[2]), (c[0], y + 2.9, c[2]), r, 45.0 if which == "driven" else 12.0)


def restrictor():
    b = BOX["restrictor"]
    x0, x1, cz = b["min"][0], b["max"][0], centre("restrictor")[2]
    inner = [(x1, 19.0), (x1 - 35, 10.0), (x0, 22.0)]      # 20 mm throat
    pts = inner + [(x, r + 2.5) for x, r in reversed(inner)]
    return Pos(0, 0, cz) * revolve(make_face(Polyline(*[(x, 0, r) for x, r in pts], close=True)), Axis.X)


PORTS = (-108.0, -36.0, 36.0, 108.0)                       # cylinder pitch, ESTIMATE


def runners():
    b = BOX["runners"]
    x = centre("runners")[0]
    return Compound(children=[cyl((x, y, b["min"][2]), (x, y, b["max"][2]), 21.0, 19.0) for y in PORTS])


def headers():
    return Compound(children=[pipe([(-172, y, 318), (-108, y, 300), (-93, y, 150), (-133, y * 0.85 - 16, 103)], 16.0) for y in PORTS])


def along(name, axis, r, ri):
    """A tube filling the layout box along one axis."""
    lo, hi, c = BOX[name]["min"], BOX[name]["max"], centre(name)
    k = "xyz".index(axis)
    p, q = list(c), list(c)
    p[k], q[k] = lo[k], hi[k]
    return cyl(p, q, r, ri)


def footwell_floor():
    b = BOX["floor closeout (footwell)"]
    x0, x1, y0, y1 = b["min"][0], b["max"][0], b["min"][1], b["max"][1]
    flat = make_face(Polyline((x0, 0, 48.8), (x0, 0, 50.0), (x1, 0, 70.0), (x1, 0, 68.8), close=True))
    return Pos(0, y0, 0) * Solid.extrude(flat.face(), Vector(0, y1 - y0, 0))


def reservoir(name):
    c, b = centre(name), BOX[name]
    return cyl((c[0], c[1], b["min"][2]), (c[0], c[1], b["max"][2]), 19.5)


def side_view(points, y0, y1):
    """A plate from y0 to y1 with the outline `points` (x, z)."""
    flat = make_face(Polyline(*[(x, y0, z) for x, z in points], close=True)).face()
    return Solid.extrude(flat, Vector(0, y1 - y0, 0))


def seat():
    """Aluminium bucket seat: its back 101 mm behind the driver template's back circles, open sides cut down at the arms."""
    b, t = BOX["seat Kirkey 16"], 2.0
    (x0, y0, z0), (x1, y1, z1) = b["min"], b["max"]
    back = [(x1, z0 + 34), (x1 - 100, z0), (395, z0), (352, 180), (x0 + 3, 645), (x0, z1)]
    front = [(x + t, z) for x, z in reversed(back[3:])] + [(395 + t / 2, z0 + t), (x1 - 100, z0 + t), (x1, z0 + 34 + t)]
    side = back + [(x0 + 60, z1), (x0 + 110, 640), (330, 420), (430, 250), (x1, 230)]
    return side_view(back + front, y0, y1) + side_view(side, y0, y0 + t) + side_view(side, y1 - t, y1)


def radiator():
    """Core, two end tanks and the fan on the outboard side."""
    (x0, y0, z0), (x1, y1, z1) = (BOX["radiator (left side pod)"][k] for k in ("min", "max"))
    c = ((x0 + x1) / 2, (z0 + z1) / 2)
    return (block((x0 + 30, y0, z0), (x1 - 30, y0 + 40, z1)) + block((x0, y0, z0), (x0 + 30, y0 + 48, z1)) + block((x1 - 30, y0, z0), (x1, y0 + 48, z1))
            + cyl((c[0], y0 + 40, c[1]), (c[0], y1, c[1]), 125.0, 118.0) + cyl((c[0], y0 + 40, c[1]), (c[0], y1, c[1]), 40.0))


def pedals():
    """Brake and throttle at rest on two rails. The brake pushes the balance bar 50 mm above its pivot; the pad is 200 mm above."""
    z0 = BOX["pedal box"]["min"][2]
    out = block((1210, -150, z0), (1450, -130, z0 + 10)) + block((1210, 130, z0), (1450, 150, z0 + 10)) + block((1400, -150, z0), (1450, 150, z0 + 10))
    for y in (0.0, -100.0):
        for s in (-14.0, 14.0):
            out += block((1410, y + s - 3, z0 + 10), (1445, y + s + 3, 185))
        out += cyl((1430, y - 17, 170), (1430, y + 17, 170), 5.0)
        out += side_view([(1424, 162), (1438, 172), (1412, 372), (1404, 372)], y - 6, y + 6) + block((1400, y - 32, 335), (1406, y + 32, 379))
    return out + cyl((1440, -45, 220), (1440, 45, 220), 5.0)


PLAIN = {      # layout box -> plain shape better than the bare box
    "seat Kirkey 16": seat, "radiator (left side pod)": radiator, "pedal box": pedals,
    "fuel tank": lambda: shell("fuel tank", 2.0), "side pod (left)": lambda: shell("side pod (left)", 2.0, ("-x", "+x")),
    "nose cone": lambda: shell("nose cone", 2.0, ("-x",)), "plenum": lambda: shell("plenum", 2.0),
    "catch can coolant": lambda: shell("catch can coolant", 1.5), "catch can engine oil": lambda: shell("catch can engine oil", 1.5),
    "catch can differential": lambda: shell("catch can differential", 1.5),
    "exhaust silencer (right)": lambda: along("exhaust silencer (right)", "x", 49.5, 25.0),
    "exhaust link pipe (lateral)": lambda: along("exhaust link pipe (lateral)", "y", 22.25, 20.6),
    "exhaust link pipe (riser)": lambda: along("exhaust link pipe (riser)", "z", 22.25, 20.6),
    "exhaust collector and link pipe": lambda: along("exhaust collector and link pipe", "x", 27.0, 25.4),
    "exhaust headers": headers, "runners": runners, "restrictor": restrictor, "chain guard": chain_guard,
    "throttle body": lambda: along("throttle body", "x", 34.0, 19.0), "air filter": lambda: along("air filter", "x", 58.0, 30.0),
    "fuel filler neck riser": lambda: along("fuel filler neck riser", "z", 20.0, 19.0),
    "fuel filler neck run": lambda: along("fuel filler neck run", "y", 20.0, 19.0),
    "fuel filler neck": lambda: along("fuel filler neck", "z", 20.0, 19.0),
    "floor closeout (footwell)": footwell_floor,
    "steering column": lambda: cyl((772, 0, 507), (1048, 0, 213), 9.5, 7.8), "steering rack": lambda: along("steering rack", "y", 16.0, 0),
    "brake fluid reservoir (front)": lambda: reservoir("brake fluid reservoir (front)"),
    "brake fluid reservoir (rear)": lambda: reservoir("brake fluid reservoir (rear)"),
}

GRABCAD = "GrabCAD community model"
BOUGHT = {     # layout box -> (function, geometry, match, source)
    "engine CBR600RR": (engine, "communityCad", "standIn", f"{GRABCAD} cbr600rr-engine-1; the parts list has the 2013-on engine"),
    "differential TRE MK2": (differential, "communityCad", "standIn", f"{GRABCAD} of a Quaife chain drive differential"),
    "master cylinder (front brakes)": (lambda: master("master cylinder (front brakes)"), "communityCad", "exact", f"{GRABCAD} of Wilwood 260-10371"),
    "master cylinder (rear brakes)": (lambda: master("master cylinder (rear brakes)"), "communityCad", "exact", f"{GRABCAD} of Wilwood 260-10371"),
    "ECU": (ecu, "makerCad", "exact", "ECUMaster EMU Black, maker's CAD (2019)"),
}
GROUP = {"engine": "engine", "bodywork": "bodywork", "firewall": "panels", "floorCloseout": "panels", "exhaust": "exhaust", "airIntake": "intake",
         "fuelSystem": "fuel", "chainGuard": "drivetrain", "seat": "cockpit", "headRestraint": "cockpit", "impactAttenuator": "crash structure",
         "antiIntrusionPlate": "crash structure", "pedalBox": "controls", "steeringRack": "controls", "steeringColumn": "controls",
         "brakeMasterCylinder": "controls", "brakeReservoir": "controls", "coolant": "cooling", "catchCan": "cooling", "lowVoltageBattery": "electrical"}
SKIP = ("jacking point",)            # the frame tube REAR_XL itself


JOBS = (["frame"], ["FL"], ["RL"], ["engine CBR600RR"], ["damper"], ["rest"])      # groups that build.py makes side by side


def catalogue(job=None):
    """All parts, or one of the JOBS."""
    named = [j[0] for j in JOBS[:-1]]
    want = lambda n: job is None or (n == job if job != "rest" else n not in named)
    out = {}
    if want("frame"):
        for n, s in frame_tubes().items():
            out[f"frame {n}"] = Part(s, "frame", "teamCad", "exact", "car-frame/design.json")
    for axle, tags in (("front", ("FL", "FR")), ("rear", ("RL", "RR"))):
        if not want(tags[0]):
            continue
        parts = corner(axle)
        for tag in tags:
            c = LAYOUT["wheels"][tag]["center"]
            for n, (s, g, m, src, group) in parts.items():
                s = s if tag[1] == "L" else mirrored(s)
                out[f"{tag} {n}"] = Part(Pos(*c) * s, group, g, m, src, wheel=tag)
    for axle, a in (("front", "F"), ("rear", "R")):
        for what, f in (("damper", damper), ("damper reservoir", lambda a: damper(a, True)), ("rocker", rocker)):
            if want("rest" if what == "rocker" else "damper"):
                s = f(axle)
                for side in "LR":
                    p = Part(s if side == "L" else mirrored(s), "suspension")
                    if what != "rocker" and os.path.exists(os.path.join(CAD, "damper_dnm_rcp2s")):
                        p.geometry, p.match, p.source = "communityCad", "exact", f"{GRABCAD} dnm-burner-rcp-2s-2, shortened to its ride length"
                    out[f"{what} {a}{side}"] = p
    for n, b in BOX.items():
        if n in SKIP or not want(n) or n.startswith(("damper", "rocker")):
            continue
        group = GROUP.get(b["role"], "electrical" if n == "ECU" else "drivetrain" if "differential" in n else "mounts")
        s = None
        if n in BOUGHT:
            f, g, m, src = BOUGHT[n]
            s = f()
            if s:
                out[n] = Part(s, group, g, m, src)
        if s is None:
            out[n] = Part(PLAIN.get(n, lambda: boxed(n))(), group, source="plain shape at the layout's size")
    if want("link"):
        for k in SYSTEMS["links"]:
            a, b, r = Vector(*k["from"]), Vector(*k["to"]), k["odMm"] / 2
            u = (b - a).normalized()
            ends = [cyl(p, p + d * 32.0, 4.76) + Pos(p.X, p.Y, p.Z) * Sphere(9.0) for p, d in ((a, u), (b, -u))]
            s = cyl(a + u * 26.0, b - u * 26.0, r, r - k["wallMm"]) + ends[0] + ends[1]
            out[f"link {k['id']}"] = Part(s, "suspension", source="car-systems/systems.json")
    if want("line"):
        for k in SYSTEMS["lines"]:
            out[f"line {k['id']}"] = Part(pipe(k["path"], k["odMm"] / 2), "lines", source="car-systems/systems.json", ends=[k["path"][0], k["path"][-1]])
    if want("drivetrain"):
        out["output sprocket"] = Part(sprocket("drive", 14), "drivetrain", source="14T 520, ESTIMATE")
        out["differential sprocket"] = Part(sprocket("driven", 40), "drivetrain", source="40T 520, ESTIMATE")
        x, _, z = LAYOUT["wheels"]["RL"]["center"]
        joint = LAYOUT["wheels"]["RL"]["center"][1] + R.JOINT_Y - R.JOINT_L
        for t, s, y in (("L", 1, BOX["differential TRE MK2"]["max"][1]), ("R", -1, -BOX["differential TRE MK2"]["min"][1])):
            out[f"half shaft {t}"] = Part(cyl((x, s * y, z), (x, s * joint, z), 12.0), "drivetrain", source="bar, ESTIMATE")
    if want("floor closeout (footwell)"):
        b, n = BOX["floor closeout (footwell)"], 40        # the sloped sheet as short level pieces inside it
        (x0, y0, z0), (x1, y1, z1) = b["min"], b["max"]
        rise, step = (z1 - z0 - 1.2) / n, (x1 - x0) / n
        out["floor closeout (footwell)"].filled = [((x0 + i * step, y0, z0 + (i + 1) * rise), (x0 + (i + 1) * step, y1, z0 + 1.2 + i * rise))
                                                   for i in range(n)]
    if want("steering wheel"):
        c, r = POINT["steering wheel centre"]["at"], SYSTEMS["steering"].get("wheelDiameterMm", 250.0) / 2
        at = Plane(origin=c, z_dir=(-0.735, 0, 0.678))
        out["steering wheel"] = Part(at * Solid.make_torus(r - 14, 14), "controls", source="plain ring")
    for n, p in out.items():
        if n in BOX:
            continue
        if n.startswith("link ") or (n.startswith("line ") and n.endswith("hose") and "brake" in n) or n.startswith("half shaft"):
            side = "L" if n.replace(" hose", "").endswith("L") else "R"
            p.wheel, p.body = ("F" if "front" in n else "R") + side, True
        elif not p.wheel:
            p.body = True
    return out
