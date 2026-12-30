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
GRABCAD = "GrabCAD community model"
CACHE = os.path.join(CAD, ".cache")                      # converted copies of the CAD files, so that they load quickly
for d in ("car-frame", "car-systems", "car-corners", "car-drivetrain", "car-engine", "car-suspension", "car-controls", "car-body"):
    sys.path.insert(0, os.path.join(CAR, d))
import drivetrain as D      # noqa: E402
import engine_systems as E  # noqa: E402
import suspension_parts as SP  # noqa: E402
import controls as C        # noqa: E402
import body as BD           # noqa: E402
import mounts as MO         # noqa: E402
import line_parts as LP     # noqa: E402
import front_corner as F    # noqa: E402
import rear_corner as R     # noqa: E402
import suspension as S      # noqa: E402
from build123d import (Align, Axis, Box, Compound, Cylinder, Plane, Polyline, Pos, Rot, Shape, Solid, Sphere, Vector, Wire, extrude,   # noqa: E402
                       import_step, make_face, make_hull, revolve, sweep, Circle, Edge, ThreePointArc, Line)
from OCP.BinTools import BinTools                         # noqa: E402
from OCP.BRepAlgoAPI import BRepAlgoAPI_Common, BRepAlgoAPI_Cut   # noqa: E402
from OCP.BRepBuilderAPI import BRepBuilderAPI_GTransform, BRepBuilderAPI_MakeFace, BRepBuilderAPI_MakePolygon, BRepBuilderAPI_Transform   # noqa: E402
from OCP.BRepPrimAPI import BRepPrimAPI_MakePrism         # noqa: E402
from OCP.gp import gp_Dir, gp_GTrsf, gp_Mat, gp_Pln, gp_Pnt, gp_Trsf, gp_Vec, gp_XYZ      # noqa: E402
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
    "inner/Inner Half - 10x3-6 - CAD Files/Inner Half - 10x5 - CAD Files/Inner Half - 10x5.STEP",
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
    out["tyre"] = (tyre(), "communityCad", "standIn", f"{GRABCAD} hoosier-r25b-10-racing-tire-2: its section, without the raised lettering; same size and maker, "
                   "compound R25B where the parts list has 43100 R20", "tyres")
    out["caliper"] = caliper()
    b = LP.banjo(read, place, INLET, (0, -1, 0), (1, 0, 0))
    if b:
        out["brake hose banjo"] = (b, "communityCad", "standIn", f"{GRABCAD} 10mm-banjo-fittings-0-30-60-75-90deg-1; the caliper's inlet has a 1/8 in pipe thread", "corners")
    if axle == "front":
        out["bearings"] = (Compound(children=[q for b in F.bearing_sets() for q in b]), "teamCad", "exact", BEARING, "corners")
    else:
        out["bearings"] = (Compound(children=[Pos(0, dy, 0) * q for dy, b in zip((0, 6.0), F.bearing_sets()) for q in b]), "teamCad", "exact", BEARING, "corners")
        cup = D.outer_housing(read, place)
        out["half shaft outer joint"] = ((cup, "makerCad", "exact", "RCV D4484, maker's CAD", "drivetrain") if cup else
                                         (R.outer_joint(), "simplified", "simplified", "RCV D4484's envelope", "drivetrain"))
    return out


BEARING = "car-corners/front_corner.py at the size of SKF JL 26749/710; the maker's CAD needs a request form"
INLET = (61.0, -35.95, 30.2)            # middle of the caliper's upper inlet, in corner axes; it faces inboard


def tyre():
    """Hoosier 18.0x6.0-10 on a 7 in rim, turned from the arcs that its community CAD file holds (mm; y across, r from the axle)."""
    def arc(c, r, p, q, bulge):
        m = Vector((p[0] + q[0]) / 2 - c[0], (p[1] + q[1]) / 2 - c[1])
        m = m.normalized() * (r * bulge)
        return ThreePointArc((p[0], p[1]), (c[0] + m.X, c[1] + m.Y), (q[0], q[1]))
    half = [Line((-79.0, 137.0), (-79.0, 127.0)), Line((-79.0, 127.0), (-84.9, 127.0)), arc((-84.9, 131.0), 4.0, (-84.9, 127.0), (-88.9, 131.0), 1),
            Line((-88.9, 131.0), (-88.9, 137.0)), arc((-103.1, 137.0), 14.2, (-88.9, 137.0), (-93.4, 147.4), 1), arc((-57.3, 182.3), 50.2, (-93.4, 147.4), (-101.6, 205.9), 1),
            Line((-101.6, 205.9), (-100.3, 208.1)), Line((-100.3, 208.1), (-83.1, 225.3)), arc((-73.8, 209.9), 18.0, (-83.1, 225.3), (-74.8, 227.9), 1)]
    inner = [arc((-103.1, 137.0), 24.2, (-79.0, 137.0), (-85.9, 154.0), 1), arc((-57.3, 182.3), 40.2, (-85.9, 154.0), (-77.9, 216.8), 1),
             arc((-73.8, 209.9), 8.0, (-77.9, 216.8), (-74.3, 217.9), 1)]
    mirror = lambda e: e.mirror(Plane.YZ)      # noqa: E731
    crown = [ThreePointArc((-74.8, 227.9), (0, 229.9), (74.8, 227.9)), ThreePointArc((-74.3, 217.9), (0, 219.9), (74.3, 217.9))]
    face = make_face([*half, *inner, *(mirror(e) for e in half + inner), *crown])
    flat = Plane((0, 0, 0), x_dir=(0, 1, 0), z_dir=(1, 0, 0)) * face          # across the car, radius upwards
    return revolve(flat, Axis.Y, 360)


def caliper_lugs(s):
    """Wilwood's drawing FL255 has the lugs on the rotor side of the mounting face; the model has them on the other side. Moved across."""
    inner = s.solids()[0]
    spots = [block((-48, -21, 4.8), (-19, -4, 11.95)), block((19, -21, 4.8), (48, -4, 11.95))]
    lugs = [common(inner, b) for b in spots]
    for b in spots:
        inner = minus(inner, b)
    return Compound(children=list(inner.solids()) + [Pos(0, 0, 7.0) * q for g in lugs for q in g.solids()] + list(s.solids()[1:]))


def caliper():
    s = read("caliper_gp200_grabcad/Caliper Assembly.step", caliper_lugs)
    if s:                                                  # file: bolt holes at y -12.1, rotor plane z 33.75, y away from the axle, z outboard
        s = place(s, (F.CAL_D1 + 12.1, F.ROTOR_Y - 33.75, 0), (0, 0, 1), (1, 0, 0))
        return (s, "communityCad", "exact", f"{GRABCAD} of the Wilwood GP200, its lugs moved to match drawing FL255", "corners")
    return (F.caliper(), "simplified", "simplified", "Wilwood flyer FL255", "corners")


# ------------------------------------------------------------------ bought parts from CAD files
def engine_bare(s):
    """engine_cut without the stock output sprocket: the car has its own."""
    s = engine_cut(s)

    def stock(f):                                          # file axes: the output shaft is at (y 797, z -65.5), the sprocket at x 831.7 to 840.6
        b = f.bounding_box()
        return b.min.X > 831.7 and b.max.X < 840.7 and max(abs(b.min.Y - 797), abs(b.max.Y - 797), abs(b.min.Z + 65.5), abs(b.max.Z + 65.5)) < 47
    return Compound(children=[*s.solids(), *[f for f in loose_faces(s) if not stock(f)]])


def loose_faces(s):
    """Faces that belong to no solid."""
    held = {hash(f) for b in s.solids() for f in b.faces()}
    return [f for f in s.faces() if hash(f) not in held]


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
    s = read("engine_cbr600rr/CBR600RRFusionCopy.stp", engine_bare)
    # file x -> car y, file y -> car -x: fitted to the mount bosses, crankshaft and output sprocket to 0.5 mm
    s = s and place(s, (350.0, -727.0, 320.0), (0, 1, 0), (-1, 0, 0))
    return s and Compound(children=[*s.solids(), *[f for f in loose_faces(s) if not E.above_mouths(f.bounding_box())]])     # without its airbox


def master_cut(s):
    return common(s, block((-60, -60, -44.7), (60, 60, 90)))      # the pushrod cut to 45 mm, as in the layout


def master(name, pushrod=False):
    """The cylinder's body with its flange, or its pushrod, which moves with the pedal."""
    s = read("master_cylinder/Master Cylinder.STEP", master_cut)
    c, x = centre(name), BOX[name]["min"][0]
    s = s and place(s, (x + 3.2, c[1], c[2]), (0, 1, 0), (0, 0, 1))
    return s and common(s, block((x - 80, -100, 100), (x, 100, 300)) if pushrod else block((x, -100, 100), (x + 120, 100, 300)))


def ecu():
    s = read("ecu/EMU Black.IGS")
    b = BOX["ECU"]
    return s and place(s, ((b["min"][0] + b["max"][0]) / 2, b["max"][1] - 23.0, b["min"][2] + 8.0), (0, -1, 0), (1, 0, 0))


def battery():
    s = read("battery_aliant_ylp14/Aliant YLP14.stp")
    c = centre("battery")
    return s and place(s, (c[0], c[1], BOX["battery"]["min"][2]), (1, 0, 0), (0, 1, 0))


def bottle(s):
    return Compound(children=[b for b in s.solids() if b.bounding_box().min.Y > -20 and b.bounding_box().max.X < 29.6])     # no hose or bracket


def reservoir_cad(name):
    s = read("brake_reservoir_small/reservoir.STEP", bottle)
    b = BOX[name]
    return s and place(s, (b["min"][0] + 20.0, centre(name)[1], b["min"][2] + 17.5), (1, 0, 0), (0, 0, 1))


def throttle_body():
    s = read("throttle_body_jenvey/Jenvey throttle body.STEP")
    return s and E.on_inlet(place(s, (-235.0, 0, 760), (0, 0, 1), (1, 0, 0)), -235.0, 760.0)


def cone(s):
    return Compound(children=[b for b in s.solids() if b.bounding_box().max.X < 44])       # without the hose and clamps


def air_filter():
    s = read("air_filter_cone/cone air filter.STEP", cone)
    return s and E.on_inlet(place(s, (-177.2 + 43.5, -96.9, 760 + 169.0), (-1, 0, 0), (0, 1, 0)), -235.0, 760.0)


def no_ports(s):
    return Compound(children=[f for f in s.faces() if f.bounding_box().min.X > -27 and f.bounding_box().max.X < 304])


def fan(y0, r):
    b = BOX["radiator (left side pod)"]
    c = centre("radiator (left side pod)")
    return [cyl((c[0], y0, c[2]), (c[0], b["max"][1], c[2]), r, r - 7.0), cyl((c[0], y0, c[2]), (c[0], b["max"][1], c[2]), 40.0)]


def radiator_cad():
    """The core standing on end, its bent-out hose ports left off (the car's hoses join the inboard face), with a plain fan outboard."""
    s = read("radiator_core/radiator.IGS", no_ports)
    c, y = centre("radiator (left side pod)"), BOX["radiator (left side pod)"]["min"][1]
    return s and Compound(children=[place(s, (c[0] + 112.1, y + 31.8, c[2] - 138.6), (0, 0, 1), (-1, 0, 0))] + fan(y + 38.2, 114.0))


# The steering axis runs from the steering wheel centre to the rack's pinion, which stands PINION off the rack bar.
WHEEL_AT, PINION, PINION_TOP = Vector(*POINT["steering wheel centre"]["at"]), 20.1, 58.8
RACK_AT = Vector(*centre("steering rack"))


def steering_axis():
    """(unit vector from the pinion to the driver, unit vector across it, forward and up)."""
    d = RACK_AT - WHEEL_AT
    a = math.atan2(d.Z, d.X) + math.asin(PINION / d.length)
    return Vector(-math.cos(a), 0, -math.sin(a)), Vector(-math.sin(a), 0, math.cos(a))


def rack_cad(pinion):
    """The rack bar with its boots, cut to the layout's length, or the pinion housing in the middle."""
    s = read("steering_rack_gokart_445/Go Kart Steering Rack 445mm.STEP")
    if not s:
        return None
    half = BOX["steering rack"]["max"][1]
    if pinion:
        s = common(s, block((-29.7, -100, -100), (29.7, 100, 100)))
    else:
        s = Compound(children=[q for lo, hi in ((-half, -29.7), (29.7, half)) for q in common(s, block((lo, -100, -100), (hi, 100, 100))).solids()])
    return place(s, RACK_AT, (0, -1, 0), steering_axis()[1])


def pinion_piece(upper):
    """The pinion's housing below z 204, or its neck and shaft above, which are narrow enough for the free middle band of T.1.2.3.f."""
    s = rack_cad(True)
    if not s:
        return s
    z = BOX["steering rack pinion"]["max"][2]
    return Compound(children=(s & block((900, -200, z if upper else 0), (1300, 200, 600 if upper else z))).solids())


def steering_wheel():
    s = read("steering_wheel_momo/FSAE MOMO Steering Wheel.IGS")
    n, a = steering_axis()                                 # the wheel's three bolt holes are centred 23.1 mm below its middle
    return s and place(s, WHEEL_AT + a * 23.1, a.cross(n), a)


def quick_release():
    s = read("quick_release/QuickDisconnect.stp")
    n, a = steering_axis()
    return s and place(s, WHEEL_AT - n * 56.4, n, a.cross(n))


def balance_bar():
    s = read("balance_bar_tilton/72-260 .4375 BALANCE BAR, 10-20-2014.stp")
    return s and place(s, (1444, -1.35, centre("master cylinder (front brakes)")[2]), (0, 1, 0), (-1, 0, 0))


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
    side = Vector(*S.damper_geometry(axle, r["rd"])[6]).cross(along)                              # square to the bolts through its eyes
    side = side if (side.Z > 0) == (axle == "rear") else -side                                    # reservoir above at the rear, below and outboard at the front
    return place(s, D + along * 105.0, along, side)


# ------------------------------------------------------------------ made parts, plain shapes for now
def along(name, axis, r, ri):
    """A tube filling the layout box along one axis."""
    lo, hi, c = BOX[name]["min"], BOX[name]["max"], centre(name)
    k = "xyz".index(axis)
    p, q = list(c), list(c)
    p[k], q[k] = lo[k], hi[k]
    return cyl(p, q, r, ri)


def reservoir(name):
    c, b = centre(name), BOX[name]
    return cyl((c[0], c[1], b["min"][2]), (c[0], c[1], b["max"][2]), 19.5)


def side_view(points, y0, y1):
    """A plate from y0 to y1 with the outline `points` (x, z)."""
    flat = make_face(Polyline(*[(x, y0, z) for x, z in points], close=True)).face()
    return Solid.extrude(flat, Vector(0, y1 - y0, 0))


def seat_shell(s):
    """The Kirkey model's aluminium shell, without its back pad, cut off above the harness slots: any higher and it would enter the
    space for the helmet of the 95th percentile driver template."""
    shell = max(s.solids(), key=lambda q: q.volume)
    b = shell.bounding_box()
    return Compound(children=(shell & Pos(0, 0, SEAT_CUT - 500) * Box(1000, 2000, 1000)).solids()) if b.max.Z > SEAT_CUT else Compound(children=[shell])


SEAT_CUT, SEAT_X, SEAT_Z = 149.0, 515.0, 601.0          # in the file: height of the cut; in the car: where the file's origin goes


def seat_cad():
    """The seat with its back 100 mm behind the driver template's hip and shoulder circles."""
    s = read("seat_kirkey_17/Kirkey-racing-seat.step", seat_shell)
    return s and place(s, (SEAT_X, 0, SEAT_Z), (0, 1, 0), (-1, 0, 0))         # file: y backwards, z up


def full_block(s):
    """The honeycomb model's own cell, on its own spacing, repeated to the standard attenuator's 200 x 100 mm face, 200 mm long. Cells
    that the edge cuts are closed by a foil, as thick as the model's walls."""
    face = max((f for f in s.solids()[0].faces() if abs(f.normal_at().Z) > 0.99), key=lambda f: f.area)
    holes = [[(e.position_at(0).X, e.position_at(0).Y) for e in w.order_edges()] for w in face.inner_wires()]
    mid = [tuple(sum(q[k] for q in h) / len(h) for k in (0, 1)) for h in holes]
    box = face.bounding_box().center()
    c = min(mid, key=lambda m: math.dist(m, (box.X, box.Y)))
    cell = [(x - c[0], y - c[1]) for x, y in holes[mid.index(c)]]
    px = min(abs(m[0] - c[0]) for m in mid if abs(m[1] - c[1]) < 0.05 and abs(m[0] - c[0]) > 1)      # to the next cell in the row
    py = min(abs(m[1] - c[1]) for m in mid if abs(m[0] - c[0]) < 0.05 and abs(m[1] - c[1]) > 1)      # and in the column; rows between are half a cell over
    wall = HONEYCOMB_WALL

    def clip(ps, k, at, keep):                              # Sutherland-Hodgman against one side
        out = []
        for a, b in zip(ps, ps[1:] + ps[:1]):
            ia, ib = (a[k] - at) * keep >= 0, (b[k] - at) * keep >= 0
            if ia:
                out.append(a)
            if ia != ib:
                t = (at - a[k]) / (b[k] - a[k])
                out.append((a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])))
        return out
    wires = []
    for j in range(-1, int(200 / py) + 3):
        for i in range(-1, int(200 / px) + 2):
            x, y = px * (i + 0.5 * (j % 2)), py / 2 * j
            q = [(x + u, y + v) for u, v in cell]
            for side in ((0, wall, 1), (0, 200 - wall, -1), (1, wall, 1), (1, 100 - wall, -1)):
                q = clip(q, *side) if q else q
            q = [r for r, n in zip(q, q[1:] + q[:1]) if math.dist(r, n) > 0.02]
            if len(q) > 2 and abs(sum(u[0] * v[1] - v[0] * u[1] for u, v in zip(q, q[1:] + q[:1]))) / 2 > 0.3:
                area = sum(u[0] * v[1] - v[0] * u[1] for u, v in zip(q, q[1:] + q[:1]))
                wires.append(q if area < 0 else q[::-1])    # holes run the other way round to the outline

    def loop(ps):
        m = BRepBuilderAPI_MakePolygon()
        for x_, y_ in ps:
            m.Add(gp_Pnt(x_, y_, 0))
        m.Close()
        return m.Wire()
    sheet = BRepBuilderAPI_MakeFace(gp_Pln(gp_Pnt(0, 0, 0), gp_Dir(0, 0, 1)), loop([(0, 0), (200, 0), (200, 100), (0, 100)]), True)
    for q in wires:
        sheet.Add(loop(q))
    return Compound(children=[Solid(BRepPrimAPI_MakePrism(sheet.Face(), gp_Vec(0, 0, 200)).Shape())])      # the kernel's own calls: 100 times faster here


HONEYCOMB_WALL = 0.1                    # mm, the foil round the block's edge


def attenuator():
    s = read("attenuator_honeycomb/Honeycomb_IA.STEP")
    b = BOX["standard impact attenuator"]
    return s and place(full_block(s), (b["min"][0], b["min"][1], b["min"][2]), (0, 1, 0), (0, 0, 1))      # file: cells along z


def walbro(s):
    """The fuel pump with its axis on +x from x 0, inlet first."""
    return Compound(children=[Rot(0, 90, 0) * q for q in s.solids()])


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


PLAIN = {      # layout box -> plain shape better than the bare box
    "seat Kirkey 16": seat, "radiator (left side pod)": radiator,
    
    
    "throttle body": lambda: along("throttle body", "x", 34.0, 19.0), "air filter": lambda: along("air filter", "x", 58.0, 30.0),
    "steering rack": lambda: along("steering rack", "y", 16.0, 0),
    "brake fluid reservoir (front)": lambda: reservoir("brake fluid reservoir (front)"),
    "brake fluid reservoir (rear)": lambda: reservoir("brake fluid reservoir (rear)"),
}

BOUGHT = {     # layout box -> (function, geometry, match, source)
    "seat Kirkey 16": (seat_cad, "communityCad", "standIn", f"{GRABCAD} racing-seat-14 of a Kirkey seat, 17 in wide where the parts list has 16 in, its headrest cut off at z 750 and its pad left out"),
    "standard impact attenuator": (attenuator, "communityCad", "standIn", f"{GRABCAD} formula-sae-honeycomb-ia-1, its cells repeated from 183 x 98 mm to the standard 200 x 100 mm face"),
    "engine CBR600RR": (engine, "communityCad", "standIn", f"{GRABCAD} cbr600rr-engine-1; the parts list has the 2013-on engine"),
    "master cylinder (front brakes)": (lambda: master("master cylinder (front brakes)"), "communityCad", "exact", f"{GRABCAD} of Wilwood 260-10371"),
    "master cylinder pushrod (front brakes)": (lambda: master("master cylinder (front brakes)", True), "communityCad", "exact", f"{GRABCAD} of Wilwood 260-10371"),
    "master cylinder pushrod (rear brakes)": (lambda: master("master cylinder (rear brakes)", True), "communityCad", "exact", f"{GRABCAD} of Wilwood 260-10371"),
    "master cylinder (rear brakes)": (lambda: master("master cylinder (rear brakes)"), "communityCad", "exact", f"{GRABCAD} of Wilwood 260-10371"),
    "battery": (battery, "communityCad", "standIn", f"{GRABCAD} of an Aliant YLP14 LiFePO4 battery"),
    "brake fluid reservoir (front)": (lambda: reservoir_cad("brake fluid reservoir (front)"), "communityCad", "standIn", f"{GRABCAD} of a small motorcycle reservoir"),
    "brake fluid reservoir (rear)": (lambda: reservoir_cad("brake fluid reservoir (rear)"), "communityCad", "standIn", f"{GRABCAD} of a small motorcycle reservoir"),
    "throttle body": (throttle_body, "communityCad", "standIn", f"{GRABCAD} of a Jenvey throttle body, 32 mm bore"),
    "air filter": (air_filter, "communityCad", "standIn", f"{GRABCAD} racing-cone-air-filter-1, without its hose"),
    "radiator (left side pod)": (radiator_cad, "communityCad", "standIn", f"{GRABCAD} radiator-14, without its hose ports, and a plain fan"),
    "steering rack": (lambda: rack_cad(False), "communityCad", "standIn", f"{GRABCAD} of a go-kart rack, its ends cut to the layout's 400 mm"),
    "steering rack pinion": (lambda: pinion_piece(False), "communityCad", "standIn", f"{GRABCAD} of a go-kart rack"),
    "steering rack pinion shaft": (lambda: pinion_piece(True), "communityCad", "standIn", f"{GRABCAD} of a go-kart rack"),
    "ECU": (ecu, "makerCad", "exact", "ECUMaster EMU Black, maker's CAD (2019)"),
}
GROUP = {"engine": "engine", "bodywork": "bodywork", "firewall": "panels", "floorCloseout": "panels", "exhaust": "exhaust", "airIntake": "intake",
         "fuelSystem": "fuel", "chainGuard": "drivetrain", "seat": "cockpit", "headRestraint": "cockpit", "impactAttenuator": "crash structure",
         "antiIntrusionPlate": "crash structure", "pedalBox": "controls", "steeringRack": "controls", "steeringColumn": "controls",
         "brakeMasterCylinder": "controls", "brakeReservoir": "controls", "coolant": "cooling", "catchCan": "cooling", "lowVoltageBattery": "electrical"}
SKIP = ("jacking point",)            # the frame tube REAR_XL itself


DETAILED = ("differential", "chain guard", "engine mount",       # layout boxes filled from ../car-drivetrain/ and ../car-engine/
            "runners", "plenum", "restrictor", "exhaust", "fuel tank", "fuel filler", "fuel pump", "catch can", "anti-intrusion",
            "steering column", "steering rack beam", "pedal",
            *[n for n, b in BOX.items() if b["role"] in ("bodywork", "firewall", "floorCloseout", "headRestraint")])
JOBS = (["frame"], ["FL"], ["RL"], ["engine CBR600RR"], ["damper"], ["drivetrain"], ["engine systems"], ["suspension"], ["controls"], ["body"], ["rest"])      # groups that build.py makes side by side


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
        for what, f in (("damper", damper), ("damper reservoir", lambda a: damper(a, True))):
            if want("damper"):
                s = f(axle)
                for side in "LR":
                    p = Part(s if side == "L" else mirrored(s), "suspension")
                    if os.path.exists(os.path.join(CAD, "damper_dnm_rcp2s")):
                        p.geometry, p.match, p.source = "communityCad", "exact", f"{GRABCAD} dnm-burner-rcp-2s-2, shortened to its ride length"
                    out[f"{what} {a}{side}"] = p
    for n, b in BOX.items():
        if n in SKIP or not want(n) or n.startswith(("damper", "rocker", *DETAILED)):
            continue
        group = GROUP.get(b["role"], "electrical" if n == "ECU" else "mounts")
        s = None
        if n in BOUGHT:
            f, g, m, src = BOUGHT[n]
            s = f()
            if s:
                out[n] = Part(s, group, g, m, src)
        if s is None:
            out[n] = Part(PLAIN.get(n, lambda: boxed(n))(), group, source="plain shape at the layout's size")
    if want("suspension"):
        for n, q in SP.made().items():
            out[n] = Part(q, "mounts" if n.startswith("bracket") else "suspension", "teamCad", "exact", "car-suspension/suspension_parts.py")
    if want("controls"):
        for n, q in C.made().items():
            out[n] = Part(q, "controls", "teamCad", "exact", "car-controls/controls.py")
    if want("line"):
        for k in SYSTEMS["lines"]:
            s, g, m, src = LP.line(k, read, place)
            out[f"line {k['id']}"] = Part(s, "lines", g, m, src, ends=[k["path"][0], k["path"][-1]])
        for n, (at, run, branch) in LP.TEES.items():
            s = LP.tee(read, place, at, run, branch)
            if s:
                out[n] = Part(s, "lines", "communityCad", "standIn", f"{GRABCAD} brakes-tee-fittings-1", ends=[at])
    if want("drivetrain"):
        for n, q in D.made().items():
            out[n] = Part(q, "mounts" if "mount" in n else "drivetrain", "teamCad", "exact", "car-drivetrain/drivetrain.py")
        for n, q in D.bought(read, place).items():
            out[n] = Part(q, "drivetrain", "makerCad", "exact", "Taylor Race Engineering, maker's CAD")
    if want("engine systems"):
        kind = (("exhaust", "exhaust"), ("fuel", "fuel"), ("catch", "cooling"))
        for n, q in E.made(read("fuel_pump_gss340/GSS340_Fuel Pump_255lph.stp", walbro)).items():
            out[n] = Part(q, next((g for w, g in kind if n.startswith(w)), "intake"), "teamCad", "exact", "car-engine/engine_systems.py" + (f"; the pump inside is the {GRABCAD} walbro-in-tank-fuel-pump-gss340-1" if n == "fuel pump" else ""))
    if want("body"):
        solids, filled = BD.made()
        for n, q in solids.items():
            g = "cockpit" if "restraint" in n else "panels" if n.startswith(("firewall", "floor")) else "crash structure" if n.startswith("anti") else "bodywork"
            out[n] = Part(q, g, "teamCad", "exact", "car-body/body.py", filled=filled.get(n, []))
        for n, q in MO.made().items():
            out[n] = Part(q, "mounts", "teamCad", "exact", "car-body/mounts.py")
    if want("steering wheel"):
        s = steering_wheel()
        r = SYSTEMS["steering"]["wheel"]["diameterMm"] / 2
        out["steering wheel"] = (Part(s, "controls", "communityCad", "standIn", f"{GRABCAD} fsae-momo-steering-wheel-1") if s else
                                 Part(Plane(origin=WHEEL_AT, z_dir=steering_axis()[0]) * Solid.make_torus(r - 14, 14), "controls", source="plain ring"))
        for n, f, src in (("quick release", quick_release, "quick-release-steering-hub--1"), ("balance bar", balance_bar, "fsae-pedal-box-2, Tilton 72-260")):
            s = f()
            if s:
                out[n] = Part(s, "controls", "communityCad", "standIn", f"{GRABCAD} {src}")
    for n, p in out.items():
        if n in BOX:
            continue
        if n.startswith("link ") or (n.startswith("line ") and n.endswith("hose") and "brake" in n) or n.startswith(("half shaft", "tripod", "boot")):
            side = "L" if n.replace(" hose", "").endswith("L") else "R"
            p.wheel, p.body = ("F" if "front" in n else "R") + side, True
        elif not p.wheel:
            p.body = True
    return out
