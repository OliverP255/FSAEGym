"""Pipes, hoses, cables and looms as solids: bent and hollow, with the fittings on their ends.

The routes and sizes come from ../car-systems/systems.json. These ends are community CAD (see SOURCES.md in inputs/cad): AN-6
reusable hose ends, an M10 banjo, a brake tee, a spring hose clamp and a Deutsch DT plug. Without those files a line keeps plain
ends. No CAD that fits was found for the -3 and -4 hose ends, the tube nuts, the cable adjusters and the battery cable lugs: the
-3 and -4 ends are the AN-6 model scaled by thread size; the rest are modelled here.
"""
import math

from build123d import Align, Circle, Compound, Cylinder, Line, Plane, Pos, RegularPolygon, Rot, Solid, ThreePointArc, Vector, Wire, extrude, sweep
from OCP.BRepBuilderAPI import BRepBuilderAPI_GTransform, BRepBuilderAPI_Sewing
from OCP.gp import gp_GTrsf, gp_Mat
from OCP.ShapeFix import ShapeFix_Solid

MIN = (Align.CENTER, Align.CENTER, Align.MIN)
AN6 = "fittings_an/AN6-{}.step"
CLAMP, PLUG, TEE = "hose_clamp_spring/Hose Spring Clamp.IGS", "deutsch_dt/DT06-8S.step", "brake_tee_m10/T-fitting -M10 31 mm lenghth.STEP"
BANJO, BANJO_BOLT = "banjo_10mm/fitting_banjo_10_90deg.STEP", "banjo_10mm/banjo_bolt_10.STEP"
NUT, HOSE_END = 18.0, 54.0          # AN-6 straight end: nut's mouth to the socket's face, and to where the hose leaves it
BEND = 32.0                         # AN-6 90 degree end: nut's mouth to the hose's axis
IN_SOCKET = 6.0                     # how far the hose is drawn into its end

RADIUS = {"steelTube": 15.0, "stainlessBraidedPtfe": 40.0, "metalBraidedHose": 32.0, "reinforcedRubberHose": 40.0,
          "steelBowdenCable": 75.0, "sheathedCopperCable": 40.0}

SCALE = {14.0: 1.0, 11.0: 7 / 9, 6.5: 0.6}     # hose OD -> size of its end against AN-6 (thread 9/16, 7/16 and about 3/8 in)

# line -> how its two ends are made: (kind, distance from the path's end to the nut's mouth), at the start and at the end
ENDS = {
    "fuel supply to rail": (("straight", 10.0), ("straight", 0.0)),
    "fuel return from regulator": (("straight", 10.0), ("bent", 10.0)),
    "fuel tank vent": (("straight", 23.0), None),
    "coolant top hose": ("clamp", "clamp"), "coolant bottom hose": ("clamp", "clamp"), "coolant overflow": ("clamp", "clamp"),
    "coolant catch can vent": ("clamp", None), "engine breather": ("clamp", "clamp"),
    "throttle cable": ("adjuster", "adjuster"), "clutch cable": ("adjuster", "adjuster"), "gear cable": ("adjuster", "adjuster"),
    "dash loom": ("connector", "connector"), "engine loom": ("connector", "connector"),
    "battery cable": ("lug", "lug"), "starter cable": ("lug", "lug"),
}


BRAKES = {"brake front main": ("tube nut", "tee"), "brake front L hard": ("tee", "tube nut"), "brake front R hard": ("tee", "tube nut"),
          "brake rear main": ("tube nut", "tee"), "brake rear cross": ("tee", "tube nut"), "brake rear L hose": (("straight", 22.0), None)}


def ends_of(name):
    return BRAKES.get(name) or ENDS.get(name) or ((("straight", 0.0), None) if name.startswith("brake") else (None, None))


def trimmed(points, a, b):
    """The polyline without its first `a` mm and its last `b` mm."""
    def cut(ps, d):
        ps = list(ps)
        while d > 0 and len(ps) > 1:
            leg = (ps[1] - ps[0]).length
            if leg > d + 1e-6:
                ps[0] = ps[0] + (ps[1] - ps[0]) * (d / leg)
                break
            d -= leg
            ps.pop(0)
        return ps
    return cut(cut(points, a)[::-1], b)[::-1]


def wire(points, radius):
    """The polyline with an arc at each corner: `radius`, or as much as the legs allow."""
    out, at = [], points[0]
    for k in range(1, len(points) - 1):
        p, q, r = points[k - 1], points[k], points[k + 1]
        u, w = (p - q).normalized(), (r - q).normalized()
        half = math.acos(max(-1.0, min(1.0, u.dot(w)))) / 2                # half the angle between the legs
        if half > math.radians(89.99):
            continue
        room = min((p - q).length * (0.49 if k > 1 else 0.95), (r - q).length * (0.49 if k < len(points) - 2 else 0.95))
        back = min(max(radius / math.tan(half), 3.0), room)                # a shallow corner still gets a short arc
        rad = back * math.tan(half)
        a, b = q + u * back, q + w * back
        mid = q + (u + w).normalized() * (rad / math.sin(half) - rad)
        if (a - at).length > 1e-3:
            out.append(Line(at, a))
        out.append(ThreePointArc(a, mid, b))
        at = b
    if (points[-1] - at).length > 1e-3:
        out.append(Line(at, points[-1]))
    return Wire(out)


def hose(points, od, bore, radius):
    w = wire(points, radius)
    pl = Plane(w @ 0, z_dir=w % 0)
    return sweep(pl * (Circle(od / 2) - Circle(bore / 2)), path=w)


def bar(at, along, a, b, r, ri=0.0):
    pl = Plane(at, z_dir=along)
    s = pl * Pos(0, 0, a) * Cylinder(r, b - a, align=MIN)
    return s - pl * Pos(0, 0, a - 1) * Cylinder(ri, b - a + 2, align=MIN) if ri else s


def hexagon(at, along, a, b, flats, ri=0.0):
    pl = Plane(at, z_dir=along)
    s = pl * Pos(0, 0, a) * extrude(RegularPolygon(flats / 2 / math.cos(math.pi / 6), 6), b - a)
    return s - pl * Pos(0, 0, a - 1) * Cylinder(ri, b - a + 2, align=MIN) if ri else s


def straight_end(read, place, at, along, k, side):
    """An AN hose end whose nut's mouth is at `at`; its hose leaves towards `along`. `side`: a direction that a flat faces."""
    s = read(AN6.format("straight"))
    if s is None:
        return None
    s = s if k == 1 else s.scale(k)
    along = along.normalized()
    y = side - along * side.dot(along)
    if y.length < 1e-6:
        y = Vector(0, 0, 1) - along * along.Z
    return place(s, at + along * (NUT * k), -along, y)                     # file: hose towards -x, nut's mouth at +18, flats face y


def bent_end(read, place, at, out, along, k):
    """A 90 degree AN hose end: its nut's mouth at `at`, the port facing `out`; the hose leaves towards `along`."""
    s = read(AN6.format("90"))
    if s is None:
        return None
    s = s if k == 1 else s.scale(k)
    return place(s, at + out.normalized() * (BEND * k) + along.normalized() * (14.0 * k), -along, -out)     # file: nut along +y at x 14


def solid_of(s):
    """The solid that a file's loose surfaces enclose."""
    sew = BRepBuilderAPI_Sewing(0.05)
    for f in s.faces():
        sew.Add(f.wrapped)
    sew.Perform()
    shells = Compound(sew.SewedShape()).shells()
    fixed = ShapeFix_Solid().SolidFromShell(max(shells, key=lambda q: q.area).wrapped)
    return Compound(children=[Solid(fixed)])


def clamp(read, place, at, along, r):
    """A constant-tension spring clamp, its middle at `at`, on a hose of radius r. The model fits a 9 mm radius: it is stretched to r,
    and in width by at most a fifth."""
    s = read(CLAMP, solid_of)
    if s is None:
        pl = Plane(at, z_dir=along)
        return pl * Pos(0, 0, -5) * (Cylinder(r + 1.25, 10, align=MIN) - Cylinder(r + 0.05, 30))
    k, w = (r + 0.05) / 9.0, min((r + 0.05) / 9.0, 1.2)
    g = gp_GTrsf()
    g.SetVectorialPart(gp_Mat(k, 0, 0, 0, k, 0, 0, 0, w))
    s = Compound(BRepBuilderAPI_GTransform(s.wrapped, g, True).Shape())
    x = Vector(1, 0, 0) if abs(along.X) < 0.9 else Vector(0, 1, 0)
    y = along.cross(x).normalized()
    return place(s, at, y.cross(along), y)


def _rect(w, h):
    from build123d import Rectangle
    return Rectangle(w, h)


def tube_nut(at, along, r):
    """A 3/16 in tube nut with its sleeve on the tube, the flare at `at`."""
    return hexagon(at, along, 0, 11, 11.1, r) + bar(at, along, 11, 17, 4.2, r)


def adjuster(at, along, r):
    """An M8 threaded cable adjuster with two lock nuts; the conduit seats in its end."""
    return bar(at, along, 0, 30, 4.0, 1.2) + hexagon(at, along, 6, 11, 13.0, 3.9) + hexagon(at, along, 14, 19, 13.0, 3.9) + bar(at, along, 30, 38, max(r + 1.0, 4.5), r)


def connector(read, place, at, along, r):
    """A sealed 8-way loom plug, its mating face at `at`, and a boot behind it where the loom's wires fan out."""
    x = Vector(0, 0, 1) if abs(along.Z) < 0.9 else Vector(1, 0, 0)
    x = (x - along * along.dot(x)).normalized()
    s = read(PLUG)
    if s is None:
        s, community = Plane(at, z_dir=along) * extrude(_rect(26, 21), 32), False
    else:
        s, community = place(s, at + along * 2.3, x, x.cross(along)), True                  # file: mating face at +z
    boot = Plane(at + along * 32.3, z_dir=along) * (Cylinder(9.8, 12, align=MIN) - Cylinder(r, 40))
    return Compound(children=[*s.solids(), *boot.solids()]), community


def tee(read, place, at, run, branch):
    """A brake tee with its three M10 tube nuts: the run along `run`, the branch towards `branch`, a mounting eye opposite."""
    s = read(TEE)
    run, branch = Vector(*run), Vector(*branch)
    return s and place(s, at, branch.cross(run), branch)


TEES = {"brake tee front": ((1602.0, 100.0, 175.0), (0, 1, 0), (0, 0, 1)), "brake tee rear": ((-640.0, 235.0, 170.0), (0, 0, 1), (0, 1, 0))}


def lug(at, along, r):
    """A crimped M8 ring terminal: barrel round the cable and a flat tongue."""
    pl = Plane(at, z_dir=along)
    tongue = pl * Rot(90, 0, 0) * Pos(0, 0, -1) * extrude(Circle(8.0) - Circle(4.2), 2)
    neck = pl * Pos(0, 0, 7) * extrude(_rect(9, 2), 8)
    return tongue + neck + bar(at, along, 14, 30, r + 1.2, r)


def line(k, read, place):
    """(shape, geometry, match, source) of one line of systems.json."""
    pts = [Vector(*p) for p in k["path"]]
    od, r, size = k["odMm"], k["odMm"] / 2, SCALE.get(k["odMm"], 1.0)
    made, cuts, found = [], [], []
    for end, ps in zip(ends_of(k["id"]), (pts, pts[::-1])):
        cut, at, along = 0.0, ps[0], (ps[1] - ps[0]).normalized()
        if isinstance(end, tuple):
            kind, off = end
            if kind == "straight":
                on = trimmed(ps, off, 0)
                along = (on[1] - on[0]).normalized()
                s = straight_end(read, place, on[0], along, size, Vector(0, 1, 0))
                cut = off + HOSE_END * size - IN_SOCKET * size
            else:                                                          # the path's last leg is the nut's axis, the one before it the hose's
                hose_way = (ps[2] - ps[1]).normalized()
                s = bent_end(read, place, at + along * off, along, hose_way, size)
                cut = (ps[1] - ps[0]).length + 50.0 * size - IN_SOCKET * size
            if s is None:
                cut = 0.0
            else:
                made.append(s)
                found.append("collection-aluminium-jic-fittings-sae-j514-1" + ("" if size == 1.0 else ", scaled to this hose"))
        elif end == "clamp":
            made.append(clamp(read, place, at + along * 14, along, r))
            found.append("metal-hose-spring-clamp-1, fitted to this hose")
        elif end == "tube nut":
            made.append(tube_nut(at, along, r))
        elif end == "adjuster":
            made.append(adjuster(at, along, r))
            cut = 31.0
        elif end == "connector":
            q, community = connector(read, place, at, along, r)
            made.append(q)
            found += ["deutsch-connectors-dt-series-1 (DT06-8S)"] * community
            cut = 33.0
        elif end == "tee":
            cut = 10.0                                                     # inside the tee's own nut
        elif end == "lug":
            made.append(lug(at, along, r))
            cut = 15.0
        cuts.append(cut)
    body = hose(trimmed(pts, *cuts), od, k["idMm"], max(RADIUS[k["construction"]], 1.5 * od if od > 30 else 0))
    shape = Compound(children=[s for q in [body, *made] for s in q.solids()])
    if found:
        return shape, "communityCad", "exact" if size == 1.0 and "AN-6" in k["basis"] else "standIn", "route and hose from car-systems/systems.json; GrabCAD community model of its ends: " + "; ".join(dict.fromkeys(found))
    return shape, "teamCad", "exact", "car-assembly/line_parts.py on car-systems/systems.json's route"


def banjo(read, place, port, inboard, offset):
    """The banjo end of a brake hose and its bolt, at a caliper's inlet. port: middle of the inlet's face; inboard: the way it faces;
    offset: the way from the bolt to the hose. Hose leaves 21.5 mm along `offset` and 30.7 mm further inboard than the eye."""
    eye, bolt = read(BANJO), read(BANJO_BOLT)
    if eye is None or bolt is None:
        return None
    port, inboard, offset = Vector(*port), Vector(*inboard).normalized(), Vector(*offset).normalized()
    middle = port + inboard * 6.1                                          # a 1 mm copper washer on each side of the 10.2 mm eye
    parts = [place(eye, middle, -offset, -inboard), place(bolt, middle + inboard * 11.95, offset, -inboard)]
    for s in (-1, 1):
        parts.append(bar(middle + inboard * (s * 5.6), inboard, -0.45, 0.45, 7.4, 5.1))
    return Compound(children=[q for p in parts for q in p.solids()])
