"""Tube frame for the USD 20,000 car, drawn around reference_car/car-layout/layout.json.

    In Fusion (MCP):  import frame; frame.build()     # new document: tubes, wheels, steering wheel, template
                      frame.redraw()                  # or: clear the active frame document and draw again
                      frame.export()                  # reference_car/car-frame/design.json (strict)
    Check:            lake exe fsae-check reference_car/car-frame/design.json
                      lake exe layout-check reference_car/car-layout/layout.json --frame reference_car/car-frame/design.json

mm; x forward, y left, z up; ground z = 0; Main Hoop at x = 0. Wheels, the driver template and the
steering wheel centre are read from layout.json, so the frame and the layout agree. Tubes are
round 4130 steel, 1 in (25.4 mm) OD, in the three walls of the parts list (tubes.csv): 2.413
(0.095 in), 1.651 (0.065 in), 1.245 (0.049 in). Every other number below is a layout choice,
with the rule it is sized for, or marked ESTIMATE.

The frame is drawn in its own document: the frame exporter reads every `fsae` attribute in a
design, so the layout's tagged bodies must not share it.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CAR = os.path.dirname(HERE)          # the folder that holds the car: car-frame, car-layout, ...
REPO = os.path.dirname(CAR)
LAYOUT = os.path.join(CAR, "car-layout", "layout.json")
sys.path.insert(0, os.path.join(REPO, "fusion", "FSAEExport"))

OD = 25.4                                     # tubes.csv: 1 in OD
WALL = {"A": 2.413, "B": 1.651, "C": 1.245}   # tubes.csv: 0.095, 0.065, 0.049 in
R_TUBE = OD / 2

P = dict(
    MH_W=305.0,        # Main Hoop half width (centreline): engine 462 wide fits inside (F.5.8.4 needs 380 inside)
    FH_W=255.0,        # Front Hoop half width at its base
    Z_BASE=62.7,       # Lower Side Impact centreline: bottom at E-RH 50 (V.1.4.2), top at 75.4 = seat bottom (T.1.5.1.a)
    Z_USIM=355.0,      # Upper Side Impact centreline: top edge 367.7, inside 340..395 (F.6.4.4.b)
    Z_MH_TOP=1270.0,   # Main Hoop top centreline: helmet about 65 mm under the hoop line (F.5.6.4.a, 50 min)
    MHB_Z=1160.0,      # Main Hoop Brace attachment: 122.7 below the top surface (F.5.9.4, 160 max), on the straight below the bend
    X_REAR=-820.0,     # rear brace node: 47 mm behind the differential (ESTIMATE housing)
    Z_REAR=330.0,      # rear brace node: the rear upper wishbone pick-ups sit on MHBS_U, above the half shafts
    Z_REAR_LOW=110.0,  # rear lower rail end: carries the rear lower wishbone pick-ups, under the differential
    Z_FSU=220.0,       # front upper wishbone rail: Front Hoop leg to the bulkhead support diagonal (roll centre, E-RCF)
    X_SID_LO=300.0,    # side impact diagonal, lower end on the lower side impact member
    X_SID_UP=600.0,    # side impact diagonal, upper end on the upper side impact member
    X_ASB=560.0,       # anti-submarine belt cross tube under the seat: belts straight down from the groin (T.2.7.2.a)
    X_RDX=-580.0,      # rear damper cross tube on the brace upper supports: the rear rocker plane; 19 mm behind the engine model; carries the upper rear engine mount
    X_EMR=-560.0,      # rear engine mount cross tube on the lower rails, at the front pick-ups of the rear lower wishbones (axle +120)
    X_FH=900.0,        # Front Hoop: 94 mm ahead of the steering wheel rim front (F.5.7.5, 250 max)
    Z_FH_TOP=700.0,    # Front Hoop top centreline: top 712.7, above the wheel rim top 646.9 (F.5.7.4)
    FHB_BEND=(0.0, 1.0),    # Front Hoop Brace end on the hoop's top bend, (cos, sin) from the bend centre: its upper end node, 12.7 below the top surface (F.6.3.4, 50 max)
    X_FHG=960.0,       # bend strut lower end on the bulkhead upper support, 23 mm behind the front damper envelope: closes a side view triangle at the bend (F.5.6.3.a)
    X_FRB=1190.0,      # front rocker brace, from the rocker's foot up to the Front Hoop Brace
    X_FB=1637.3,       # Front Bulkhead centreline: front face 1650 = the Anti Intrusion Plate's rear face
    FB_W=165.0,        # bulkhead half width: outside profile y +-177.7 (= plate); supports clear the pedal box
    Z_FB_TOP=430.0,    # bulkhead top: outside profile z 70..442.7 (= plate)
    Z_FB_BOT=82.7,     # bulkhead bottom: 20 mm nose rake over Z_BASE, bottom 70 (V.1.4.1: dive clearance 490 mm ahead of the front axle)
    Z_SHB=720.0,       # Shoulder Harness Bar: belts from the shoulder circle top run about 1.6 deg down to its top (T.2.6.1: +10..-20)
    MH_FILLET=100.0, FH_FILLET=80.0,
    STEER_R=135.0,     # ESTIMATE rim outer radius
    STEER_N=(-0.94, 0.0, 0.342),   # ESTIMATE rim plane, 20 deg from vertical
)


def layout():
    with open(LAYOUT) as f:
        return json.load(f)


def members(p=P):
    """[(id, role, size, points, fillets)]: the reference topology of the rule tests, sized to this car."""
    out = []

    def M(mid, role, size, pts, fillets=None):
        out.append((mid, role, size, [tuple(float(c) for c in q) for q in pts], fillets))

    def on(a, b, x):    # point of the line a-b at fore-aft x
        t = (x - a[0]) / (b[0] - a[0])
        return tuple(a[k] + t * (b[k] - a[k]) for k in range(3))

    def hw(x):          # side impact half width: Main Hoop to Front Hoop, linear
        return p["MH_W"] + (p["FH_W"] - p["MH_W"]) * x / p["X_FH"]

    zb, zu, zt = p["Z_BASE"], p["Z_USIM"], p["Z_MH_TOP"]
    M("MH", "mainHoop", "A", [(0, -p["MH_W"], zb), (0, -p["MH_W"], zt), (0, p["MH_W"], zt), (0, p["MH_W"], zb)],
      p["MH_FILLET"])
    M("FH", "frontHoop", "A", [(p["X_FH"], -p["FH_W"], zb), (p["X_FH"], -p["FH_W"], p["Z_FH_TOP"]),
                               (p["X_FH"], p["FH_W"], p["Z_FH_TOP"]), (p["X_FH"], p["FH_W"], zb)], p["FH_FILLET"])
    M("SHB", "shoulderHarnessBar", "A", [(0, -p["MH_W"], p["Z_SHB"]), (0, p["MH_W"], p["Z_SHB"])])
    M("MH_BASE", "structural", "C", [(0, -p["MH_W"], zb), (0, p["MH_W"], zb)])
    M("FH_BASE", "structural", "C", [(p["X_FH"], -p["FH_W"], zb), (p["X_FH"], p["FH_W"], zb)])
    rw = p["MH_W"] - 50
    M("REAR_X", "structural", "C", [(p["X_REAR"], -rw, p["Z_REAR"]), (p["X_REAR"], rw, p["Z_REAR"])])
    M("REAR_XL", "structural", "B", [(p["X_REAR"], -rw, p["Z_REAR_LOW"]), (p["X_REAR"], rw, p["Z_REAR_LOW"])])
    xf, w, ft, fb = p["X_FB"], p["FB_W"], p["Z_FB_TOP"], p["Z_FB_BOT"]
    M("FB_B", "frontBulkhead", "B", [(xf, -w, fb), (xf, w, fb)])
    M("FB_T", "frontBulkhead", "B", [(xf, -w, ft), (xf, w, ft)])
    M("FB_R", "frontBulkhead", "B", [(xf, -w, fb), (xf, -w, ft)])
    M("FB_L", "frontBulkhead", "B", [(xf, w, fb), (xf, w, ft)])
    M("FB_D", "frontBulkheadDiagonal", "C", [(xf, -w, fb), (xf, w, ft)])     # F.8.4.3.a (Standard Honeycomb)
    for sfx, s in (("R", -1), ("L", 1)):
        def S(x, z, half=None):
            return (x, s * (hw(x) if half is None else half), z)
        M(f"SIL_{sfx}", "sideImpactLower", "B", [S(0, zb), S(p["X_FH"], zb)])
        M(f"SIU_{sfx}", "sideImpactUpper", "B", [S(0, zu), S(p["X_FH"], zu)])
        # side impact bay as a W truss: the diagonal lies wholly between the hoops (F.6.4.6.a), and the two
        # outer members complete the triangles to the hoop nodes (F.6.4.6.b, F.1.17)
        xa, xb = p["X_SID_LO"], p["X_SID_UP"]
        M(f"SID_{sfx}", "sideImpactDiagonal", "B", [S(xa, zb), S(xb, zu)])
        M(f"SIW_M_{sfx}", "structural", "B", [S(0, zu), S(xa, zb)])
        M(f"SIW_F_{sfx}", "structural", "B", [S(xb, zu), S(p["X_FH"], zb)])
        rear = (p["X_REAR"], s * rw, p["Z_REAR"])
        M(f"MHB_{sfx}", "mainHoopBrace", "B", [(0, s * p["MH_W"], p["MHB_Z"]), rear])
        M(f"MHBS_L_{sfx}", "mainHoopBraceSupport", "C", [rear, S(0, zb)])
        M(f"MHBS_U_{sfx}", "mainHoopBraceSupport", "C", [rear, S(0, zu)])
        rear_low = (p["X_REAR"], s * rw, p["Z_REAR_LOW"])
        M(f"RL_{sfx}", "structural", "B", [S(0, zb), rear_low])           # rear lower rail; 1.651 wall for the wishbone's pull in a bump
        M(f"RV_{sfx}", "structural", "C", [rear_low, rear])                # rear upright
        # engine bay cross brace: Main Hoop / upper side impact node, over the brace lower support, to the rear mount
        # cross tube's node on the lower rail. It passes the front engine hanger (x -190, z 270) within 5 mm of its height
        up, lo = S(0, zu), on(S(0, zb), rear_low, p["X_EMR"])
        a, b = rear, S(0, zb)                                              # MHBS_L, crossed in side view
        ku, kl = (lo[2] - up[2]) / (lo[0] - up[0]), (b[2] - a[2]) / (b[0] - a[0])
        cross = on(a, b, (b[2] - up[2]) / (ku - kl))
        M(f"EMF_{sfx}", "structural", "C", [up, cross])
        M(f"EMA_{sfx}", "structural", "C", [cross, lo])
        fb_top = S(xf, ft, w)
        c, sn = p["FHB_BEND"]
        r = p["FH_FILLET"]
        bend = S(p["X_FH"], p["Z_FH_TOP"] - r + r * sn, p["FH_W"] - r + r * c)    # on the Front Hoop's top bend
        M(f"FHB_{sfx}", "frontHoopBrace", "B", [bend, fb_top])
        fh_u = S(p["X_FH"], zu)
        M(f"FBS_U_{sfx}", "frontBulkheadSupport", "B", [fb_top, fh_u])         # 1.651 wall: the front rocker stands on it
        tg = (p["X_FHG"] - fh_u[0]) / (fb_top[0] - fh_u[0])
        M(f"FHG_{sfx}", "structural", "C", [bend, tuple(fh_u[k] + tg * (fb_top[k] - fh_u[k]) for k in range(3))])  # F.5.6.3.a
        M(f"FBS_L_{sfx}", "frontBulkheadSupport", "C", [S(xf, fb, w), S(p["X_FH"], zb)])
        M(f"FBS_D_{sfx}", "frontBulkheadSupport", "C", [S(xf, fb, w), S(p["X_FH"], zu)])
        t = (zu - p["Z_FSU"]) / (zu - fb)                                  # where FBS_D is at Z_FSU
        fsu_end = (p["X_FH"] + t * (xf - p["X_FH"]), s * (p["FH_W"] + t * (w - p["FH_W"])), p["Z_FSU"])
        M(f"FSU_{sfx}", "structural", "C", [S(p["X_FH"], p["Z_FSU"], p["FH_W"]), fsu_end])
        M(f"FSD_{sfx}", "structural", "C", [S(p["X_FH"], zb, p["FH_W"]), fsu_end])    # triangulates FBS_L / FH / FSU / FBS_D (F.1.17)
        # the front rocker's foot, in the middle of FBS_U, is held from above and below (../car-suspension/frame_loads.py)
        def rail(a, b, x):
            return tuple(a[k] + (x - a[0]) / (b[0] - a[0]) * (b[k] - a[k]) for k in range(3))
        M(f"FRP_{sfx}", "structural", "C", [rail(fb_top, fh_u, fsu_end[0]), fsu_end])
        M(f"FRB_{sfx}", "structural", "A", [rail(fb_top, fh_u, p["X_FRB"]), rail(bend, fb_top, p["X_FRB"])])
    def at_x(mid, x):   # point of a straight member already listed, at fore-aft x
        a, b = next(m[3] for m in out if m[0] == mid)
        t = (x - a[0]) / (b[0] - a[0])
        return tuple(a[k] + t * (b[k] - a[k]) for k in range(3))
    M("RDX", "structural", "C", [at_x("MHBS_U_R", p["X_RDX"]), at_x("MHBS_U_L", p["X_RDX"])])
    for sfx in "LR":                                                       # rocker load, from RDX's ends into the engine bay brace (../car-suspension/frame_loads.py)
        M(f"RDB_{sfx}", "structural", "C", [at_x(f"MHBS_U_{sfx}", p["X_RDX"]), next(m[3][0] for m in out if m[0] == f"EMA_{sfx}")])
    M("EMR_X", "structural", "C", [at_x("RL_R", p["X_EMR"]), at_x("RL_L", p["X_EMR"])])    # rear lower engine mount
    for sfx, y in (("L", 150.0), ("R", -150.0)):                               # head restraint struts (T.2.8.5): carry its backing plate
        M(f"HRS_{sfx}", "structural", "A", [(0, y, p["Z_SHB"]), (0, y, zt)])
    M("ASB_X", "harnessAttachment", "B", [at_x("SIL_R", p["X_ASB"]), at_x("SIL_L", p["X_ASB"])])
    return out


def draw(design, p=P, lay=None):
    """Draw the frame, wheels, steering wheel and driver template into `design` with fsae_export.drawing."""
    from fsae_export import drawing
    lay = lay or layout()
    drawing.set_vehicle(design, "IC")
    for mid, role, size, pts, fil in members(p):
        drawing.draw_tube(design, mid, pts, fil, role=role, od_mm=OD, wall_mm=WALL[size])
    sw = lay["points"]["steering wheel centre"]["at"]
    n = p["STEER_N"]
    k = math.sqrt(sum(c * c for c in n))
    drawing.draw_steering_wheel(design, tuple(sw), tuple(c / k for c in n), p["STEER_R"])
    for pos, wl in sorted(lay["wheels"].items()):
        drawing.draw_wheel(design, pos, tuple(wl["center"]), (0, 1, 0), wl["radius"], wl["width"])
    t = lay["driver95"]
    hip, sh, hd = t["hips"], t["shoulder"], t["head"]
    back = math.degrees(math.atan2(hip[0] - sh[0], sh[1] - hip[1]))
    neck = math.degrees(math.atan2(sh[0] - hd[0], hd[1] - sh[1]))
    drawing.draw_driver_template(design, tuple(hip), back, neck)
    return design


def build(p=P):
    """In Fusion: a new document holding the frame."""
    from fsae_export import drawing
    design = drawing.new_design()
    draw(design, p)
    return design


def redraw():
    """In Fusion: clear the active frame document's timeline and draw the frame again (destructive)."""
    import adsk.core
    import adsk.fusion
    from fsae_export import drawing
    design = adsk.fusion.Design.cast(adsk.core.Application.get().activeProduct)
    if design.timeline.count:
        design.timeline.item(0).rollTo(True)
        design.timeline.deleteAllAfterMarker()
    # Fusion keeps the deleted tubes' fsae attributes, with no parent; the exporter warns about them
    for a in list(design.findAttributes("fsae", "")):
        if a.parent is None:
            a.deleteMe()
    drawing._offset_planes.clear()
    drawing._chosen.clear()
    draw(design)
    return design


def export(path=os.path.join(HERE, "design.json")):
    """In Fusion: export the active frame design (strict: warnings are errors)."""
    from fsae_export.fusion_adapter import active_design, export_design
    return export_design(active_design(), path, strict=True)
