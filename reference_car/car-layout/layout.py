"""Package layout for the USD 20,000 car (mm; x forward, y left, z up, z = 0 ground; main hoop at x = 0).

    python3 reference_car/car-layout/layout.py          # writes the starting layout over layout.json
                                                   # (the car's layout.json is the Fusion export)
    In Fusion (MCP):  import layout; layout.build()  # draws every item as a named, tagged body
                      layout.export()                # reads the bodies back into layout.json

Parts come from reference_car/parts-selection/usd-20000/parts_list.csv. Every position below is a
layout choice or an estimate: the rules that can be checked before the frame exists are checked by
`lake build layout-check && .lake/build/bin/layout-check reference_car/car-layout/layout.json`.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(REPO, "fusion", "FSAEExport"))
from fsae_export import layout_export  # noqa: E402

# ---- wheels: Hoosier 18.0x6.0-10 R20 on Keizer 10 in 4-lug (medium tier)
TYRE_R, TYRE_W = 460 / 2, 206            # wheels_tyres.csv: outer diameter 460, section width 206
X_FRONT_AXLE, X_REAR_AXLE = 980.0, -650.0  # wheelbase 1630 (layout choice, see LAYOUT_NOTES)
HALF_TRACK_F, HALF_TRACK_R = 1160 / 2, 1120 / 2   # E-TF, E-TR

# ---- driver: 95th percentile male template positions (HIPS, seat back 22 deg)
HIPS, BACK_DEG = (420.0, 170.0), 22.0
_a = math.radians(BACK_DEG)
SHOULDER = (HIPS[0] - 490 * math.sin(_a), HIPS[1] + 490 * math.cos(_a))
HEAD = (SHOULDER[0] - 280 * math.sin(_a), SHOULDER[1] + 280 * math.cos(_a))
PEDAL_FACE_X = HIPS[0] + 915             # pedal face 915 mm ahead of the hips

# Boxes: name -> (x0, x1, y0, y1, z0, z1, note). ESTIMATE marks sizes not in inputs/.
BOXES = {
    "engine CBR600RR": (-470, -40, -215, 215, 110, 660,
                        "estimates_engines: 430 x 430 x 550; placed 40 mm behind the main hoop"),
    "intake and plenum, 20 mm restrictor": (-430, -80, -150, 150, 660, 900, "ESTIMATE size"),
    "fuel tank": (40, 230, -170, 170, 280, 520, "ESTIMATE 15 L box between seat back and main hoop"),
    "battery": (40, 200, -230, -130, 100, 200, "ESTIMATE; right side, low"),
    "radiator (left side pod)": (-200, 150, 280, 380, 150, 500, "ESTIMATE"),
    "differential TRE MK2": (-730, -570, -90, 90, 125, 285, "ESTIMATE 160 mm housing on the rear axle"),
    "seat Kirkey 16": (230, 700, -200, 200, 90, 700, "ESTIMATE envelope"),
    "pedal box": (1150, 1400, -150, 150, 100, 350, "front face 1400: 50 mm behind the front bulkhead"),
    "steering rack": (960, 1000, -250, 250, 210, 250, "on the front axle line"),
    "anti-intrusion plate 1.5 mm steel": (1450, 1451.5, -152.7, 152.7, 67.3, 442.7,
                                          "covers the bulkhead tube outside (welded: centreline is enough)"),
    "standard impact attenuator": (1451.5, 1651.5, -100, 100, 110, 210, "200 wide x 100 high x 200 long"),
    "exhaust silencer (right)": (-600, -250, -330, -230, 300, 420, "ESTIMATE"),
}
# What the rule checker needs to know about some boxes. It reads only these fields, never the names.
# role: what the box is (antiIntrusionPlate, impactAttenuator, pedalBox; every other box is "other").
BOX_FIELDS = {
    "anti-intrusion plate 1.5 mm steel": dict(role="antiIntrusionPlate", material="steel", construction="solid"),
    "standard impact attenuator": dict(role="impactAttenuator", kind="standardHoneycomb"),
    # F.8.6.3: the box is the envelope of the pedals at full travel and every adjustment position.
    "pedal box": dict(role="pedalBox", covers="fullTravelAndAdjustment"),
    "seat Kirkey 16": dict(role="seat"),
    "battery": dict(role="lowVoltageBattery"),
    "intake and plenum, 20 mm restrictor": dict(role="airIntake"),
    "fuel tank": dict(role="fuelSystem"),
}
# Points: name -> (x, y, z, note)
POINTS = {
    "engine output sprocket": (-400, 230, 260, "ESTIMATE; left side"),
    "primary master switch": (-20, -270, 650, "right side, at the main hoop, shoulder height"),
    "cockpit main switch": (760, 120, 560, "beside the steering wheel"),
    "brake light": (-60, 0, 500, "centreline, between wheel-centre and shoulder height (T.3.4.2.c)"),
    "steering wheel centre": (720, 0, 520, "layout choice"),
}
POINT_ROLES = {"primary master switch": "primaryMasterSwitch", "brake light": "brakeLight",
               "cockpit main switch": "control"}
SPHERES = {   # driver template circles (F.5.6.5 sizes) shown as spheres at y = 0
    "95th template hips (200 mm)": (HIPS[0], 0, HIPS[1], 100),
    "95th template shoulders (200 mm)": (SHOULDER[0], 0, SHOULDER[1], 100),
    "95th template head (300 mm)": (HEAD[0], 0, HEAD[1], 150),
}
WHEELS = {
    "FL": (X_FRONT_AXLE, HALF_TRACK_F, TYRE_R), "FR": (X_FRONT_AXLE, -HALF_TRACK_F, TYRE_R),
    "RL": (X_REAR_AXLE, HALF_TRACK_R, TYRE_R), "RR": (X_REAR_AXLE, -HALF_TRACK_R, TYRE_R),
}

LAYOUT_NOTES = [
    "Wheelbase 1630 (front axle x 980, rear x -650): the CBR600RR sits behind the main hoop, so the "
    "rear axle is behind the engine with about 255 mm sprocket-to-diff chain centres.",
    "Wheels are 460 mm diameter (chosen tyre).",
    "Mechanical throttle (IC.3.3): the ETC notice of intent deadline passed on 2026-11-09.",
]


def boxes_overlap(a, b):
    return all(a[2 * i] < b[2 * i + 1] and b[2 * i] < a[2 * i + 1] for i in range(3))


def overlaps():
    names = list(BOXES)
    return [(p, q) for i, p in enumerate(names) for q in names[i + 1:] if boxes_overlap(BOXES[p], BOXES[q])]


def to_json():
    return {
        "format": "fsae-car-layout", "formatVersion": 1, "source": "layout.py",
        "units": "mm", "axes": "x forward, y left, z up; z=0 ground; main hoop at x=0",
        "wheels": {k: {"center": [x, y, z], "radius": TYRE_R, "width": TYRE_W} for k, (x, y, z) in WHEELS.items()},
        "wheelbase": X_FRONT_AXLE - X_REAR_AXLE,
        "boxes": {k: {"min": list(v[0:6:2]), "max": list(v[1:6:2]), "role": "other", **BOX_FIELDS.get(k, {}),
                      "note": v[6]} for k, v in BOXES.items()},
        "points": {k: {"at": list(v[:3]), "role": POINT_ROLES.get(k, "other"), "note": v[3]}
                   for k, v in POINTS.items()},
        "driver95": {"hips": HIPS, "shoulder": SHOULDER, "head": HEAD, "backDeg": BACK_DEG,
                     "pedalFaceX": PEDAL_FACE_X},
        "notes": LAYOUT_NOTES,
    }


# ---------------------------------------------------------------- Fusion

def body_tags():
    """Layout attributes (group fsae) for every body build() draws: what the exporter reads back."""
    tags = {}
    for k, v in BOXES.items():
        tags[k] = {"layout": "box", "role": "other", **BOX_FIELDS.get(k, {}), "note": v[6]}
    for k, v in POINTS.items():
        tags[k] = {"layout": "point", "role": POINT_ROLES.get(k, "other"), "note": v[3]}
    for k, part in zip(SPHERES, ("hips", "shoulder", "head")):
        tags[k] = {"layout": "template", "part": part}
    for k in WHEELS:
        tags[f"tyre {k}"] = {"layout": "wheel", "wheel": k}
    return tags


def build(name="car-layout 20k"):
    """Draw the layout in a new Fusion document: one component per group, every item a named body."""
    import adsk.core
    import adsk.fusion
    app = adsk.core.Application.get()
    design = adsk.fusion.Design.cast(app.activeProduct)
    if app.activeDocument is None or app.activeDocument.name.split(" v")[0] != name:
        doc = app.documents.add(adsk.core.DocumentTypes.FusionDesignDocumentType)
        doc.name = name
        design = adsk.fusion.Design.cast(app.activeProduct)
    root = design.rootComponent
    while root.occurrences.count:      # redraw: clear an earlier (partial) layout in this document
        root.occurrences.item(0).deleteMe()
    tbm = adsk.fusion.TemporaryBRepManager.get()
    P = lambda x, y, z: adsk.core.Point3D.create(x / 10, y / 10, z / 10)   # mm -> cm

    def group(gname):
        occ = root.occurrences.addNewComponent(adsk.core.Matrix3D.create())
        occ.component.name = gname
        return occ.component

    tags = body_tags()

    def add(comp, body, bname):
        bf = comp.features.baseFeatures.add()
        bf.startEdit()
        b = comp.bRepBodies.add(body, bf)
        bf.finishEdit()
        b = comp.bRepBodies.item(comp.bRepBodies.count - 1)
        b.name = bname
        layout_export.tag_body(b, tags[bname])
        return b

    def box(comp, bname, x0, x1, y0, y1, z0, z1):
        c = P((x0 + x1) / 2, (y0 + y1) / 2, (z0 + z1) / 2)
        obb = adsk.core.OrientedBoundingBox3D.create(
            c, adsk.core.Vector3D.create(1, 0, 0), adsk.core.Vector3D.create(0, 1, 0),
            (x1 - x0) / 10, (y1 - y0) / 10, (z1 - z0) / 10)
        return add(comp, tbm.createBox(obb), bname)

    def cyl(comp, bname, a, b, r):
        return add(comp, tbm.createCylinderOrCone(P(*a), r / 10, P(*b), r / 10), bname)

    parts = group("components")
    for k, v in BOXES.items():
        box(parts, k, *v[:6])
    marks = group("points")
    for k, (x, y, z, _) in POINTS.items():
        add(marks, tbm.createSphere(P(x, y, z), 1.5), k)
    drv = group("driver 95th")
    for k, (x, y, z, r) in SPHERES.items():
        add(drv, tbm.createSphere(P(x, y, z), r / 10), k)
    whl = group("wheels")
    for k, (x, y, z) in WHEELS.items():
        cyl(whl, f"tyre {k}", (x, y - TYRE_W / 2, z), (x, y + TYRE_W / 2, z), TYRE_R)

    app.activeViewport.fit()
    return design


def export(path=os.path.join(HERE, "layout.json")):
    """In Fusion: read the drawn layout back (moved or resized bodies included) and write layout.json.
    Then check it with `.lake/build/bin/layout-check reference_car/car-layout/layout.json`."""
    import adsk.core
    import adsk.fusion
    design = adsk.fusion.Design.cast(adsk.core.Application.get().activeProduct)
    return layout_export.export_layout(design, path)


if __name__ == "__main__":
    out = os.path.join(HERE, "layout.json")
    try:
        with open(out) as f:
            current = json.load(f).get("source")
    except (OSError, ValueError):
        current = None
    if current == "fusion" and "--force" not in sys.argv:
        sys.exit("layout.json was exported from Fusion (the CAD model is the source); "
                 "re-export with layout.export() in Fusion, or pass --force to overwrite it from this script")
    with open(out, "w") as f:
        json.dump(to_json(), f, indent=1)
    print("wheelbase", X_FRONT_AXLE - X_REAR_AXLE, "| overlaps:", overlaps() or "none")
