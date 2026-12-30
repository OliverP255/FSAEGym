"""The whole car as one Fusion model: frame, components, wheels, suspension links, lines and hoses.

Run in Fusion with an empty design active (Text Commands, Py):

    import sys; sys.path.insert(0, ".../reference_car/car-systems"); import assembly; assembly.draw()

Everything is generated from design.json's member list (../car-frame/frame.py), ../car-layout/layout.json and
systems.json, so the assembly is a view of the design data: change the data (or the frame and layout models),
then draw again. Nothing is exported from it.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "car-frame"))

COLOURS = {   # component -> (r, g, b, opacity)
    "frame": (40, 40, 45, 255), "engine": (150, 150, 155, 255), "bodywork": (30, 90, 200, 60), "firewall": (190, 190, 195, 140),
    "floorCloseout": (190, 190, 195, 140), "exhaust": (170, 95, 40, 255), "airIntake": (60, 60, 60, 255), "fuelSystem": (200, 40, 40, 255),
    "chainGuard": (220, 170, 0, 200), "seat": (25, 25, 25, 160), "headRestraint": (60, 100, 200, 255), "impactAttenuator": (230, 200, 90, 255),
    "wheels": (20, 20, 20, 255), "links": (90, 90, 100, 255), "other parts": (110, 130, 140, 255),
    "brake lines": (220, 0, 0, 255), "fuel lines": (240, 120, 0, 255), "coolant hoses": (0, 130, 200, 255), "oil and vents": (120, 80, 30, 255),
    "cables": (0, 0, 0, 255), "wiring": (150, 0, 150, 255)}
LINE_GROUP = {"brakeFront": "brake lines", "brakeRear": "brake lines", "fuelSupply": "fuel lines", "fuelReturn": "fuel lines",
              "fuelVent": "fuel lines", "coolant": "coolant hoses", "coolantVent": "coolant hoses", "oilVent": "oil and vents",
              "throttleCable": "cables", "clutchCable": "cables", "wiring": "wiring"}


def shapes():
    """component -> [(name, kind, data)]: 'box' (min, max), 'tube' (path, od), 'wheel' (centre, radius, inner radius, width)."""
    import frame
    lay = json.load(open(os.path.join(ROOT, "car-layout", "layout.json")))
    systems = json.load(open(os.path.join(HERE, "systems.json")))
    out = {}
    for m in frame.members():
        out.setdefault("frame", []).append((m[0], "tube", (m[3], 25.4)))
    for name, b in lay["boxes"].items():
        group = b["role"] if b["role"] in COLOURS else "other parts"
        out.setdefault(group, []).append((name, "box", (b["min"], b["max"])))
    for name, w in lay["wheels"].items():
        out.setdefault("wheels", []).append((name, "wheel", (w["center"], w["radius"], 127.0, w["width"])))
    for k in systems["links"]:
        out.setdefault("links", []).append((k["id"], "tube", ([k["from"], k["to"]], k["odMm"])))
    rear = lay["wheels"]["RL"]["center"]
    for n, s, y in (("half shaft L", 1, 78.0), ("half shaft R", -1, 90.0)):
        out["links"].append((n, "tube", ([[rear[0], s * y, rear[2]], [rear[0], s * 560.0, rear[2]]], 30.0)))
    for k in systems["lines"]:
        out.setdefault(LINE_GROUP[k["system"]], []).append((k["id"], "tube", (k["path"], k["odMm"])))
    return out


def draw():
    import adsk.core
    import adsk.fusion
    app = adsk.core.Application.get()
    design = adsk.fusion.Design.cast(app.activeProduct)
    root = design.rootComponent
    if root.occurrences.count or root.bRepBodies.count:
        raise RuntimeError("draw the assembly in an empty design")
    design.designType = adsk.fusion.DesignTypes.DirectDesignType
    tmp, P, V = adsk.fusion.TemporaryBRepManager.get(), adsk.core.Point3D, adsk.core.Vector3D
    union = adsk.fusion.BooleanTypes.UnionBooleanType

    def pt(p):
        return P.create(*(c / 10.0 for c in p))

    def body(kind, data):
        if kind == "box":
            lo, hi = data
            c = pt([(a + b) / 2 for a, b in zip(lo, hi)])
            return tmp.createBox(adsk.core.OrientedBoundingBox3D.create(c, V.create(1, 0, 0), V.create(0, 1, 0),
                                                                        *((b - a) / 10.0 for a, b in zip(lo, hi))))
        if kind == "wheel":
            c, r, ri, w = data
            a, b = [c[0], c[1] - w / 2, c[2]], [c[0], c[1] + w / 2, c[2]]
            t = tmp.createCylinderOrCone(pt(a), r / 10.0, pt(b), r / 10.0)
            tmp.booleanOperation(t, tmp.createCylinderOrCone(pt(a), ri / 10.0, pt(b), ri / 10.0),
                                 adsk.fusion.BooleanTypes.DifferenceBooleanType)
            return t
        path, od = data
        path = [q for i, q in enumerate(path) if i == 0 or math.dist(q, path[i - 1]) > 0.5]
        t = None
        for i, (a, b) in enumerate(zip(path, path[1:])):
            c = tmp.createCylinderOrCone(pt(a), od / 20.0, pt(b), od / 20.0)
            if t is None:
                t = c
            else:
                tmp.booleanOperation(t, tmp.createSphere(pt(a), od / 20.0), union)
                tmp.booleanOperation(t, c, union)
        return t

    base = app.materialLibraries.itemByName("Fusion Appearance Library").appearances.itemByName("Plastic - Matte (Blue)")
    counts = {}
    for group, items in shapes().items():
        occ = root.occurrences.addNewComponent(adsk.core.Matrix3D.create())
        occ.component.name = group
        r, g, b, o = COLOURS[group]
        look = design.appearances.addByCopy(base, f"car {group}")
        for i in range(look.appearanceProperties.count):
            q = look.appearanceProperties.item(i)
            if isinstance(q, adsk.core.ColorProperty):
                q.value = adsk.core.Color.create(r, g, b, 255)
        for name, kind, data in items:
            nb = occ.component.bRepBodies.add(body(kind, data))
            nb.name = name
            nb.appearance = look
            if o < 255:      # setting any opacity, even 1.0, makes Fusion draw the body as transparent
                nb.opacity = o / 255.0
        counts[group] = len(items)
    return counts
