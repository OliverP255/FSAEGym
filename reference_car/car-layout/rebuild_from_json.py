"""Rebuild the Fusion layout model from a layout.json (recovery, when the CAD model was lost).

    In Fusion:  import rebuild_from_json as R; R.rebuild()   # then layout.export() and compare

The result is the documented process run by a script: layout.build() draws the tagged base
layout, then every body is edited in CAD to match the json:

- a box is moved (Move) and resized (Press/Pull on its +x, +y, +z faces) to the json min/max;
- a point, a template sphere and a tyre are moved to the json centre;
- a box or point that build() does not draw is drawn by hand (sketch + extrude, or a 3 mm
  sphere) and tagged with layout_export.tag_body;
- a tagged body that the json does not have is removed.

Every body's tags are rewritten from the json, so role, typed fields and notes match it.
Units: json in mm, Fusion API in cm.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(REPO, "fusion", "FSAEExport"))
from fsae_export import layout_export as LE  # noqa: E402

TEMPLATE = {"hips": "95th template hips (200 mm)", "shoulder": "95th template shoulders (200 mm)",
            "head": "95th template head (300 mm)"}
BOX_TAGS = ("role",) + LE.BOX_OPTIONAL


def rebuild(path=os.path.join(HERE, "layout.json")):
    import adsk.core
    import adsk.fusion
    import layout

    with open(path) as f:
        L = json.load(f)
    design = layout.build()
    V = adsk.core.ValueInput

    def bodies():
        return {b.name: (c, b) for c in design.allComponents for b in c.bRepBodies}

    def comp(name):
        return next(c for c in design.allComponents if c.name == name)

    def bbox(b):
        m, M = b.boundingBox.minPoint, b.boundingBox.maxPoint
        return [m.x * 10, m.y * 10, m.z * 10], [M.x * 10, M.y * 10, M.z * 10]

    def move(c, b, d, label):
        if max(abs(v) for v in d) < 1e-9:
            return
        coll = adsk.core.ObjectCollection.create()
        coll.add(b)
        m = adsk.core.Matrix3D.create()
        m.translation = adsk.core.Vector3D.create(*(v / 10 for v in d))
        mi = c.features.moveFeatures.createInput2(coll)
        mi.defineAsFreeMove(m)
        c.features.moveFeatures.add(mi).name = "move " + label

    def press_pull(c, name, axis, dist):
        if abs(dist) < 1e-9:
            return
        b = bodies()[name][1]
        for f in b.faces:
            _, n = f.evaluator.getNormalAtPoint(f.pointOnFace)
            if (n.x, n.y, n.z)[axis] > 0.999:
                fi = c.features.offsetFacesFeatures.createInput([f], V.createByReal(dist / 10))
                c.features.offsetFacesFeatures.add(fi).name = "press-pull %s %s" % (name, "xyz"[axis])
                return
        raise RuntimeError("no +%s face on %r (is the box still square to the axes?)" % ("xyz"[axis], name))

    def centre_to(name, target):
        c, b = bodies()[name]
        lo, hi = bbox(b)
        move(c, b, [t - (a + z) / 2 for t, a, z in zip(target, lo, hi)], name)

    def draw_box(name, lo, hi):
        """A new box drawn by hand: rectangle sketched on a plane at its bottom, extruded up."""
        c = comp("components")
        pi = c.constructionPlanes.createInput()
        pi.setByOffset(c.xYConstructionPlane, V.createByString("%r mm" % lo[2]))
        pl = c.constructionPlanes.add(pi)
        pl.name = "%s base" % name
        sk = c.sketches.add(pl)
        sk.name = name + " outline"
        p = [sk.modelToSketchSpace(adsk.core.Point3D.create(x / 10, y / 10, lo[2] / 10))
             for x, y in ((lo[0], lo[1]), (hi[0], hi[1]))]
        sk.sketchCurves.sketchLines.addTwoPointRectangle(*p)
        ei = c.features.extrudeFeatures.createInput(sk.profiles.item(0),
                                                    adsk.fusion.FeatureOperations.NewBodyFeatureOperation)
        ei.setDistanceExtent(False, V.createByString("%r mm" % (hi[2] - lo[2])))
        ex = c.features.extrudeFeatures.add(ei)
        ex.name = "extrude " + name
        ex.bodies.item(0).name = name

    def draw_point(name, at):
        c = comp("points")
        bf = c.features.baseFeatures.add()
        bf.startEdit()
        sph = adsk.fusion.TemporaryBRepManager.get().createSphere(
            adsk.core.Point3D.create(*(v / 10 for v in at)), 1.5)
        c.bRepBodies.add(sph, bf)
        bf.finishEdit()
        c.bRepBodies.item(c.bRepBodies.count - 1).name = name

    def tag(name, attrs):
        LE.tag_body(bodies()[name][1], attrs)

    # boxes
    for name, e in L["boxes"].items():
        if name not in bodies():
            draw_box(name, e["min"], e["max"])
        else:
            c, b = bodies()[name]
            lo, hi = bbox(b)
            move(c, b, [t - v for t, v in zip(e["min"], lo)], name)
            for ax in range(3):
                lo, hi = bbox(bodies()[name][1])
                press_pull(c, name, ax, (e["max"][ax] - e["min"][ax]) - (hi[ax] - lo[ax]))
        tag(name, {"layout": "box", **{k: e[k] for k in BOX_TAGS if k in e}})
    # points
    for name, e in L["points"].items():
        if name not in bodies():
            draw_point(name, e["at"])
        else:
            centre_to(name, e["at"])
        tag(name, {"layout": "point", "role": e["role"], **({"note": e["note"]} if "note" in e else {})})
    # driver template (side view x, z; y = 0)
    for part, name in TEMPLATE.items():
        x, z = L["driver95"][part]
        centre_to(name, (x, 0, z))
    # tyres: centre only; size must already match build()'s tyre
    for w, e in L["wheels"].items():
        name = "tyre " + w
        lo, hi = bbox(bodies()[name][1])
        r, wd = (hi[0] - lo[0]) / 2, hi[1] - lo[1]
        if abs(r - e["radius"]) > 1e-6 or abs(wd - e["width"]) > 1e-6:
            raise RuntimeError("%s: json tyre %r x %r differs from the drawn tyre %r x %r"
                               % (name, e["radius"], e["width"], r, wd))
        centre_to(name, e["center"])
    # tagged bodies the json does not have
    keep = set(L["boxes"]) | set(L["points"]) | set(TEMPLATE.values()) | {"tyre " + w for w in L["wheels"]}
    for name, (c, b) in list(bodies().items()):
        if name not in keep and b.attributes.itemsByGroup("fsae"):
            b.deleteMe()
    app = adsk.core.Application.get()
    app.activeViewport.fit()
    bad = [design.timeline.item(i).name for i in range(design.timeline.count)
           if design.timeline.item(i).healthState != adsk.fusion.FeatureHealthStates.HealthyFeatureHealthState]
    if bad:
        raise RuntimeError("unhealthy timeline features: %s" % bad)
    return design


def same_layout(a, b, tol=1e-6):
    """Compare two layout dicts, numbers within tol. Returns a list of differences."""
    out = []

    def walk(x, y, at):
        if isinstance(x, dict) and isinstance(y, dict):
            for k in sorted(set(x) | set(y)):
                if k not in x or k not in y:
                    out.append("%s/%s: only in %s" % (at, k, "first" if k in x else "second"))
                else:
                    walk(x[k], y[k], "%s/%s" % (at, k))
        elif isinstance(x, list) and isinstance(y, list) and len(x) == len(y):
            for i, (p, q) in enumerate(zip(x, y)):
                walk(p, q, "%s[%d]" % (at, i))
        elif isinstance(x, (int, float)) and isinstance(y, (int, float)):
            if abs(x - y) > tol:
                out.append("%s: %r vs %r" % (at, x, y))
        elif x != y:
            out.append("%s: %r vs %r" % (at, x, y))
    walk(a, b, "")
    return out


if __name__ == "__main__":
    with open(sys.argv[1]) as f, open(sys.argv[2]) as g:
        diffs = same_layout(json.load(f), json.load(g))
    print("\n".join(diffs) or "same layout")
    sys.exit(1 if diffs else 0)
