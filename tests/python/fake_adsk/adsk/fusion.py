"""Stand-in for adsk.fusion: designs, components, sketches with real plane
transforms, sketch lines/arcs/circles, fillets, and construction planes/points.
Lengths are centimetres. Behaviour Fusion may or may not share is switched by
`adsk.core.BEHAVIOUR`."""

import math

from . import core
from .core import BEHAVIOUR, Base, Plane, _cross, _dot, _unit, _v


class DesignTypes:
    DirectDesignType = 0
    ParametricDesignType = 1


class Document:
    def __init__(self, name, design):
        self.name = name
        self.design = design


class Design(Base):
    def __init__(self, name="Test frame"):
        super().__init__()
        self.designType = DesignTypes.ParametricDesignType
        self.rootComponent = Component("root", self)
        self.parentDocument = Document(name, self)
        self._components = [self.rootComponent]
        self.include_design_attrs_in_find = True
        self.orphans = []   # Attribute objects whose parent entity was deleted

    @property
    def parametric(self):
        return self.designType == DesignTypes.ParametricDesignType

    def addComponent(self, name):
        c = Component(name, self)
        self._components.append(c)
        return c

    def _entities(self):
        yield self
        for comp in self._components:
            for sk in comp.sketches:
                yield from sk.curves

    def findAttributes(self, groupName, attributeName):
        out = []
        for ent in self._entities():
            if ent is self and not self.include_design_attrs_in_find:
                continue
            for a in ent.attributes:
                if a.groupName == groupName and (attributeName == "" or a.name == attributeName):
                    out.append(a)
        for a in self.orphans:
            if a.groupName == groupName and (attributeName == "" or a.name == attributeName):
                out.append(a)
        return out


class ConstructionPlane(Base):
    def __init__(self, component, geometry):
        super().__init__()
        self.component = component
        self.geometry = geometry
        self.isLightBulbOn = True
        self.name = ""

    def deleteMe(self):
        self.component.constructionPlanes._items.remove(self)
        self.isValid = False
        return True


class ConstructionPoint(Base):
    def __init__(self, component, geometry):
        super().__init__()
        self.component = component
        self.geometry = geometry
        self.isLightBulbOn = True

    def deleteMe(self):
        self.component.constructionPoints._items.remove(self)
        self.isValid = False
        return True


class ConstructionPlaneInput:
    def __init__(self):
        self.how = None

    def setByOffset(self, planarEntity, offset):
        self.how = ("offset", planarEntity, offset.realValue)
        return True

    def setByThreePoints(self, pointOne, pointTwo, pointThree):
        self.how = ("three", pointOne, pointTwo, pointThree)
        return True


def _point_of(entity):
    if isinstance(entity, ConstructionPoint):
        return entity.geometry
    if isinstance(entity, SketchPoint):
        return entity.worldGeometry
    raise TypeError("expected a construction point or sketch point")


class ConstructionPlanes:
    def __init__(self, component):
        self.component = component
        self._items = []

    def createInput(self, occurrenceForCreation=None):
        return ConstructionPlaneInput()

    def add(self, inp):
        if inp.how[0] == "offset":
            base = inp.how[1].geometry
            d = inp.how[2] * BEHAVIOUR["offset_sign"]
            n = _v(base.normal)
            o = _v(base.origin)
            geo = Plane(core.Point3D(*(o[i] + d * n[i] for i in range(3))), base.normal, base.uDirection,
                        base.vDirection)
        else:
            a, b, c = (_v(_point_of(e)) for e in inp.how[1:])
            ab = tuple(b[i] - a[i] for i in range(3))
            ac = tuple(c[i] - a[i] for i in range(3))
            n = _cross(ab, ac)
            if _dot(n, n) == 0:
                raise RuntimeError("points are collinear")
            n, u = _unit(n), _unit(ab)
            v = _cross(n, u)
            geo = Plane(core.Point3D(*a), core.Vector3D(*n), core.Vector3D(*u), core.Vector3D(*v))
        p = ConstructionPlane(self.component, geo)
        self._items.append(p)
        return p

    @property
    def count(self):
        return len(self._items)

    def __iter__(self):
        return iter(list(self._items))


class ConstructionPointInput:
    def __init__(self):
        self.how = None

    def setByThreePlanes(self, planeOne, planeTwo, planeThree):
        self.how = ("planes", planeOne, planeTwo, planeThree)
        return True

    def setByPoint(self, point):
        self.how = ("point", point)
        return True


class ConstructionPoints:
    def __init__(self, component):
        self.component = component
        self._items = []

    def createInput(self, occurrenceForCreation=None):
        return ConstructionPointInput()

    def add(self, inp):
        if inp.how[0] == "point":
            if self.component.design.parametric and BEHAVIOUR["parametric_point_by_coords"] == "raise":
                raise RuntimeError("construction point by coordinates is not supported in a parametric design")
            geo = inp.how[1].copy()
        else:
            planes = [p.geometry for p in inp.how[1:]]
            n = [_v(p.normal) for p in planes]
            d = [_dot(_v(p.normal), _v(p.origin)) for p in planes]
            det = _dot(n[0], _cross(n[1], n[2]))
            if abs(det) < 1e-12:
                raise RuntimeError("planes do not meet in a point")
            x = tuple((d[0] * _cross(n[1], n[2])[i] + d[1] * _cross(n[2], n[0])[i] + d[2] * _cross(n[0], n[1])[i]) / det
                      for i in range(3))
            geo = core.Point3D(*x)
        p = ConstructionPoint(self.component, geo)
        self._items.append(p)
        return p

    @property
    def count(self):
        return len(self._items)


class Sketches:
    def __init__(self, component):
        self.component = component
        self._items = []

    def add(self, planarEntity, occurrenceForCreation=None):
        s = Sketch("Sketch", self.component, planarEntity.geometry.matrix())
        self._items.append(s)
        return s

    @property
    def count(self):
        return len(self._items)

    def item(self, i):
        return self._items[i]

    def append(self, s):
        self._items.append(s)

    def remove(self, s):
        self._items.remove(s)

    def __iter__(self):
        return iter(list(self._items))

    def __len__(self):
        return len(self._items)


class Component(Base):
    def __init__(self, name, design):
        super().__init__()
        self.name = name
        self.design = design
        self.sketches = Sketches(self)
        self.constructionPlanes = ConstructionPlanes(self)
        self.constructionPoints = ConstructionPoints(self)
        P, V = core.Point3D, core.Vector3D
        self.xYConstructionPlane = ConstructionPlane(self, Plane(P(0, 0, 0), V(0, 0, 1), V(1, 0, 0), V(0, 1, 0)))
        self.xZConstructionPlane = ConstructionPlane(self, Plane(P(0, 0, 0), V(0, 1, 0), V(1, 0, 0), V(0, 0, -1)))
        self.yZConstructionPlane = ConstructionPlane(self, Plane(P(0, 0, 0), V(1, 0, 0), V(0, 1, 0), V(0, 0, 1)))

    def addSketch(self, name):
        s = Sketch(name, self, core.Matrix3D())
        self.sketches.append(s)
        return s


class Sketch(Base):
    def __init__(self, name, component, matrix):
        super().__init__()
        self.name = name
        self.parentComponent = component
        self._m = matrix
        self.curves = []
        self.sketchCurves = SketchCurves(self)

    # --- transforms
    @property
    def transform(self):
        return self._m.copy()

    @transform.setter
    def transform(self, m):
        if self.parentComponent.design.parametric:
            mode = BEHAVIOUR["parametric_transform"]
            if mode == "raise":
                raise RuntimeError("setting the sketch transform is not supported in a parametric design")
            if mode == "ignore":
                return
        self._m = m.copy()

    def to_model(self, p):
        return core.Point3D(*self._m.apply_point(_v(p)))

    def to_model_vector(self, v):
        return core.Vector3D(*self._m.apply_vector(_v(v)))

    def modelToSketchSpace(self, modelCoordinate):
        return core.Point3D(*self._m.inverse_point(_v(modelCoordinate)))

    def sketchToModelSpace(self, sketchCoordinate):
        return self.to_model(sketchCoordinate)

    def deleteMe(self):
        self.parentComponent.sketches.remove(self)
        self.isValid = False
        return True

    # --- point creation (applies the 3D-sketch behaviour)
    def _sketch_point(self, p):
        if isinstance(p, SketchPoint):
            if p.parentSketch is not self:
                raise RuntimeError("sketch point belongs to another sketch")
            return p
        q = p.copy()
        if abs(q.z) > 1e-12:
            mode = BEHAVIOUR["sketch3d"]
            if mode == "flatten":
                q.z = 0.0
            elif mode == "raise":
                raise RuntimeError("point is not on the sketch plane")
        return SketchPoint(self, q)

    # --- helpers used by tests/python/framegen.py (identity sketches, world coordinates)
    def point(self, p):
        return SketchPoint(self, p.copy())

    def addLine(self, sp, ep):
        c = SketchLine(self, sp, ep)
        self.curves.append(c)
        return c

    def addArc(self, center, normal, sp, ep, sweep):
        c = SketchArc(self, center, normal, sp, ep, sweep)
        self.curves.append(c)
        return c

    def addCircle(self, center, normal, radius):
        c = SketchCircle(self, center, normal, radius)
        self.curves.append(c)
        return c


class SketchCurves:
    def __init__(self, sketch):
        self.sketchLines = SketchLines(sketch)
        self.sketchArcs = SketchArcs(sketch)
        self.sketchCircles = SketchCircles(sketch)


class SketchLines:
    def __init__(self, sketch):
        self.sketch = sketch

    def addByTwoPoints(self, startPoint, endPoint):
        s = self.sketch
        return s.addLine(s._sketch_point(startPoint), s._sketch_point(endPoint))


class SketchArcs:
    def __init__(self, sketch):
        self.sketch = sketch

    def addFillet(self, firstEntity, firstEntityPoint, secondEntity, secondEntityPoint, radius):
        s = self.sketch
        shared = None
        for a in (firstEntity.startSketchPoint, firstEntity.endSketchPoint):
            if a is secondEntity.startSketchPoint or a is secondEntity.endSketchPoint:
                shared = a
        if shared is None:
            raise RuntimeError("the two lines do not share an endpoint")
        p = _v(shared.geometry)

        def far(line):
            return line.endSketchPoint if line.startSketchPoint is shared else line.startSketchPoint

        d1 = _unit(tuple(_v(far(firstEntity).geometry)[i] - p[i] for i in range(3)))
        d2 = _unit(tuple(_v(far(secondEntity).geometry)[i] - p[i] for i in range(3)))
        half = math.acos(max(-1.0, min(1.0, _dot(d1, d2)))) / 2
        t = radius / math.tan(half)
        t1 = core.Point3D(*(p[i] + t * d1[i] for i in range(3)))
        t2 = core.Point3D(*(p[i] + t * d2[i] for i in range(3)))
        bis = _unit(tuple(d1[i] + d2[i] for i in range(3)))
        c = tuple(p[i] + radius / math.sin(half) * bis[i] for i in range(3))
        n = _unit(_cross(tuple(_v(t1)[i] - c[i] for i in range(3)), tuple(_v(t2)[i] - c[i] for i in range(3))))
        sp1, sp2 = SketchPoint(s, t1), SketchPoint(s, t2)
        for line, new in ((firstEntity, sp1), (secondEntity, sp2)):
            if line.startSketchPoint is shared:
                line.startSketchPoint = new
            else:
                line.endSketchPoint = new
        return s.addArc(core.Point3D(*c), core.Vector3D(*n), sp1, sp2, math.pi - 2 * half)


class SketchCircles:
    def __init__(self, sketch):
        self.sketch = sketch

    def addByCenterRadius(self, centerPoint, radius):
        s = self.sketch
        sp = s._sketch_point(centerPoint)
        return s.addCircle(sp.geometry, core.Vector3D(0, 0, 1), radius)


class SketchPoint(Base):
    def __init__(self, sketch, p):
        super().__init__()
        self.parentSketch = sketch
        self.geometry = p   # sketch space

    @property
    def worldGeometry(self):
        return self.parentSketch.to_model(self.geometry)


class SketchCurve(Base):
    def __init__(self, sketch):
        super().__init__()
        self.parentSketch = sketch
        self.isConstruction = False

    def deleteMe(self):
        self.parentSketch.curves.remove(self)
        return True


class SketchLine(SketchCurve):
    def __init__(self, sketch, sp, ep):
        super().__init__(sketch)
        self.startSketchPoint, self.endSketchPoint = sp, ep


class SketchArc(SketchCurve):
    """center/normal are in sketch space; start/end are sketch points."""

    def __init__(self, sketch, center, normal, sp, ep, sweep):
        super().__init__(sketch)
        self.centerSketchPoint = SketchPoint(sketch, center)
        self._normal = normal
        self.startSketchPoint, self.endSketchPoint = sp, ep
        self._sweep = sweep
        self.radius = self.worldGeometry.radius

    @property
    def worldGeometry(self):
        s = self.parentSketch
        return core.Arc3D(s.to_model(self.centerSketchPoint.geometry), s.to_model_vector(self._normal),
                          self.startSketchPoint.worldGeometry, self._sweep)


class SketchCircle(SketchCurve):
    def __init__(self, sketch, center, normal, radius):
        super().__init__(sketch)
        self.centerSketchPoint = SketchPoint(sketch, center)
        self._normal = normal
        self.radius = radius

    @property
    def worldGeometry(self):
        s = self.parentSketch
        return core.Circle3D(s.to_model(self.centerSketchPoint.geometry), s.to_model_vector(self._normal),
                             self.radius)


class BRepBody(Base):
    pass
