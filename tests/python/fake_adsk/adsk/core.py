"""Stand-in for `adsk.core`: points, vectors, matrices, attributes and the application
object, with switches (`BEHAVIOUR`) for where real Fusion's behaviour is uncertain."""

import itertools
import math

_tokens = itertools.count(1)

# How the stand-in behaves where real Fusion's behaviour is uncertain or mode-dependent.
# Tests switch these to exercise every path through drawing.py.
BEHAVIOUR = {
    "sketch3d": "flatten",              # off-plane sketch points: "keep", "flatten" (z dropped) or "raise"
    "parametric_transform": "raise",    # Sketch.transform in a parametric design: "raise", "ignore" or "ok"
    "parametric_point_by_coords": "raise",  # ConstructionPointInput.setByPoint in a parametric design
    "offset_sign": 1,                   # -1 makes offset planes go the opposite way to their normal
}
DEFAULT_BEHAVIOUR = dict(BEHAVIOUR)


def reset_behaviour():
    BEHAVIOUR.clear()
    BEHAVIOUR.update(DEFAULT_BEHAVIOUR)


class Base:
    def __init__(self):
        self.entityToken = f"tok-{next(_tokens):05d}"
        self.attributes = Attributes(self)
        self.isValid = True

    @classmethod
    def cast(cls, obj):
        return obj if isinstance(obj, cls) else None

    @property
    def objectType(self):
        return f"adsk::fusion::{type(self).__name__}"


class Attribute:
    def __init__(self, owner, groupName, name, value):
        self._owner = owner
        self.groupName = groupName
        self.name = name
        self.value = value
        self._orphan = False

    @property
    def parent(self):
        return None if self._orphan else self._owner.entity

    def deleteMe(self):
        self._owner._items.remove(self)
        return True


class Attributes:
    def __init__(self, entity):
        self.entity = entity
        self._items = []

    def add(self, groupName, name, value):
        if not isinstance(value, str):
            raise TypeError("attribute values must be strings")
        for a in self._items:
            if a.groupName == groupName and a.name == name:
                a.value = value
                return a
        a = Attribute(self, groupName, name, value)
        self._items.append(a)
        return a

    def itemByName(self, groupName, name):
        for a in self._items:
            if a.groupName == groupName and a.name == name:
                return a
        return None

    def itemsByGroup(self, groupName):
        return [a for a in self._items if a.groupName == groupName]

    @property
    def count(self):
        return len(self._items)

    def item(self, i):
        return self._items[i]

    def __iter__(self):
        return iter(list(self._items))


def _v(a):
    return (a.x, a.y, a.z)


def _cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _unit(a):
    n = math.sqrt(_dot(a, a))
    return (a[0] / n, a[1] / n, a[2] / n)


class Point3D:
    def __init__(self, x, y, z):
        self.x, self.y, self.z = float(x), float(y), float(z)

    @staticmethod
    def create(x=0.0, y=0.0, z=0.0):
        return Point3D(x, y, z)

    def copy(self):
        return type(self)(self.x, self.y, self.z)

    def distanceTo(self, other):
        return math.dist(_v(self), _v(other))

    def asArray(self):
        return (self.x, self.y, self.z)


class Vector3D(Point3D):
    @staticmethod
    def create(x=0.0, y=0.0, z=0.0):
        return Vector3D(x, y, z)

    @property
    def length(self):
        return math.sqrt(_dot(_v(self), _v(self)))

    def normalize(self):
        n = self.length
        if n == 0:
            return False
        self.x, self.y, self.z = self.x / n, self.y / n, self.z / n
        return True

    def crossProduct(self, other):
        return Vector3D(*_cross(_v(self), _v(other)))

    def dotProduct(self, other):
        return _dot(_v(self), _v(other))


class Matrix3D:
    """Rigid transform: columns are the x, y, z axes, plus a translation."""

    def __init__(self):
        self.axes = [(1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)]
        self.origin = (0.0, 0.0, 0.0)

    @staticmethod
    def create():
        return Matrix3D()

    def copy(self):
        m = Matrix3D()
        m.axes, m.origin = list(self.axes), self.origin
        return m

    def setWithCoordinateSystem(self, origin, xAxis, yAxis, zAxis):
        self.origin = _v(origin)
        self.axes = [_v(xAxis), _v(yAxis), _v(zAxis)]
        return True

    def apply_point(self, p):
        return tuple(self.origin[i] + sum(p[k] * self.axes[k][i] for k in range(3)) for i in range(3))

    def apply_vector(self, v):
        return tuple(sum(v[k] * self.axes[k][i] for k in range(3)) for i in range(3))

    def inverse_point(self, p):
        d = tuple(p[i] - self.origin[i] for i in range(3))
        return tuple(_dot(d, self.axes[k]) for k in range(3))

    def inverse_vector(self, v):
        return tuple(_dot(v, self.axes[k]) for k in range(3))


class ValueInput:
    def __init__(self, v):
        self.realValue = float(v)

    @staticmethod
    def createByReal(v):
        return ValueInput(v)


class Plane:
    def __init__(self, origin, normal, u, v):
        self.origin, self.normal, self.uDirection, self.vDirection = origin, normal, u, v

    def matrix(self):
        m = Matrix3D()
        m.setWithCoordinateSystem(self.origin, self.uDirection, self.vDirection, self.normal)
        return m


class CurveEvaluator3D:
    def __init__(self, fn, p0, p1):
        self._fn, self._p0, self._p1 = fn, p0, p1

    def getParameterExtents(self):
        return (True, self._p0, self._p1)

    def getPointAtParameter(self, parameter):
        return (True, self._fn(parameter))


class Arc3D:
    """Arc about `center` with plane normal `normal`, sweeping counter-clockwise
    (right-hand rule about normal) from `start` through `sweep` radians."""

    def __init__(self, center, normal, start, sweep):
        self.center, self.normal, self._start, self.sweep = center, normal, start, sweep
        u = [start.x - center.x, start.y - center.y, start.z - center.z]
        self.radius = math.sqrt(sum(c * c for c in u))
        self._u = [c / self.radius for c in u]
        n = [normal.x, normal.y, normal.z]
        self._v = [n[1] * self._u[2] - n[2] * self._u[1], n[2] * self._u[0] - n[0] * self._u[2],
                   n[0] * self._u[1] - n[1] * self._u[0]]

    def point(self, t):
        c, s = math.cos(t), math.sin(t)
        return Point3D(*(cc + self.radius * (c * u + s * v)
                         for cc, u, v in zip((self.center.x, self.center.y, self.center.z), self._u, self._v)))

    @property
    def evaluator(self):
        return CurveEvaluator3D(self.point, 0.0, self.sweep)


class Circle3D:
    def __init__(self, center, normal, radius):
        self.center, self.normal, self.radius = center, normal, radius


class DialogResults:
    DialogOK = 0
    DialogCancel = 1


class DocumentTypes:
    FusionDesignDocumentType = 0


class _Viewport:
    def fit(self):
        return True


class _Documents:
    def __init__(self, app):
        self._app = app

    def add(self, documentType, visible=True):
        from . import fusion
        design = fusion.Design("Untitled")
        self._app.activeProduct = design
        return design.parentDocument


class Application:
    _instance = None

    def __init__(self):
        self.activeProduct = None
        self.userInterface = None
        self.documents = _Documents(self)
        self.activeViewport = _Viewport()
        self.version = "fake"

    @staticmethod
    def get():
        if Application._instance is None:
            Application._instance = Application()
        return Application._instance
