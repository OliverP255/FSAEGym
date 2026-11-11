"""Build fake Fusion models (using tests/python/fake_adsk) the way an agent
would in real Fusion: sketch lines and filleted arcs as tube centrelines,
tagged with `fsae_export.tagging`.

Geometry is computed in millimetre floats and handed to "Fusion" in
centimetres (value / 10), so the exporter sees realistic float noise from
fillet tangent points and arc midpoints.
"""

from __future__ import annotations

import math
import random
from typing import List, Optional, Sequence, Tuple

from adsk import core, fusion  # fake

from fsae_export import tagging

V = Tuple[float, float, float]


def sub(a: V, b: V) -> V:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def add(a: V, b: V) -> V:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def mul(k: float, a: V) -> V:
    return (k * a[0], k * a[1], k * a[2])


def dot(a: V, b: V) -> float:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a: V, b: V) -> V:
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def norm(a: V) -> float:
    return math.sqrt(dot(a, a))


def unit(a: V) -> V:
    return mul(1 / norm(a), a)


def cm(p: V) -> core.Point3D:
    return core.Point3D(p[0] / 10, p[1] / 10, p[2] / 10)


class FrameBuilder:
    def __init__(self, name: str = "Test frame", sketches: int = 1):
        self.design = fusion.Design(name)
        root = self.design.rootComponent
        self.sketches = [root.addSketch(f"Frame{i + 1}") for i in range(sketches)]
        self._shared = {}
        self.rng: Optional[random.Random] = None

    def sketch(self):
        return self.rng.choice(self.sketches) if self.rng else self.sketches[0]

    def point(self, sk, p_mm: V, share: bool = True):
        """A sketch point. Points given explicitly by the caller are shared
        between curves (like a coincident constraint); computed points are not."""
        key = (id(sk), p_mm)
        if share and key in self._shared:
            return self._shared[key]
        sp = sk.point(cm(p_mm))
        if share:
            self._shared[key] = sp
        return sp

    def tube(self, member: str, vertices: Sequence[V], radius: float, role: str,
             material: str = "steel", shape: str = "round", od: str = "25.4", wall: str = "1.65",
             reverse: Sequence[bool] = (), sketch=None) -> List:
        """Polyline through `vertices`, every corner filleted with `radius` (mm).
        Collinear interior vertices just split the line. Returns the curves."""
        sk = sketch or self.sketch()
        curves = []
        k = 0

        def rev(i: int) -> bool:
            return reverse[i] if i < len(reverse) else False

        start = self.point(sk, tuple(vertices[0]))
        start_mm = tuple(vertices[0])
        for i in range(1, len(vertices) - 1):
            a, p, b = tuple(vertices[i - 1]), tuple(vertices[i]), tuple(vertices[i + 1])
            d1, d2 = unit(sub(a, p)), unit(sub(b, p))
            c = dot(d1, d2)
            if c < -1 + 1e-12:  # straight through: split the line here
                end = self.point(sk, p)
                curves.append(self._line(sk, start, end, rev(k)))
                k += 1
                start, start_mm = end, p
                continue
            half = math.acos(max(-1.0, min(1.0, c))) / 2  # half the angle between the legs
            t = radius / math.tan(half)
            t1, t2 = add(p, mul(t, d1)), add(p, mul(t, d2))
            centre = add(p, mul(radius / math.sin(half), unit(add(d1, d2))))
            n = unit(cross(sub(t1, centre), sub(t2, centre)))
            sweep = math.pi - 2 * half
            p1 = self.point(sk, t1, share=False)
            p2 = self.point(sk, t2, share=False)
            curves.append(self._line(sk, start, p1, rev(k)))
            k += 1
            curves.append(self._arc(sk, centre, n, p1, p2, sweep, rev(k)))
            k += 1
            start, start_mm = p2, t2
        end = self.point(sk, tuple(vertices[-1]))
        curves.append(self._line(sk, start, end, rev(k)))
        tagging.tag_member(curves, member, role, material, shape, od, wall)
        return curves

    def _line(self, sk, a, b, reverse: bool):
        return sk.addLine(b, a) if reverse else sk.addLine(a, b)

    def _arc(self, sk, centre: V, n: V, p1, p2, sweep: float, reverse: bool):
        if reverse:
            return sk.addArc(cm(centre), core.Vector3D(*mul(-1, n)), p2, p1, sweep)
        return sk.addArc(cm(centre), core.Vector3D(*n), p1, p2, sweep)

    def circle(self, centre: V, normal: V, radius: float, sketch=None):
        sk = sketch or self.sketches[0]
        return sk.addCircle(cm(centre), core.Vector3D(*normal), radius / 10)


def sample_frame(name: str = "Sample FSAE frame") -> FrameBuilder:
    """A plausible steel tube frame: 27 members, 4 wheels, steering wheel.
    x forward, y left, z up (mm). Not checked against the rules."""
    fb = FrameBuilder(name)
    tagging.set_vehicle(fb.design, "IC")
    A = dict(od="25.4", wall="2.4")
    B = dict(od="25.4", wall="1.65")
    Cs = dict(od="25.4", wall="1.25")
    # Main hoop: left vertical split where the side impact tube and shoulder bar join.
    fb.tube("MH", [(0, -250, 50), (0, -250, 350), (0, -250, 700), (0, -250, 750), (0, -190, 1120),
                   (0, 190, 1120), (0, 250, 750), (0, 250, 50)], 90, "mainHoop", **A)
    fb.tube("FH", [(1000, -200, 100), (1000, -200, 350), (1000, -200, 450), (1000, -130, 650),
                   (1000, 130, 650), (1000, 200, 450), (1000, 200, 100)], 80, "frontHoop", **A)
    for s, y0, y1, yb in (("L", -250, -200, -150), ("R", 250, 200, 150)):
        fb.tube(f"SIU_{s}", [(0, y0, 350), (1000, y1, 350)], 0, "sideImpactUpper", **B)
        fb.tube(f"SIL_{s}", [(0, y0, 50), (1000, y1, 100)], 0, "sideImpactLower", **B)
        fb.tube(f"SID_{s}", [(0, y0, 50), (1000, y1, 350)], 0, "sideImpactDiagonal", **B)
        fb.tube(f"FBS_U_{s}", [(1500, yb, 450), (1000, y1, 350)], 0, "frontBulkheadSupport", **Cs)
        fb.tube(f"FBS_L_{s}", [(1500, yb, 100), (1000, y1, 100)], 0, "frontBulkheadSupport", **Cs)
        fb.tube(f"FBS_D_{s}", [(1500, yb, 100), (1000, y1, 350)], 0, "frontBulkheadSupport", **Cs)
        fb.tube(f"FHB_{s}", [(1000, -50 if s == "L" else 50, 650), (1500, yb, 450)], 0, "frontHoopBrace", **B)
        fb.tube(f"MHB_{s}", [(0, -100 if s == "L" else 100, 1120), (-600, y0 * 0.8, 250)], 0,
                "mainHoopBrace", **B)
        fb.tube(f"MHBS_L_{s}", [(-600, y0 * 0.8, 250), (0, y0, 50)], 0, "mainHoopBraceSupport", **Cs)
        fb.tube(f"MHBS_U_{s}", [(-600, y0 * 0.8, 250), (0, y0, 350)], 0, "mainHoopBraceSupport", **Cs)
    fb.tube("FB_T", [(1500, -150, 450), (1500, 150, 450)], 0, "frontBulkhead", **B)
    fb.tube("FB_B", [(1500, -150, 100), (1500, 150, 100)], 0, "frontBulkhead", **B)
    fb.tube("FB_L", [(1500, -150, 100), (1500, -150, 450)], 0, "frontBulkhead", **B)
    fb.tube("FB_R", [(1500, 150, 100), (1500, 150, 450)], 0, "frontBulkhead", **B)
    fb.tube("SHB", [(0, -250, 700), (0, 250, 700)], 0, "shoulderHarnessBar", **A)
    tagging.tag_steering_wheel(fb.circle((850, 0, 600), (-0.9578262852211514, 0, 0.28734788556634544), 135))
    for pos, c in (("FL", (1300, 600, 228.6)), ("FR", (1300, -600, 228.6)),
                   ("RL", (-250, 580, 228.6)), ("RR", (-250, -580, 228.6))):
        tagging.tag_wheel(fb.circle(c, (0, 1, 0), 228.6), pos, "177.8")
    return fb


ROLES = None  # filled lazily from the contract


def random_frame(seed: int) -> FrameBuilder:
    """A random but valid tagged model: shared joints, bends, collinear splits,
    reversed curves, several sketches, optional wheels and steering wheel."""
    from fsae_export import contract as C
    rng = random.Random(seed)
    fb = FrameBuilder(f"random-{seed}", sketches=rng.randint(1, 3))
    fb.rng = rng
    tagging.set_vehicle(fb.design, rng.choice(C.POWERTRAINS))
    hubs = [tuple(round(rng.uniform(-1500, 1500), rng.choice([0, 1, 3])) for _ in range(3))
            for _ in range(rng.randint(2, 8))]
    used_ids = set()
    for k in range(rng.randint(1, 20)):
        n_vertices = rng.randint(2, 5)
        verts: List[V] = [rng.choice(hubs) if rng.random() < 0.6 else
                          tuple(rng.uniform(-1500, 1500) for _ in range(3))]
        direction = unit(tuple(rng.gauss(0, 1) for _ in range(3)))
        radius = rng.uniform(20, 120)
        for _ in range(n_vertices - 1):
            if rng.random() < 0.25:
                new_dir = direction  # collinear split point
            else:
                for _attempt in range(100):
                    new_dir = unit(tuple(rng.gauss(0, 1) for _ in range(3)))
                    if dot(new_dir, direction) > -0.5:  # turn of at most 120 degrees
                        break
            length = rng.uniform(4 * radius + 50, 900)
            verts.append(add(verts[-1], mul(length, new_dir)))
            direction = new_dir
        if any(abs(c) > 9000 for v in verts for c in v):
            continue
        member = f"M{k}_{rng.randint(0, 999)}"
        if member in used_ids:
            continue
        used_ids.add(member)
        od = rng.choice(["12.7", "19.05", "25", "25.4", "28.575", "31.75", "38.1"])
        wall = rng.choice(["0.9", "1.25", "1.65", "2", "2.4", "3.05"])
        if 2 * float(wall) >= float(od):
            wall = "1.25"
        reverse = [rng.random() < 0.3 for _ in range(2 * n_vertices)]
        fb.tube(member, verts, radius, rng.choice(C.ROLES), rng.choice(C.MATERIALS),
                rng.choice(C.SHAPES), od, wall, reverse=reverse)
    if rng.random() < 0.5:
        tagging.tag_steering_wheel(fb.circle((rng.uniform(-500, 1500), rng.uniform(-50, 50), rng.uniform(300, 800)),
                                             unit((rng.uniform(-1, -0.5), 0, rng.uniform(0, 0.6))),
                                             rng.uniform(100, 180)))
    if rng.random() < 0.5:
        r = rng.uniform(200, 300)
        for pos, c in (("FL", (1300, 600, r)), ("FR", (1300, -600, r)), ("RL", (-250, 580, r)),
                       ("RR", (-250, -580, r))):
            tagging.tag_wheel(fb.circle(c, unit((rng.uniform(-0.1, 0.1), 1, rng.uniform(-0.1, 0.1))), r),
                              pos, rng.choice(["177.8", "203.2", "180"]))
    return fb
