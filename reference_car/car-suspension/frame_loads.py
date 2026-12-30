"""Stress in the frame tubes from the rockers, dampers and wishbones that hang on them.

    python3 frame_loads.py

The frame's tubes as beams (../car-frame/stiffness.py) with the steering rack's beam. Brackets are stiff bodies welded to the tubes; their
struts are pinned bars; the engine with the differential is a stiff body on its own mounts. Loads at all four wheels at once from
../car-systems/link_loads.py (1.3 times the grip limit or a 3 g bump): every link's force at its frame end, the damper's and rocker's forces.
The car is free: its masses (../car-frame/mass.py, with the driver) resist as it accelerates. The chain's pull is left out
(../car-drivetrain/mounts_fea.py).
"""
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
CAR = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(CAR, "car-frame"), os.path.join(CAR, "car-systems"), os.path.join(CAR, "car-drivetrain"),
                os.path.join(CAR, "car-controls")]
import controls as C               # noqa: E402
import drivetrain as D              # noqa: E402
import link_loads as LL             # noqa: E402
import mass                        # noqa: E402
import stiffness as K              # noqa: E402
import suspension as S             # noqa: E402
import suspension_parts as SP      # noqa: E402

YIELD, STIFF = 435.0, 1.0e6        # MPa (4130 normalised, unwelded); N/mm at a weld
ENGINE_KG, ENGINE_AT = 68.0, np.array([-330.0, -5.0, 290.0])      # as in ../car-drivetrain/mounts_fea.py
STRUT = math.pi / 4 * (15.875 ** 2 - 13.385 ** 2)                 # mm2
RD = {}                                                           # the damper arms that suspension.py found
for _a in ("front", "rear"):
    _at = tuple(SP.rocker_frame(_a)[1]["D"])
    RD[_a] = min((math.dist(S.damper_geometry(_a, r)[5], _at), r) for r in np.arange(-90, 90.01, 0.05))[1]


def skew(r):
    return np.array([[0, r[2], -r[1]], [-r[2], 0, r[0]], [r[1], -r[0], 0]])


def link_forces(axle):
    """case -> {link: its force along itself, tension positive} on the left wheel."""
    A = np.array([np.r_[(u := np.subtract(q, p) / math.dist(p, q)), np.cross(p, u)] for p, q in LL.links(axle)]).T
    c = LL.cases(axle)
    static = c["3 g bump"][2] / 3 / LL.DYNAMIC
    c["at rest"] = (0.0, 0.0, static)
    c["cornering, inner"] = (0.0, 0.0, max(0.0, 2 * static * LL.DYNAMIC - c["cornering, outer"][2]))
    return {n: dict(zip(LL.NAMES, np.linalg.solve(A, -np.r_[F, np.cross(LL.load_point(axle, n), F)]))) for n, F in c.items()}


def forces(axle, pushrod):
    """Rocker pivot, damper's frame end, and the force on each (N) for a pushrod's push: the rocker turns freely about its axis."""
    _, A, P, Rp, Rd, M, ax = (np.array(v, dtype=float) if not isinstance(v, dict) else v for v in S.damper_geometry(axle, RD[axle]))
    u, d = (Rp - A) / np.linalg.norm(Rp - A), (Rd - M) / np.linalg.norm(Rd - M)      # pushrod on rocker, damper on rocker
    f = -pushrod * (np.cross(Rp - P, u) @ ax) / (np.cross(Rd - P, d) @ ax)
    return P, M, pushrod * u + f * d, -f * d, f


class Frame:
    """The tubes, split wherever something is fixed to them."""
    def __init__(self):
        N, el = K.mesh()
        self.N, self.el = list(N), [list(e) for e in el]

    def on(self, tube, p):
        """The node of a tube nearest p, made if there is none."""
        N, p = self.N, np.array(p, dtype=float)

        def gap(e):
            a, b = N[e[0]], N[e[1]]
            t = float(np.clip(np.dot(p - a, b - a) / np.dot(b - a, b - a), 0, 1))
            return np.linalg.norm(a + t * (b - a) - p), t
        best = min((e for e in self.el if e[3] == tube), key=lambda e: gap(e)[0])
        q = N[best[0]] + gap(best)[1] * (N[best[1]] - N[best[0]])
        for i in best[:2]:
            if np.linalg.norm(N[i] - q) < 2:
                return i
        N.append(q)
        self.el.remove(best)
        self.el += [[best[0], len(N) - 1, *best[2:]], [len(N) - 1, best[1], *best[2:]]]
        return len(N) - 1


def rear_mounts(f):
    """(bodies' reference points, welds, struts, pins): body 0 is the centre bracket, 1 and 2 the rocker mounts, 3 the engine."""
    x, zt = -580.0, 337.32
    welds = [(0, f.on("RDX", (x, y, zt))) for y in (-42.0, 0.0, 42.0)]
    struts, pins = [], []
    for b, s, e in ((1, 1, "L"), (2, -1, "R")):
        welds += [(b, f.on("RDX", (x, s * y, zt))) for y in (188.0, 219.0, 250.0)] + [(b, f.on(f"MHBS_U_{e}", (x, s * 270.0, 340.0)))]
        p, q = (np.array([x, s * v[0], v[1]]) for v in SP.REAR_STRUT)
        struts.append((("body", 0, p), ("body", b, q)))
    for tube, c, bolt, ys in (("RDX", D.RDX, D.UPPER, (73.5, -6.0, -86.5)), ("EMR_X", D.EMR, D.LOWER, (68.5, -78.0))):
        pins += [(f.on(tube, (c.X, y, c.Y)), 3, np.array([bolt.X, y, bolt.Y])) for y in ys]
    for side, (c, _, face) in D.FRONT.items():
        p = np.array([c.X, face if side == "L" else -face, c.Y])
        pins.append((f.on(f"EMF_{side}", p), 3, p))
    return [np.array([x, y, 400.0]) for y in (0, 225, -225)] + [ENGINE_AT], welds, struts, pins, {1: (1, 0), -1: (2, 0)}


def front_mounts(f):
    """Bodies 0 and 1 are the rocker feet on FBS_U, 2 and 3 the damper brackets between FBS_U and FHB."""
    ref, welds, struts = [None] * 4, [], []
    for k, s, e in ((0, 1, "L"), (1, -1, "R")):
        m = np.array([1, s, 1])
        P, M, *_ = forces("front", 1.0)
        ref[k], ref[k + 2] = P * m, M * m
        low = lambda x: np.array(tuple(SP.along_tube("FBS_U_L", x))) * m      # noqa: E731
        high = lambda x: np.array(tuple(SP.along_tube("FHB_L", x))) * m       # noqa: E731
        welds += [(k, f.on(f"FBS_U_{e}", low(P[0] + d))) for d in (-50.0, 6.0, 62.0)]
        q, r = low(P[0]), high(P[0])                              # the foot is also welded to the brace that rises from it
        welds.append((k, f.on(f"FRB_{e}", q + (r - q) * ((P[2] - 20.0 - q[2]) / (r[2] - q[2])))))
        x0 = M[0] + 19.0
        welds += [(k + 2, f.on(f"FBS_U_{e}", low(x0))), (k + 2, f.on(f"FHB_{e}", high(x0)))]
        struts.append((("body", k + 2, (M + [21, -2, -1]) * m), ("node", f.on(f"FBS_U_{e}", low(1520.0)), low(1520.0))))
    return ref, welds, struts, {1: (0, 2), -1: (1, 3)}


WITH_ENGINE = ("engine", "oil system modifications", "differential", "sprockets and chain", "intake with restrictor")
UNSPRUNG = mass.CORNERS
PEDAL_CROSS = C.CROSS_X


def masses():
    """[(kg, where, on the engine)] of everything the suspension carries, with the driver."""
    out = [(m, np.array(c, dtype=float), n in WITH_ENGINE) for n, m, c in mass.items() if not n.startswith(UNSPRUNG)]
    return out + [(mass.DRIVER[0], np.array(mass.DRIVER[1], dtype=float), False)]


def solve(load):
    """load: wheel -> {link: tension}. Returns {tube: (worst stress in MPa, where)}, the struts' tension (N) and the car's acceleration (g)."""
    f = Frame()
    beam = [f.on(f"FSD_{e}", (SP.RACK_BEAM[0], s * 236.0, SP.RACK_BEAM[1])) for e, s in (("L", 1), ("R", -1))]
    f.el.append([*beam, 1.651, "rack beam"])
    ref, welds, struts, pins, rear = rear_mounts(f)
    ref2, welds2, struts2, front = front_mounts(f)
    n0 = len(ref)
    ref = ref + ref2
    welds = welds + [(b + n0, i) for b, i in welds2]
    struts = struts + [((a[0], a[1] + n0, a[2]), (b[0], b[1] + (n0 if b[0] == 'body' else 0), b[2])) for a, b in struts2]
    who = {("rear", k): v for k, v in rear.items()} | {("front", k): tuple(b + n0 for b in v) for k, v in front.items()}
    for x in PEDAL_CROSS:                                          # under the pedal rails: 25.4 mm square tube, here a round one
        f.el.append([f.on("FBS_L_R", tuple(SP.along_tube("FBS_L_L", x)) * np.array([1, -1, 1])), f.on("FBS_L_L", tuple(SP.along_tube("FBS_L_L", x))), 1.651, "pedal rail cross"])
    pushes = []
    for wheel, forces_ in load.items():
        axle, s = "front" if wheel[0] == "F" else "rear", 1 if wheel[1] == "L" else -1
        for n, (p, q) in zip(LL.NAMES, LL.links(axle)):
            if n != "pushrod":
                m = np.array([1, s, 1])
                p, q = np.array(p) * m, np.array(q) * m
                if (axle, n) == ("front", "toe"):                 # through the rack and its two clamps into the beam
                    to = ("node", f.on("rack beam", (SP.RACK_BEAM[0], s * 110.0, SP.RACK_BEAM[1])))
                else:                                             # a bracket, welded to one or two tubes
                    to = ("body", len(ref))
                    ref.append(q)
                    welds += [(to[1], f.on(t[:-1] + wheel[1], q)) for t in SP.FRAME_TABS[f"{axle} {n}{' link' if n == 'toe' else ''}"]]
                pushes.append((to, q, forces_[n] * (p - q) / np.linalg.norm(p - q)))
    N = np.array(f.N)
    dof = 6 * (len(N) + len(ref))
    A, F, ke = np.zeros((dof, dof)), np.zeros(dof), []
    for i, j, w, m in f.el:
        d = [*range(6 * i, 6 * i + 6), *range(6 * j, 6 * j + 6)]
        k = K.element(N[i], N[j], w)
        A[np.ix_(d, d)] += k
        ke.append((i, j, d, k, w, m))

    def moves(kind, i, p):
        """How a point fixed to a body or a node moves, as a matrix on the unknowns."""
        T, o = np.zeros((3, dof)), 6 * i + (6 * len(N) if kind == "body" else 0)
        T[:, o:o + 3], T[:, o + 3:o + 6] = np.eye(3), skew(p - (ref[i] if kind == "body" else N[i]))
        return T
    for b, i in welds:
        T = moves("node", i, N[i]) - moves("body", b, N[i])
        A += STIFF * T.T @ T
        t = np.zeros(dof)                              # the weld also stops the bracket turning about the tube
        a = next(N[e[1]] - N[e[0]] for e in f.el if i in e[:2])
        a = a / np.linalg.norm(a)
        t[6 * i + 3:6 * i + 6], t[6 * (len(N) + b) + 3:6 * (len(N) + b) + 6] = a, -a
        A += STIFF * 100 * np.outer(t, t)
    for i, b, p in pins:
        T = moves("node", i, p) - moves("body", b, p)
        A += 2.0e5 * T.T @ T
    bars = []
    for a, b in struts:
        L = np.linalg.norm(b[2] - a[2])
        bars.append((((b[2] - a[2]) / L) @ (moves(*b) - moves(*a)), K.E_STEEL * STRUT / L))
        A += bars[-1][1] * np.outer(bars[-1][0], bars[-1][0])
    for wheel, forces_ in load.items():
        axle, s = "front" if wheel[0] == "F" else "rear", 1 if wheel[1] == "L" else -1
        P, M, onP, onM, _ = forces(axle, -forces_["pushrod"])
        m = np.array([1, s, 1])
        pushes += [(("body", who[axle, s][0]), P * m, onP * m), (("body", who[axle, s][1]), M * m, onM * m)]
    # the whole car as a rigid body: how it accelerates under these forces
    items = masses()
    kg = sum(m for m, *_ in items)
    cg = sum(m * c for m, c, _ in items) / kg
    inertia = sum(m * ((c - cg) @ (c - cg) * np.eye(3) - np.outer(c - cg, c - cg)) for m, c, _ in items)
    acc = sum(v for *_, v in pushes) / kg                                                       # m/s2
    spin = np.linalg.solve(inertia, sum(np.cross(p - cg, v) for _, p, v in pushes))             # 1/s2 times mm/m
    for m, c, engine in items:
        v = -m * (acc + np.cross(spin, c - cg))
        if engine:
            pushes.append((("body", 3), c, v))
        else:                                        # shared by the four nearest joints, through stiff arms
            pushes += [(("node", i), c, v / 4) for i in np.argsort(np.linalg.norm(N - c, axis=1))[:4]]
    for (kind, i), p, v in pushes:
        F += moves(kind, i, p).T @ v
    u = np.linalg.solve(A + np.eye(dof) * 1.0, F)                   # the loads balance: a soft spring everywhere only stops it drifting
    worst = {}
    for i, j, d, k, w, m in ke:
        q, a = k @ u[d], (N[j] - N[i]) / np.linalg.norm(N[j] - N[i])
        ro, ri = 12.7, 12.7 - w
        area, second = math.pi * (ro ** 2 - ri ** 2), math.pi / 4 * (ro ** 4 - ri ** 4)
        for h, n in ((0, i), (6, j)):
            mom = q[h + 3:h + 6]
            s = math.hypot(abs(q[h:h + 3] @ a) / area + np.linalg.norm(mom - (mom @ a) * a) * ro / second, math.sqrt(3) * abs(mom @ a) * ro / 2 / second)
            worst[m] = max(worst.get(m, (0, None)), (s, tuple(N[n].round(0).tolist())))
    return worst, [k * (t @ u) for t, k in bars], acc / 9.81


def cases():
    """name -> the four wheels' link forces."""
    f, r = link_forces("front"), link_forces("rear")
    four = lambda fl, fr, rl, rr: {"FL": f[fl], "FR": f[fr], "RL": r[rl], "RR": r[rr]}      # noqa: E731
    o, i, b, z = "cornering, outer", "cornering, inner", "3 g bump", "at rest"
    return {"front bump, both": four(b, b, z, z), "front bump, left": four(b, z, z, z), "front bump, right": four(z, b, z, z),
            "rear bump, both": four(z, z, b, b), "rear bump, left": four(z, z, b, z), "rear bump, right": four(z, z, z, b),
            "cornering, left outer": four(o, i, o, i), "cornering, right outer": four(i, o, i, o), "braking": four(*["braking"] * 4),
            "braking and cornering, left": four("braking and cornering", i, "braking and cornering", i),
            "braking and cornering, right": four(i, "braking and cornering", i, "braking and cornering"), "drive": four(z, z, "drive", "drive")}


def main():
    worst = {}
    for name, load in cases().items():
        w, bars, acc = solve(load)
        for m, (s, p) in w.items():
            worst[m] = max(worst.get(m, (0,)), (s, p, name))
        top = sorted(((s, m, p) for m, (s, p) in w.items()), reverse=True)[:3]
        print(f"{name:29s} ({', '.join('%.1f' % a for a in acc)}) g: " + "; ".join(f"{m} {s:.0f} MPa at {p}" for s, m, p in top) + f"; largest strut force {max(bars, key=abs):.0f} N")
    print(f"worst of each tube above 200 MPa (4130 yields at {YIELD:.0f}):")
    for m, (s, p, name) in sorted(worst.items(), key=lambda q: -q[1][0]):
        if s > 200:
            print(f"  {m:10s} {s:4.0f} MPa at {p}, {name}")


if __name__ == "__main__":
    main()
