"""Strength of the differential carriers, the engine's front brackets, the mount bolts and the frame tubes they hang on.

    python3 mounts_fea.py          # frame tubes and bolts, then CalculiX on both carriers and a front bracket (about a minute)
    python3 mounts_fea.py 3        # with a 3 mm mesh instead of 5 mm (slower)
    python3 mounts_fea.py left     # only the left carrier

The engine and left carrier are one stiff body, the right carrier another; both hang on the frame's tubes at their tabs (the tubes as
beams, ../car-frame/stiffness.py). The chain's pull closes inside the engine: only the torque to the wheels and the masses reach the
frame, plus what the right carrier carries. Welds, preload and fatigue are not calculated.
"""
import math
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ProcessPoolExecutor

import numpy as np

import drivetrain as D
sys.path.insert(0, os.path.join(D.CAR, "car-frame"))
import frame       # noqa: E402
import stiffness as K      # noqa: E402
import upright_fea as U    # noqa: E402
from build123d import export_step      # noqa: E402

ALU = dict(E=71700.0, nu=0.33, yield_=503.0, name="7075-T6")
STEEL = dict(E=205000.0, nu=0.29, yield_=435.0, name="4130 normalised")
UNIT_KG, UNIT_AT = 68.0, (-330.0, -5.0, 290.0)      # engine, fluids, differential and chain, ESTIMATE
STIFF = 2.0e5                                        # N/mm at each mount
G = 9.81


def axis3(c, y):
    return np.array([c.X, y, c.Y])


def frame_loads():
    """Per load case: the force of the tubes on every mount (N) and the worst tube stress."""
    f = D.loads()
    mem = {m[0]: m for m in frame.members()}
    # mounts: name -> (tube, point on the tube, bolt, body)
    P = {}
    for n, tube, c, bolt, ys, body in (("rear upper L", "RDX", D.RDX, D.UPPER, 73.5, 0), ("rear upper R", "RDX", D.RDX, D.UPPER, -86.5, 0),
                                       ("rear lower L", "EMR_X", D.EMR, D.LOWER, 68.5, 0), ("rear lower R", "EMR_X", D.EMR, D.LOWER, -78.0, 0),
                                       ("carrier R upper", "RDX", D.RDX, D.TAB_U, D.BEARING_Y["R"], 1), ("carrier R lower", "EMR_X", D.EMR, D.TAB_L, D.BEARING_Y["R"], 1)):
        P[n] = (tube, axis3(c, ys), axis3(bolt, ys), body)
    for s, (c, _, face) in D.FRONT.items():
        k = 1 if s == "L" else -1
        a, b = (np.array(tuple(v)) for v in D.frame_line(f"EMF_{s}"))
        P[f"front {s}"] = (f"EMF_{s}", a + (b - a) * (c.X - a[0]) / (b[0] - a[0]), axis3(c, k * face), 0)
    # split the tubes at the mounts
    N, el = K.mesh()
    N, el = list(N), [list(e) for e in el]
    at = {}
    for n, (tube, p, *_) in P.items():
        for e in [e for e in el if e[3] == tube]:
            a, b = N[e[0]], N[e[1]]
            t = np.dot(p - a, b - a) / np.dot(b - a, b - a)
            if -1e-6 <= t <= 1 + 1e-6 and np.linalg.norm(a + t * (b - a) - p) < 1.5:
                N.append(a + t * (b - a))
                el.remove(e)
                el += [[e[0], len(N) - 1, e[2], tube], [len(N) - 1, e[1], e[2], tube]]
                at[n] = len(N) - 1
                break
        assert n in at, n
    N = np.array(N)
    dof = 6 * len(N) + 12
    A = np.zeros((dof, dof))
    ke = {}
    for i, j, w, m in el:
        d = [*range(6 * i, 6 * i + 6), *range(6 * j, 6 * j + 6)]
        k = K.element(N[i], N[j], w)
        A[np.ix_(d, d)] += k
        ke[i, j] = (d, k, w, m)
    ref = [np.array(UNIT_AT), axis3(D.Vector(*D.AXIS), D.BEARING_Y["R"])]
    skew = lambda r: np.array([[0, r[2], -r[1]], [-r[2], 0, r[0]], [r[1], -r[0], 0]])      # noqa: E731  (turn x r as a matrix on the turn)
    tie = {}
    for n, (_, p, bolt, body) in P.items():
        T = np.zeros((3, dof))
        i, o = 6 * at[n], 6 * len(N) + 6 * body
        T[:, i:i + 3], T[:, i + 3:i + 6] = np.eye(3), skew(bolt - N[at[n]])
        T[:, o:o + 3], T[:, o + 3:o + 6] = -np.eye(3), -skew(bolt - ref[body])
        tie[n] = T
        A += STIFF * T.T @ T
    held = [i for i in range(len(N)) if N[i][0] < -800 or abs(N[i][0]) < 1 and N[i][2] < 400]
    free = np.setdiff1d(np.arange(dof), [6 * i + k for i in held for k in range(3)])
    free = np.array([d for d in free if A[d, d] > 0])
    chain = np.array([D._u.X, 0, D._u.Y])
    top = D._w * D.pitch_r(D.N1) + D.Vector(*D.DRIVE)      # the tight run passes here
    out = {}
    for case, pull, acc in (("clutch drop", f["peak"], (0.6, 0, -1)), ("3 g bump", 0.0, (0, 0, -3)), ("1.6 g corner on power", f["steady"], (0, -1.6, -1)),
                            ("1.6 g corner the other way", f["steady"], (0, 1.6, -1)), ("1.6 g braking", 0.0, (-1.6, 0, -1))):
        F = np.zeros(dof)

        def push(body, p, v):
            o = 6 * len(N) + 6 * body
            F[o:o + 3] += v
            F[o + 3:o + 6] += np.cross(np.asarray(p) - ref[body], v)
        r = pull / f["peak"]
        push(0, UNIT_AT, UNIT_KG * G * np.array(acc) * [-1 if acc[0] > 0 else 1, 1, 1])
        push(0, axis3(top, D.Y), -chain * pull)
        push(0, axis3(D.Vector(*D.AXIS), D.BEARING_Y["L"]), chain * f["L"] * r)
        push(1, axis3(D.Vector(*D.AXIS), D.BEARING_Y["R"]), chain * f["R"] * r)
        u = np.zeros(dof)
        # the right carrier may swing about its bolts' line; the differential holds it, so it is stiffened there
        B_ = A.copy()
        o = 6 * len(N) + 6
        for k in range(3, 6):
            B_[o + k, o + k] += 1e7
        u[free] = np.linalg.solve(B_[np.ix_(free, free)], F[free])
        react = {n: STIFF * tie[n] @ u for n in tie}           # what each mount pushes on its tube
        worst = (0, "")
        for (i, j), (d, k, w, m) in ke.items():
            q = k @ u[d]
            x = (N[j] - N[i]) / np.linalg.norm(N[j] - N[i])
            ro, ri = 12.7, 12.7 - w
            area, inertia = math.pi * (ro ** 2 - ri ** 2), math.pi / 4 * (ro ** 4 - ri ** 4)
            for h in (0, 6):
                axial, mom = abs(q[h:h + 3] @ x), q[h + 3:h + 6]
                tors = abs(mom @ x)
                bend = np.linalg.norm(mom - (mom @ x) * x)
                s = math.hypot(axial / area + bend * ro / inertia, math.sqrt(3) * tors * ro / (2 * inertia))
                worst = max(worst, (s, m))
        out[case] = (react, worst)
    return out


def clamped(side):
    """A carrier with its adjuster and tightened pinch bolt as one piece: the ring's split is closed by the bolt."""
    y0, y1 = D.CARRIER_Y[side]
    ring = D.ycyl(D.B, D.RING_R + 0.05, y0, y1) - D.ycyl(D.Vector(*D.AXIS), D.BRG_D / 2, y0 - 1, y1 + 1)
    back, ym = -D._u, (y0 + y1) / 2
    lug, across = D.B + back * (D.RING_R + 21.5), D.Vector(-back.Y, back.X)
    ends = [D.Vector((lug + across * k).X, ym, (lug + across * k).Y) for k in (13.4, -13.4)]
    out = D.carrier(side) + ring + D.bar(ends[0], ends[1], D.M6 / 2 + 0.05)          # the bolt fills its hole
    assert len(out.solids()) == 1, side
    return out


def solve(job):
    """CalculiX on one part: (name, MPa...). Holes held, one force spread over a face."""
    name, part, mat, size, held, faces, force, point = job
    with tempfile.TemporaryDirectory() as work:
        export_step((clamped if part[0] == "carrier" else D.front_bracket)(part[1]), os.path.join(work, "p.step"))
        tags, xyz, tets, nodes, corners = U.mesh(os.path.join(work, "p.step"), size)
        at = dict(zip(tags, xyz))

        def on(c, r, y0, y1):
            ok = lambda p: np.all(np.abs(np.hypot(p[:, 0] - c[0], p[:, 2] - c[1]) - r) < 0.05) and p[:, 1].min() > y0 - 0.1 and p[:, 1].max() < y1 + 0.1      # noqa: E731
            got = sorted({n for f, ns in nodes.items() if ok(corners[f]) for n in ns})
            assert got, (name, c, r)
            return np.array(got)
        fix = np.unique(np.concatenate([on(*h) for h in held]))
        if faces == "tube":                             # the coped ends of a front bracket
            a, b = (np.array(tuple(v)) for v in D.frame_line(f"EMF_{part[1]}"))
            x = (b - a) / np.linalg.norm(b - a)
            far = lambda p: np.linalg.norm((p - a) - np.outer((p - a) @ x, x), axis=1)      # noqa: E731
            press, fix = fix, np.array(sorted({n for f, ns in nodes.items() if np.all(np.abs(far(corners[f]) - D.TUBE_R - .02) < 0.05) for n in ns}))
        else:
            press = on(*faces)
        P = np.array([at[n] for n in press]) - point
        w = np.maximum(0, P @ (np.array(force) * [1, 0, 1])) if faces != "tube" else np.ones(len(P))
        w /= w.sum()
        X = np.array([[[0, v[2], -v[1]], [-v[2], 0, v[0]], [v[1], -v[0], 0]] for v in P])
        m = np.block([[np.eye(3), np.einsum("i,ijk->jk", w, X)], [np.einsum("i,ijk->jk", w, -X), np.einsum("i,ijk,ikl->jl", w, -X, X)]])
        s = np.linalg.lstsq(m, np.r_[force, 0, 0, 0], rcond=None)[0]
        load = {n: q * (s[:3] + x @ s[3:]) for n, q, x in zip(press, w, X)}
        with open(os.path.join(work, "c.inp"), "w") as f:
            f.write("*NODE, NSET=ALL\n" + "\n".join(f"{t},{x:.6f},{y:.6f},{z:.6f}" for t, (x, y, z) in zip(tags, xyz)))
            f.write("\n*ELEMENT, TYPE=C3D10, ELSET=U\n" + "\n".join(f"{i}," + ",".join(map(str, e)) for i, e in enumerate(tets, 1)))
            f.write(f"\n*MATERIAL, NAME=S\n*ELASTIC\n{mat['E']},{mat['nu']}\n*SOLID SECTION, ELSET=U, MATERIAL=S\n*BOUNDARY\n" + "\n".join(f"{n},1,3" for n in fix))
            f.write("\n*STEP\n*STATIC\n*CLOAD\n" + "\n".join(f"{n},{k + 1},{v[k]:.6f}" for n, v in load.items() for k in range(3)) + "\n*NODE FILE\nU\n*EL FILE\nS\n*END STEP\n")
        env = dict(os.environ, OMP_NUM_THREADS="1", CCX_NPROC_STIFFNESS="1", CCX_NPROC_EQUATION_SOLVER="1")
        subprocess.run([U.CCX, "c"], cwd=work, env=env, stdout=subprocess.DEVNULL, check=True)
        text = open(os.path.join(work, "c.frd")).read()
    number, blocks = re.compile(r"[ -]\d\.\d{5}E[+-]\d\d"), re.split(r"\n -4  ", text)

    def rows(key):
        ls = [q for q in next(b for b in blocks if b.startswith(key)).split("\n") if q.startswith(" -1")]
        return np.array([int(q[3:13]) for q in ls]), np.array([[float(v) for v in number.findall(q[13:])] for q in ls])
    n, v = rows("DISP")
    v = v[:, :3]
    there = np.isin(n, press)
    X = np.array([at[i] for i in n[there]]) - point
    turn = np.degrees(np.linalg.lstsq(np.c_[X[:, [0, 2]], np.ones(len(X))], v[there][:, 1], rcond=None)[0][:2])      # how far the bore tips over
    moved = f"loaded face moves ({', '.join('%.2f' % c for c in v[there].mean(0))}) mm and tips {np.hypot(*turn):.2f} deg"
    n, v = rows("STRESS")
    sx, sy, sz, a, b, c = v[:, :6].T
    vm = np.sqrt(0.5 * ((sx - sy) ** 2 + (sy - sz) ** 2 + (sz - sx) ** 2) + 3 * (a * a + b * b + c * c))
    # the held faces are held rigidly, which no bolt or weld is: stresses within 3 mm of them are not the part's
    from scipy.spatial import cKDTree
    q = np.array([at[i] for i in n])
    clear = cKDTree(np.array([at[i] for i in fix])).query(q)[0] > 3.0
    i = np.argmax(np.where(clear, vm, 0))
    spots = []                                        # the most stressed places, 12 mm apart
    for j in np.argsort(np.where(clear, vm, 0))[::-1]:
        if all(np.linalg.norm(q[j] - w) > 12 for _, w in spots):
            spots.append((vm[j], q[j]))
        if len(spots) == 6:
            break
    return name, mat, vm[i], q[i], np.quantile(vm[clear], .999), moved, len(tags), spots


def main():
    only = [a for a in sys.argv[1:] if a.isalpha()]
    size = next((float(a) for a in sys.argv[1:] if not a.isalpha()), 5.0)
    f = D.loads()
    res = frame_loads()
    print("case; tube of highest stress (4130, yields at 435 MPa unwelded, 180 used beside welds by the rules)")
    for case, (react, (s, m)) in res.items():
        big = max(react, key=lambda n: np.linalg.norm(react[n]))
        print(f"  {case:28s} {m:7s} {s:4.0f} MPa; largest mount load {np.linalg.norm(react[big]) / 1000:.1f} kN at {big}")
    # bolts: M10 10.9 (58 mm2, 940 MPa yield), shear on the thread area at 0.577 of yield
    can = 58.0 * 940 * 0.577 / 1000
    chain = np.array([D._u.X, D._u.Y]) * f["L"]
    r = (D.B - D.LOWER, D.UPPER - D.LOWER)
    span = r[1].length
    n_ = np.array([-r[1].Y, r[1].X]) / span                    # the upper bolt can only carry the moment; share the rest along the line
    m = r[0].X * chain[1] - r[0].Y * chain[0]
    up = -m / span * n_
    low = -chain - up
    print(f"left carrier on the engine: lower bolt {np.linalg.norm(low) / 1000:.1f} kN, upper {np.linalg.norm(up) / 1000:.1f} kN; one M10 10.9 shear plane yields at {can:.0f} kN")
    front = max((res[c][0][f"front {s}"] for c in res for s in "LR"), key=np.linalg.norm)
    side = "L" if any(np.allclose(front, res[c][0]["front L"]) for c in res) else "R"
    ch = np.array([D._u.X, 0, D._u.Y])
    yL, yR = ((min(D.CARRIER_Y[k][0], D.ARM_Y[k][0]), max(D.CARRIER_Y[k][1], D.ARM_Y[k][1])) for k in "LR")      # the bores' ends
    jobs = [("left carrier", ("carrier", "L"), ALU, size, [((D.LOWER.X, D.LOWER.Y), D.M10 / 2, 0, 90), ((D.UPPER.X, D.UPPER.Y), D.M10 / 2, 0, 90)],
             (D.AXIS, D.BRG_D / 2, *yL), ch * f["L"], axis3(D.Vector(*D.AXIS), D.BEARING_Y["L"])),
            ("right carrier", ("carrier", "R"), ALU, size, [((D.TAB_U.X, D.TAB_U.Y), D.M8 / 2, -20, 20), ((D.TAB_L.X, D.TAB_L.Y), D.M8 / 2, -20, 20)],
             (D.AXIS, D.BRG_D / 2, *yR), ch * f["R"], axis3(D.Vector(*D.AXIS), D.BEARING_Y["R"]))]
    c, _, face = D.FRONT[side]
    k = 1 if side == "L" else -1
    jobs.append((f"front bracket {side}", ("front_bracket", side), STEEL, min(size, 4.0), [((c.X, c.Y), D.M10 / 2, -400, 400)], "tube", front, axis3(c, k * face)))
    with ProcessPoolExecutor(3) as pool:
        for name, mat, peak, p, q, moved, count, spots in pool.map(solve, [j for j in jobs if not only or j[0].split()[0] in only]):
            print(f"  {name:16s} {mat['name']}: peak {peak:4.0f} MPa at ({p[0]:.0f}, {p[1]:.0f}, {p[2]:.0f}), 99.9% below {q:4.0f}; yields at {mat['yield_']:.0f} ESTIMATE, "
                  f"safety {mat['yield_'] / peak:.1f}; {moved}; {count} nodes")
            print("      highest: " + "; ".join(f"{a:.0f} at ({b[0]:.0f}, {b[1]:.0f}, {b[2]:.0f})" for a, b in spots))


if __name__ == "__main__":
    main()
