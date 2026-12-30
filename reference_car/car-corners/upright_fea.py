"""Linear stress analysis of an upright (front_corner.py, rear_corner.py) under the load cases of link_loads.py.

    python3 upright_fea.py front|rear [mesh size, mm]

Needs build123d, gmsh and CalculiX (`ccx`, found on the PATH or inside FreeCAD). The upright carries the bearing reactions,
the caliper's drag and the six link forces; these balance, so the 3-2-1 supports that stop it drifting should carry almost
nothing. That leftover is printed as a check on the loads. Welds are not modelled: plates are joined as one solid.
"""
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import front_corner as F   # noqa: E402
import rear_corner as R    # noqa: E402

CCX = shutil.which("ccx") or "/Applications/FreeCAD.app/Contents/Resources/bin/ccx"
E, NU = 205000.0, 0.29


def mesh(step, size):
    import gmsh
    gmsh.initialize()
    gmsh.option.setNumber("General.Verbosity", 1)
    gmsh.model.occ.importShapes(step)
    gmsh.model.occ.synchronize()
    gmsh.option.setNumber("Mesh.MeshSizeMax", size)
    gmsh.option.setNumber("Mesh.MeshSizeMin", size / 3)
    gmsh.option.setNumber("Mesh.MeshSizeFromCurvature", 14)
    gmsh.option.setNumber("Mesh.Algorithm3D", 10)
    gmsh.option.setNumber("Mesh.SecondOrderLinear", 1)     # straight edges: curved ones can turn elements inside out at the bores
    gmsh.model.mesh.generate(3)

    def on_faces():
        return {t: np.unique(gmsh.model.mesh.getNodes(2, t, includeBoundary=True)[0]) for _, t in gmsh.model.getEntities(2)}
    # corner points lie exactly on the surfaces, so they identify each face (gmsh renumbers nodes in setOrder: keep the points)
    corners = {t: gmsh.model.mesh.getNodes(2, t, includeBoundary=True)[1].reshape(-1, 3) for _, t in gmsh.model.getEntities(2)}
    gmsh.model.mesh.setOrder(2)
    tags, xyz, _ = gmsh.model.mesh.getNodes()
    order = np.argsort(tags)
    tags, xyz = tags[order], xyz.reshape(-1, 3)[order]
    kinds, _, conn = gmsh.model.mesh.getElements(3)
    assert list(kinds) == [11], kinds
    tets = conn[0].reshape(-1, 10)[:, [0, 1, 2, 3, 4, 5, 6, 7, 9, 8]]     # gmsh and CalculiX swap the last two mid-side nodes
    faces = on_faces()
    gmsh.finalize()
    return tags.astype(int), xyz, tets.astype(int), faces, corners


def main():
    with tempfile.TemporaryDirectory(prefix="upright-") as work:
        analyse(work)


def analyse(work):
    axle = sys.argv[1]
    C = {"front": F, "rear": R}[axle]
    size = float(sys.argv[2]) if len(sys.argv) > 2 else 4.0
    F.export_step(C.upright(), os.path.join(work, "u.step"))
    tags, xyz, tets, faces, corners = mesh(os.path.join(work, "u.step"), size)
    at = dict(zip(tags, xyz))

    def on(test):
        return np.array(sorted({n for f, ns in faces.items() if test(corners[f]) for n in ns}))

    def bore(centre, axis, r, near=1e9):
        c, a = np.array(centre), np.array(axis) / np.linalg.norm(axis)
        return on(lambda p: np.all(np.abs(np.linalg.norm((p - c) - np.outer((p - c) @ a, a), axis=1) - r) < 0.02) and np.all(np.abs((p - c) @ a) < near))
    ends = (C.SHOULDER - F.BRG["T"], C.NUT_FACE + F.BRG["T"])
    rc = F.BRG["D"] / 2
    cups = [on(lambda p, s=s, e=e: np.all(np.abs(np.hypot(p[:, 0], p[:, 2]) - rc) < 0.02) and np.all(s * (p[:, 1] - e) > -0.02)) for s, e in ((1, ends[0]), (-1, ends[1]))]
    seats = [on(lambda p, e=e: np.all(np.abs(p[:, 1] - e) < 0.02) and np.all(np.hypot(p[:, 0], p[:, 2]) < rc + 0.02)) for e in ends]
    j = C.joints()
    holes = {k: bore(p, (0, -math.sin(math.radians(a)), math.cos(math.radians(a))), F.BOLT_HOLE / 2, F.JOINT_GAP / 2 + F.LOWER_PLATE + 1) for k, (p, a) in j.items()}
    lugs = [bore((F.CAL_D1, 0, s * F.MOUNT_HALF), (0, 1, 0), F.MOUNT_HOLE / 2) for s in (1, -1)]
    for n, g in [("cups", cups), ("seats", seats), ("holes", list(holes.values())), ("lugs", lugs)]:
        assert all(len(x) for x in g), (n, [len(x) for x in g])

    links = F.K.links(axle)
    h = F.S.hard_points(axle)
    unit = [np.subtract(q, p) / math.dist(p, q) for p, q in links]
    A = np.array([np.r_[u, np.cross(p, u)] for (p, _), u in zip(links, unit)]).T
    where = ("lower", "lower", "upper", "upper", "tie", "lower")
    steps, total = [], []
    y = C.SHOULDER - F.BRG["a"], C.NUT_FACE + F.BRG["a"]    # the bearings' pressure centres
    for name, f in F.K.cases(axle).items():
        load = {}

        def push(nodes, force, at_point, bearing=False):
            """Spread a force over a face's nodes so that its resultant passes exactly through `at_point`. `bearing` presses only
            the half it points at."""
            force = np.array(force, float)
            if not np.any(force):
                return
            d = np.array([at[n] for n in nodes]) - at_point
            w = np.maximum(0, (d * [1, 0, 1]) @ force) if bearing else np.ones(len(nodes))
            w = w / w.sum()
            # nodal force w (a + b x d): choose a and b for the force wanted and no moment about the point
            X = np.array([[[0, v[2], -v[1]], [-v[2], 0, v[0]], [v[1], -v[0], 0]] for v in d])      # X b = b x d
            C = -X                                                                                 # C f = d x f
            m = np.block([[np.eye(3), np.einsum("i,ijk->jk", w, X)], [np.einsum("i,ijk->jk", w, C), np.einsum("i,ijk,ikl->jl", w, C, X)]])
            s = np.linalg.lstsq(m, np.r_[force, 0, 0, 0], rcond=None)[0]
            for n, x, q in zip(nodes, w, X):
                load[n] = load.get(n, 0) + x * (s[:3] + q @ s[3:])
        o, i, pad = F.reactions(f, *y)
        push(cups[0], o, (0, y[0], 0), True)
        push(cups[1], i, (0, y[1], 0), True)
        push(seats[0] if f[1] < 0 else seats[1], (0, f[1], 0), (0, 0, 0))
        # caliper: the drag acts at the pads, the bolts carry it with a couple
        c, arm = 2 * F.MOUNT_HALF, (F.B.R_EFF - F.CAL_D1, F.ROTOR_Y - (F.CAL_FACE - F.BRACKET / 2))
        for s, lug in zip((1, -1), lugs):
            push(lug, (s * arm[0] * pad / c, s * arm[1] * pad / c, -pad / 2), (F.CAL_D1, F.CAL_FACE - F.BRACKET / 2, s * F.MOUNT_HALF))
        t = np.linalg.solve(A, -np.r_[f, np.cross(F.K.load_point(axle, name), f)])
        for k in holes:
            push(holes[k], sum(t[i] * unit[i] for i in range(6) if where[i] == k), j[k][0])
        steps.append((name, load))
        r = sum(np.r_[v, np.cross(at[n], v)] for n, v in load.items())
        total.append((np.linalg.norm(r[:3]), np.linalg.norm(r[3:]) / 1000))

    far = xyz[:, 1].argmin(), xyz[:, 2].argmin(), xyz[:, 2].argmax(), xyz[:, 0].argmin()
    a, b, c = tags[far[1]], tags[far[2]], tags[far[3]]
    model = "*NODE, NSET=ALL\n" + "\n".join(f"{t},{x:.6f},{y:.6f},{z:.6f}" for t, (x, y, z) in zip(tags, xyz))
    model += "\n*ELEMENT, TYPE=C3D10, ELSET=U\n" + "\n".join(f"{i}," + ",".join(map(str, e)) for i, e in enumerate(tets, 1))
    model += f"\n*NSET, NSET=FIX\n{a},{b},{c}\n*MATERIAL, NAME=S\n*ELASTIC\n{E},{NU}\n*SOLID SECTION, ELSET=U, MATERIAL=S\n"
    model += f"*BOUNDARY\n{a},1,3\n{b},1,2\n{c},2,2\n*STEP\n*STATIC\n*CLOAD\n"
    # one single-threaded solve per case, side by side: the threaded solver was seen to give different answers on repeated runs
    runs = []
    for k, (name, load) in enumerate(steps):
        with open(os.path.join(work, f"c{k}.inp"), "w") as out:
            out.write(model + "\n".join(f"{n},{q + 1},{v[q]:.6f}" for n, v in load.items() for q in range(3) if v[q]))
            out.write("\n*NODE PRINT, NSET=FIX\nRF\n*NODE FILE\nU\n*EL FILE\nS\n*END STEP\n")
        env = dict(os.environ, OMP_NUM_THREADS="1", CCX_NPROC_STIFFNESS="1", CCX_NPROC_EQUATION_SOLVER="1")
        runs.append(subprocess.Popen([CCX, f"c{k}"], cwd=work, env=env, stdout=open(os.path.join(work, f"c{k}.log"), "w"), stderr=subprocess.STDOUT))
    for r in runs:
        r.wait()
    print(f"mesh {size} mm: {len(tags)} nodes, {len(tets)} elements; bearing pressure centres at y {y[0]:.1f} and {y[1]:.1f}")
    number = re.compile(r"[ -]\d\.\d{5}E[+-]\d\d")
    out = []
    for k, ((name, _), (rf, rm)) in enumerate(zip(steps, total)):
        def read(kind):
            with open(os.path.join(work, f"c{k}.{kind}")) as f:
                return f.read()
        if "ERROR" in read("log"):
            sys.exit(read("log")[-2000:])
        blocks = re.split(r"\n -4  ", read("frd"))

        def rows(key):
            ls = [l for l in next(b for b in blocks if b.startswith(key)).split("\n") if l.startswith(" -1")]
            return np.array([int(l[3:13]) for l in ls]), np.array([[float(v) for v in number.findall(l[13:])] for l in ls])
        moved = np.linalg.norm(rows("DISP")[1][:, :3], axis=1).max()
        held = max(abs(float(v)) for l in read("dat").split("\n") if re.match(r"\s+\d+\s+\S+E", l) for v in l.split()[1:])
        n, v = rows("STRESS")
        sx, sy, sz, txy, tyz, tzx = v[:, :6].T
        vm = np.sqrt(0.5 * ((sx - sy) ** 2 + (sy - sz) ** 2 + (sz - sx) ** 2) + 3 * (txy ** 2 + tyz ** 2 + tzx ** 2))
        i = np.argsort(vm)[::-1]
        p = at[n[i[0]]]
        out.append((name, vm, n))
        print(f"  {name:22s} peak {vm[i[0]]:4.0f} MPa at ({p[0]:.0f}, {p[1]:.0f}, {p[2]:.0f}); 99.9% of nodes below {np.quantile(vm, .999):4.0f}, 99% below {np.quantile(vm, .99):4.0f};"
              f" loads out of balance {rf:.1f} N, {rm:.2f} N m; supports carry {held:.1f} N; largest movement {moved:.2f} mm")
    if "--spots" in sys.argv:       # where the stress is, so a weak plate can be found
        for name, vm, n in out:
            seen = []
            for i in np.argsort(vm)[::-1]:
                p = at[n[i]]
                if all(np.linalg.norm(p - q) > 12 for q, _ in seen):
                    seen.append((p, vm[i]))
                if len(seen) == 7:
                    break
            print(f"  {name}: " + "; ".join(f"{v:.0f} at ({p[0]:.0f},{p[1]:.0f},{p[2]:.0f})" for p, v in seen))


if __name__ == "__main__":
    main()
