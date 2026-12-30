"""Torsional stiffness of the bare tube frame between the front and rear suspension mounts (estimate).

    python3 reference_car/car-frame/stiffness.py

A 3D beam model of frame.py's members with rigid welded joints; roll hoop bends are square corners. The rear upper and
lower rocker-side nodes are held and a couple is applied at the front rocker and wishbone tubes. The engine is left out,
so the real car is stiffer. No rule asks for this number: it is a design check (typical student cars: 1000 to 3000 N m/deg).
"""
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import frame   # noqa: E402

E_STEEL, G_STEEL = 200000.0, 77000.0


def mesh(tol=1.0, skip=()):
    """Nodes and elements: every member split where another member's end or bend lies on it."""
    mem = [m for m in frame.members() if m[0] not in skip]
    ends = [np.array(p) for m in mem for p in m[3]]
    nodes, elems = [], []

    def node(p):
        for i, q in enumerate(nodes):
            if np.linalg.norm(q - p) < tol:
                return i
        nodes.append(p)
        return len(nodes) - 1
    for m in mem:
        for a, b in zip(m[3], m[3][1:]):
            a, b = np.array(a), np.array(b)
            L = np.linalg.norm(b - a)
            cut = {0.0, 1.0}
            for p in ends:
                t = float(np.dot(p - a, b - a) / L ** 2)
                if tol / L < t < 1 - tol / L and np.linalg.norm(a + t * (b - a) - p) < tol:
                    cut.add(round(t, 6))
            cut = sorted(cut)
            for s, e in zip(cut, cut[1:]):
                i, j = node(a + s * (b - a)), node(a + e * (b - a))
                if i != j:
                    elems.append((i, j, frame.WALL[m[2]], m[0]))
    return np.array(nodes), elems


def element(p, q, wall, od=25.4):
    d = od - 2 * wall
    A, I = math.pi / 4 * (od ** 2 - d ** 2), math.pi / 64 * (od ** 4 - d ** 4)
    L = np.linalg.norm(q - p)
    x = (q - p) / L
    y = np.cross([0, 0, 1.0] if abs(x[2]) < 0.9 else [0, 1.0, 0], x)
    y /= np.linalg.norm(y)
    R = np.array([x, y, np.cross(x, y)])
    k = np.zeros((12, 12))
    a, t = E_STEEL * A / L, G_STEEL * 2 * I / L
    k[np.ix_([0, 6], [0, 6])] = a * np.array([[1, -1], [-1, 1]])
    k[np.ix_([3, 9], [3, 9])] = t * np.array([[1, -1], [-1, 1]])
    ei = E_STEEL * I
    b = np.array([[12, 6 * L, -12, 6 * L], [6 * L, 4 * L * L, -6 * L, 2 * L * L], [-12, -6 * L, 12, -6 * L], [6 * L, 2 * L * L, -6 * L, 4 * L * L]]) * ei / L ** 3
    k[np.ix_([1, 5, 7, 11], [1, 5, 7, 11])] += b
    s = np.diag([1, -1, 1, -1])
    k[np.ix_([2, 4, 8, 10], [2, 4, 8, 10])] += s @ b @ s
    T = np.kron(np.eye(4), R)
    return T.T @ k @ T


def stiffness(couple=1.0e6, skip=()):
    """N m per degree; couple in N mm about x."""
    N, el = mesh(skip=skip)
    K = np.zeros((6 * len(N), 6 * len(N)))
    for i, j, w, _ in el:
        d = [*range(6 * i, 6 * i + 6), *range(6 * j, 6 * j + 6)]
        K[np.ix_(d, d)] += element(N[i], N[j], w)

    def near(x, side, z):
        t = np.array([x, side * 260.0, z])
        return int(np.argmin(np.linalg.norm((N - t) * [1, 1, 1], axis=1)))
    fixed = {near(-580, s, 337) for s in (1, -1)} | {near(-820, s, 330) for s in (1, -1)} | {near(-560, s, 95) for s in (1, -1)}
    free = np.array([d for i in range(len(N)) for d in range(6 * i, 6 * i + 6) if not (i in fixed and d % 6 < 3)])
    front = [min((i for i in range(len(N)) if N[i][1] * s > 0 and N[i][0] > 1000), key=lambda i: abs(N[i][0] - 1160) + 0.2 * abs(N[i][2] - 300)) for s in (1, -1)]
    arm = N[front[0]][1] - N[front[1]][1]
    F = np.zeros(6 * len(N))
    F[6 * front[0] + 2], F[6 * front[1] + 2] = couple / arm, -couple / arm
    u = np.zeros_like(F)
    u[free] = np.linalg.solve(K[np.ix_(free, free)], F[free])
    twist = math.degrees((u[6 * front[0] + 2] - u[6 * front[1] + 2]) / arm)
    return couple / 1000 / twist, N[front[0]], len(N), len(el)


if __name__ == "__main__":
    k, at, n, e = stiffness()
    print(f"torsional stiffness {k:.0f} N m/deg (bare frame, no engine); couple at the front node {tuple(at.round(0))}; {n} nodes, {e} elements")
