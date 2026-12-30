"""Pictures of the whole car from the design data: car.png (three-quarter view) and car-side.png, next to this file.

    python3 reference_car/car-systems/render.py
"""
import math
import os
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt   # noqa: E402
import numpy as np                # noqa: E402
from mpl_toolkits.mplot3d.art3d import Line3DCollection, Poly3DCollection   # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import assembly   # noqa: E402

FACES = ((0, 1, 3, 2), (4, 5, 7, 6), (0, 1, 5, 4), (2, 3, 7, 6), (0, 2, 6, 4), (1, 3, 7, 5))


def box_faces(lo, hi):
    c = np.array([[x, y, z] for x in (lo[0], hi[0]) for y in (lo[1], hi[1]) for z in (lo[2], hi[2])])
    return [c[list(f)] for f in FACES]


def wheel_faces(c, r, ri, w, n=40):
    a = np.linspace(0, 2 * math.pi, n + 1)
    ring = lambda q, y: np.c_[c[0] + q * np.cos(a), np.full(n + 1, y), c[2] + q * np.sin(a)]
    y0, y1 = c[1] - w / 2, c[1] + w / 2
    out = []
    for p, q in ((ring(r, y0), ring(r, y1)), (ring(ri, y0), ring(ri, y1)), (ring(r, y0), ring(ri, y0)), (ring(r, y1), ring(ri, y1))):
        out += [np.array([p[i], p[i + 1], q[i + 1], q[i]]) for i in range(n)]
    return out


def picture(path, elev, azim, size):
    fig = plt.figure(figsize=size, dpi=130)
    ax = fig.add_axes((-0.25, -0.35, 1.5, 1.7), projection="3d", proj_type="ortho", computed_zorder=False)
    for group, items in assembly.shapes().items():
        r, g, b, o = assembly.COLOURS[group]
        rgb = (r / 255, g / 255, b / 255)
        alpha = {"bodywork": 0.07, "firewall": 0.25, "floorCloseout": 0.35, "seat": 0.35, "wheels": 0.55}.get(group, 0.8)
        for _, kind, d in items:
            if kind == "tube":
                p = np.array(d[0])
                ax.add_collection3d(Line3DCollection([p], colors=[rgb], linewidths=max(1.4, d[1] / 7.5), capstyle="round", zorder=5))
            else:
                f = box_faces(*d) if kind == "box" else wheel_faces(*d)
                ax.add_collection3d(Poly3DCollection(f, facecolor=(*rgb, alpha), edgecolor=(*rgb, 0.5) if kind == "box" else "none", linewidths=0.4, zorder=3))
    ax.set(xlim=(-920, 1900), ylim=(-700, 700), zlim=(0, 1300))
    ax.set_box_aspect((2820, 1400, 1300), zoom=1.0)
    ax.view_init(elev=elev, azim=azim)
    ax.set_axis_off()
    fig.savefig(path, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    picture(os.path.join(HERE, "car.png"), 22, 40, (12, 7.5))
    picture(os.path.join(HERE, "car-side.png"), 0, 90, (12, 6))
