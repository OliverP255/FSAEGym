"""Finds by numbers the tilt at which a car on springs and tyres rolls over, to cross-check the tilt test in Fsae/Rules/Tilt.lean.

It shares no formula with the checker. A pose is a solution of the car's nine force and moment balances: the weight, four springs with
droop and bump stops, two anti-roll bars, and four tyres that push up only while they touch. A tyre pushes at its contact patch, which
stays where it was on the table while the wheel above moves. An axle's two tyres share its side force in proportion to their loads, and
the downhill one gives sideways by its stiffness. The table tilts in steps, each pose starting from the last, until no pose balances.
Lengths are in mm and forces in N; +y is downhill.
"""

import os

for _k in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS"):
    os.environ.setdefault(_k, "1")                         # the matrices are 9 x 9: more threads only slow them down

import numpy as np  # noqa: E402

G = 9.81
STOP = 50.0        # a stop is this many times as stiff as a tyre


def plus(x, width):
    """max(0, x) with its corner rounded over `width`, so that Newton's method does not stall there."""
    return (x + np.sqrt(x * x + width * width)) / 2


class Car:
    """`axles`: two of (track, droop, bump, wheel rate, roll centre height, unsprung kg a corner[, bar rate]). `front`: the front's part of
    the weight. `y`: the CG's place downhill of the car's middle. `shift`: how far downhill of its patch's middle a
    tyre's load acts at 60°; it comes from the side force, so it goes with the tangent of the tilt."""

    def __init__(self, kg, front, y, h, axles, kt, kl, shift=0.0):
        self.h, self.kt, self.kl, self.shift = h, kt, kl, shift
        axles = [(*a, 0.0) if len(a) == 6 else a for a in axles]
        self.share = np.array([front, 1 - front])
        self.T, self.droop, self.bump, self.kw, self.rc, self.mu, self.kb = (np.repeat(np.array(c, float), 2) for c in zip(*axles))
        self.s = np.array([-1.0, 1.0, -1.0, 1.0])            # uphill, downhill; front, rear
        up = np.array([0.5 - y / a[0] for a in axles])        # moments about the downhill tyre
        self.load = kg * G * np.repeat(self.share, 2) * np.array([up[0], 1 - up[0], up[1], 1 - up[1]])
        self.sag = (self.load - self.mu * G) / self.kw
        # the sprung CG, so that the whole car's is at `h` and `y`; the wheels' masses are taken at the ground
        self.ms = kg - self.mu.sum()
        self.hs = kg * h / self.ms
        self.ws = self.ms * G * np.array([1, 1]) * (kg * self.share - 2 * self.mu[[0, 2]]) / self.ms
        self.ycs = np.array([(kg * self.share[i] * y) / (kg * self.share[i] - 2 * self.mu[2 * i]) for i in (0, 1)])

    def pose(self, q):
        phi, y, z, t = q[0], np.repeat(q[1:3], 2), np.repeat(q[3:5], 2), q[5:9]
        c, s = np.cos(phi), np.sin(phi)
        y0 = self.s * (self.T / 2 + t * self.rc / (self.T / 2))
        return y + y0 * c + t * s, z + t * c - y0 * s

    def tyre(self, q):
        """Vertical load of each tyre."""
        return np.maximum(0, self.load - self.kt * self.pose(q)[1])

    def residual(self, q, th):
        """The nine balances, by virtual work: roll, front and rear side force and height, and each wheel along its travel."""
        phi, t = q[0], q[5:9]
        c, s = np.cos(phi), np.sin(phi)
        slope = self.s * self.rc / (self.T / 2)
        y0 = self.s * self.T / 2 + t * slope
        py, pz = self.pose(q)
        n = plus(self.load - self.kt * pz, 0.5)
        patch = self.s * self.T / 2
        side = self.kl * np.repeat((py - patch)[[1, 3]], 2) * n / np.repeat(n[[1, 3]], 2)
        fy = self.mu * G * np.sin(th) - side
        fz = n - self.mu * G * np.cos(th)
        stops = plus(t - self.bump, 0.02) - plus(-t - self.droop, 0.02)
        spring = self.kw * plus(t + self.sag, 0.02) + STOP * self.kt * stops + self.kb * (t - t[[1, 0, 3, 2]])
        by, bz = self.ws * np.sin(th), -self.ws * np.cos(th)
        roll = np.sum(fy * (-y0 * s + t * c) + fz * (-t * s - y0 * c))
        roll += np.sum(side * pz + n * (py - patch - self.shift * np.tan(th) / np.sqrt(3)))   # the tyres push at the ground, not at the wheels' points
        roll += np.sum(by * (-self.ycs * s + self.hs * c) + bz * (-self.ycs * c - self.hs * s))
        pair = lambda f: np.array([f[0] + f[1], f[2] + f[3]])
        return np.concatenate([[roll / 1000], pair(fy) + by, pair(fz) + bz, fy * (slope * c + s) + fz * (c - slope * s) - spring])

    def settle(self, q, th):
        """Newton's method from `q`; None when it finds no balance near by. When no shorter step helps, it takes the whole one, which
        gets it past the corners of the springs and stops."""
        r = self.residual(q, th)
        for _ in range(30):
            if np.abs(r).max() < 1e-3:
                return q
            step = np.array([1e-7] + [1e-5] * 8)
            J = np.column_stack([(self.residual(q + d, th) - r) / d.sum() for d in np.diag(step)])
            try:
                dq = -np.linalg.solve(J, r)
            except np.linalg.LinAlgError:
                return None
            dq *= min(1, 0.01 / max(abs(dq[0]), 1e-12), 10 / max(np.abs(dq[1:]).max(), 1e-12))
            for k in (1, 0.5, 0.25, 0.1, 0.03, 1):
                new = self.residual(q + k * dq, th)
                if np.linalg.norm(new) < np.linalg.norm(r):
                    break
            q, r = q + k * dq, new
            if abs(q[0]) > 0.5:
                return None
        return None

    def stand(self, q, th):
        """The next pose. Uphill springs that go slack before the droop stop let the body drop over to a pose where the stops hold the
        wheels, so that is tried too."""
        n = self.settle(q, th)
        if n is not None and self.tyre(n)[[0, 2]].sum() > 0.5:
            return n
        for front, rear in ((1, 1), (1, 0), (0, 1)):
            g = q.copy()
            for i, on in ((5, front), (7, rear)):
                if on:
                    g[i] = -self.droop[i - 5] - 0.01
            up = max(q[5] - g[5], q[7] - g[7])
            g[0] += up / self.T[0]
            g[3:5] += up / 2
            m = self.settle(g, th)
            if m is not None and self.tyre(m)[[0, 2]].sum() > 0.5:
                return m
        return n

    def tips_at(self, stop=80.0):
        """The largest tilt (degrees) at which the car stands with load on its uphill tyres, to 0.01, and its pose there."""
        q, a, step = self.settle(np.zeros(9), 0.0), 0.0, 10.0
        assert q is not None and np.abs(q).max() < 0.05, q   # the static pose is level
        while step > 0.02 and a < stop:
            n = self.stand(q, np.radians(a + step))
            if n is None or self.tyre(n)[[0, 2]].sum() <= 0 or abs(n[0]) > 0.5:
                step /= 2
            else:
                q, a = n, a + step
        left = self.tyre(q)[[0, 2]].sum()
        if a < stop and left > 0.02 * self.load.sum():       # no pose was found, though the car is not about to fall
            raise RuntimeError(f"stalled at {a} degrees with {left} N on the uphill tyres")
        return a, q
