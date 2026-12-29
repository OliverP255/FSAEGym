"""
---------------------------
Lap Time Simulation Calculator - OLS
---------------------------

This class computes the speed trace given the Performance Envelope and
the track file (track curvature).

---------------------------
@autor: Davide Strassera
@first release: 2019-12-21
by Python 3.7
---------------------------

"""
# Import Packages
import numpy as np
import scipy.interpolate as interp


class LapTimeSimCalc:

    def __init__(self, TrackFile, accEnvDict, vxaccStart,
                 standingStart=False):
        # inputs
        self.TrackFile = TrackFile
        self.GGVacc = None
        self.GGVdec = None
        self.GGVfull = accEnvDict["GGVfull"]  # ax,ay,vx
        self.accEnvDict = accEnvDict
        self.vxaccStart = vxaccStart
        # open course from rest (e.g. FSAE acceleration / autocross): uses
        # v^2 = v0^2 + 2*a*ds, which stays valid as v -> 0
        self.standingStart = standingStart
        # outputs
        self.lapTimeSimDict = {
            "vcar": None,
            "dist": None,
            "time": None,
            "laptime": None,
            "vcarmax": None,
            "vxaccEnd": None,
            "vxacc": None,
            "vxdec": None,
            "vxcor": None,
            "GGVacc": None,
            "GGVdec": None,
        }

    @staticmethod
    def splitGGVfull(GGVfull):
        """This method split the GGVfull (which means complete acc, dec and
           mirror left, right), and split it into two matrices: GGVacc
           and GGVdec. This is needed for proper griddata interpolation."""
        GGVacc = np.array([])
        GGVdec = np.array([])
        j, k = 0, 0
        for i in range(len(GGVfull[:, 0])):
            # GGVacc with ax >=0
            if GGVfull[i, 0] >= 0:
                GGVacc = np.concatenate((GGVacc, GGVfull[i, :]))
                j += 1
            # GGVdec with ax < 0 or (with ax=0 and not max speed)
            vxmax = max(GGVfull[:, 2])
            bAxZeroAndNotTopSpeed = GGVfull[i, 0] == 0 and GGVfull[i, 2] < vxmax
            if GGVfull[i, 0] < 0 or bAxZeroAndNotTopSpeed:
                GGVdec = np.concatenate((GGVdec, GGVfull[i, :]))
                k += 1
        # ncol = np.size(GGVfull, axis=1)
        GGVacc = np.resize(GGVacc, (j, 3))
        GGVdec = np.resize(GGVdec, (k, 3))
        return GGVacc, GGVdec

    # GGV surface
    @staticmethod
    def GGVSurfInterp(vx, ay, X, Y, Z):
        """ given vx, ay and the GGV vectors (X=ax, Y=ay, Z=speed) returns
            the ax combined using griddata interpolation """
        axcombine = interp.griddata((Y, Z), X, (ay, vx),
                                    method='linear')  # ,fill_value=0.0)
        return axcombine

    @staticmethod
    def GGVSurfInterpolator(X, Y, Z):
        """ same linear interpolation as GGVSurfInterp, but triangulates the
            GGV once and returns a callable f(vx, ay) -> ax combined """
        f = interp.LinearNDInterpolator(np.column_stack((Y, Z)), X)
        vxmin = min(Z)
        return lambda vx, ay: f(ay, max(vx, vxmin))[()]

    def step(self, v, ds, ax):
        """ speed after travelling ds [m] at acceleration ax """
        if self.standingStart:
            return np.sqrt(max(v*v + 2*ds*ax, 0.0))
        return v + ds/v*ax

    def latGripUsage(self, v, curv, bank):
        """Fraction of available lateral tyre force needed on a banked turn.
        Gravity's in-plane component helps hold the car, and the centripetal
        term adds normal load: N = m g cos(b) + m v^2 k sin(b) + Fz_aero,
        F_lat = m (v^2 k cos(b) - g sin(b))."""
        p = self.accEnvDict["params"]
        m, g = p["mcar"], p["g"]
        fzaero = 0.5*p["rho"]*v**2*p["afrcar"]*p["clt"]
        N = m*g*np.cos(bank) + m*v**2*curv*np.sin(bank) + fzaero
        mu = p["gripy"]*(1 - p["loadEff"]*N/p["loadEffScale"])
        flat = m*(v**2*curv*np.cos(bank) - g*np.sin(bank))
        return max(flat, 0.0)/(mu*N)

    def ayEquivalent(self, v, curv, bank):
        """Map the banked lateral demand onto the flat-ground GGV ay axis."""
        aymax = np.interp(v, self.accEnvDict["vxvect"], self.accEnvDict["ay"])
        return min(self.latGripUsage(v, curv, bank), 1.0)*aymax

    def Run(self):
        # Split the full GGV in acc and dec
        self.GGVacc, self.GGVdec = LapTimeSimCalc.splitGGVfull(self.GGVfull)

        # Load TrackFile
        track = np.loadtxt(self.TrackFile)
        dist = track[:, 0]
        curv = np.absolute(track[:, 1])
        # optional 3rd column: banking angle [deg]
        bank = np.radians(track[:, 2]) if track.shape[1] > 2 else np.zeros(len(curv))

        # Speed Calculations
        small = 0.00000001  # to avoid division by zero

        # 1. Max Cornering Speed (bisection on lateral grip usage = 1) -------
        vxmax = max(self.accEnvDict["vxvect"])
        vxcor = np.zeros(len(curv))
        for i in range(len(curv)):
            if self.latGripUsage(vxmax, curv[i], bank[i]) <= 1.0:
                vxcor[i] = vxmax
                continue
            lo, hi = small, vxmax
            for _ in range(50):
                mid = 0.5*(lo + hi)
                if self.latGripUsage(mid, curv[i], bank[i]) <= 1.0:
                    lo = mid
                else:
                    hi = mid
            vxcor[i] = lo

        # 2. Max Acceleration Speed ------------------------------------------
        vxacc = np.zeros(len(curv))
        vxacc[0] = self.vxaccStart  # must be the last vacc
        ayreal = np.zeros(len(curv))
        axcombine = np.zeros(len(curv))

        GGVaccInterp = LapTimeSimCalc.GGVSurfInterpolator(
            self.GGVacc[:, 0], self.GGVacc[:, 1], self.GGVacc[:, 2])
        for i in range(len(dist)-1):
            ayreal[i] = self.ayEquivalent(vxacc[i], curv[i], bank[i])
            axcombine[i] = GGVaccInterp(vxacc[i], ayreal[i])
            vxacc[i+1] = min(vxcor[i+1], self.step(
                vxacc[i], dist[i+1]-dist[i], axcombine[i]))

        # 3. Max Deceleration Speed ------------------------------------------
        vxdec = np.zeros(len(curv))
        vxdec[-1] = vxacc[-1]
        ayreal = np.zeros(len(curv))
        axcombine = np.zeros(len(curv))

        GGVdecInterp = LapTimeSimCalc.GGVSurfInterpolator(
            self.GGVdec[:, 0], self.GGVdec[:, 1], self.GGVdec[:, 2])
        for i in reversed(range(len(dist))):
            ayreal[i] = self.ayEquivalent(vxdec[i], curv[i], bank[i])
            axcombine[i] = GGVdecInterp(vxdec[i], ayreal[i])
            vxdec[i-1] = min(vxcor[i-1], self.step(
                vxdec[i], dist[i-1]-dist[i], axcombine[i]))
        vxdec[-1] = vxacc[-1]

        # Final speed (vcar) ---------------------------------------------
        vcar = np.zeros(len(dist))
        timestep = np.zeros(len(dist))
        time = np.zeros(len(dist))
        for i in range(len(dist)-1):
            vcar[i] = min(vxcor[i], vxacc[i], vxdec[i])
        for i in range(len(dist)-1):
            if self.standingStart:  # mean speed over the step (vcar[0] = 0)
                vstep = 0.5*(vcar[i] + min(vxcor[i+1], vxacc[i+1],
                                           vxdec[i+1]))
            else:
                vstep = vcar[i]
            timestep[i] = (dist[i+1]-dist[i])/vstep
            time[i] = sum(timestep)

        vcar[(len(vcar)-1)] = vcar[(len(vcar)-2)]

        laptime = np.round(max(time), 3)
        vcarmax = np.round(max(vcar), 3)

        self.lapTimeSimDict = {
            "vcar": vcar,
            "dist": dist,
            "time": time,
            "laptime": laptime,
            "vcarmax": vcarmax,
            "vxaccEnd": vcar[(len(vcar) - 1)],
            "vxacc": vxacc,
            "vxdec": vxdec,
            "vxcor": vxcor,
            "GGVacc": self.GGVacc,
            "GGVdec": self.GGVdec,
        }

        print("LapSimTimeCalc completed")
