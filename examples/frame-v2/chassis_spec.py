"""frame-v2: FSAE tube frame, wider cockpit than examples/agent-frame (mm; x forward, y left, z up).

Differences from agent-frame:
  * Main hoop half-width 260 (was 250); front hoop half-width 210 (was 200).
  * Every joint on a side tube is computed from the side tube's own line, so it is
    exactly on the centreline (the exporter rejects near misses of 0.001-1 mm).

Pure-Python part (MEMBERS, checks) runs anywhere. build() needs Fusion's adsk.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
OD = 25.4
MH_W, FH_W, FB_W = 260.0, 210.0, 150.0          # half-widths at main hoop, front hoop, front bulkhead
X_MH, X_FH, X_FB, X_REAR = 0.0, 1000.0, 1500.0, -650.0
Z_BASE, Z_USIM, Z_MH_TOP, Z_FH_TOP, Z_SHB, Z_FB_TOP = 100.0, 390.0, 1150.0, 720.0, 740.0, 450.0

MEMBERS = []   # dict(id, role, size, pts, fillets)


def M(mid, role, size, pts, fillets=()):
    MEMBERS.append(dict(id=mid, role=role, size=size, pts=[tuple(map(float, p)) for p in pts], fillets=list(fillets)))


def half_width_at(x):
    """Side tubes run straight from half-width MH_W at x=0 to FH_W at x=1000."""
    return MH_W + (FH_W - MH_W) * (x - X_MH) / (X_FH - X_MH)


def side(sfx, sg):
    """Per-side members. sg=+1 is the left (y>0) side, sg=-1 the right."""
    def P(x, z, w=None):
        return (x, sg * (half_width_at(x) if w is None else w), z)
    def m(name, role, size, pts):
        M(f"{name}_{sfx}", role, size, pts)
    m("SIL", "sideImpactLower", "B", [P(X_MH, Z_BASE), P(X_FH, Z_BASE)])
    m("SIU", "sideImpactUpper", "B", [P(X_MH, Z_USIM), P(X_FH, Z_USIM)])
    m("SID", "sideImpactDiagonal", "B", [P(50, Z_BASE), P(950, Z_USIM)])
    rear = P(X_REAR, 260.0, w=MH_W - 50)
    m("MHB", "mainHoopBrace", "B", [P(X_MH, 1030), rear])
    m("MHBS_L", "mainHoopBraceSupport", "C", [rear, P(X_MH, Z_BASE)])
    m("MHBS_U", "mainHoopBraceSupport", "C", [rear, P(X_MH, Z_USIM)])
    fb_top = P(X_FB, Z_FB_TOP, w=FB_W)
    m("FHB", "frontHoopBrace", "B", [P(X_FH, Z_FH_TOP, w=100), fb_top])
    m("FBS_U", "frontBulkheadSupport", "C", [fb_top, P(X_FH, Z_USIM)])
    m("FBS_L", "frontBulkheadSupport", "C", [P(X_FB, Z_BASE, w=FB_W), P(X_FH, Z_BASE)])
    m("FBS_D", "frontBulkheadSupport", "C", [P(X_FB, Z_BASE, w=FB_W), P(X_FH, Z_USIM)])


M("MH", "mainHoop", "A", [(X_MH, -MH_W, Z_BASE), (X_MH, -MH_W, Z_MH_TOP), (X_MH, MH_W, Z_MH_TOP), (X_MH, MH_W, Z_BASE)], [100, 100])
M("FH", "frontHoop", "A", [(X_FH, -FH_W, Z_BASE), (X_FH, -FH_W, Z_FH_TOP), (X_FH, FH_W, Z_FH_TOP), (X_FH, FH_W, Z_BASE)], [80, 80])
M("SHB", "shoulderHarnessBar", "A", [(X_MH, -MH_W, Z_SHB), (X_MH, MH_W, Z_SHB)])
M("MH_BASE", "structural", "C", [(X_MH, -MH_W, Z_BASE), (X_MH, MH_W, Z_BASE)])
M("FH_BASE", "structural", "C", [(X_FH, -FH_W, Z_BASE), (X_FH, FH_W, Z_BASE)])
M("REAR_X", "structural", "C", [(X_REAR, -(MH_W - 50), 260), (X_REAR, MH_W - 50, 260)])
M("FB_B", "frontBulkhead", "B", [(X_FB, -FB_W, Z_BASE), (X_FB, FB_W, Z_BASE)])
M("FB_T", "frontBulkhead", "B", [(X_FB, -FB_W, Z_FB_TOP), (X_FB, FB_W, Z_FB_TOP)])
M("FB_R", "frontBulkhead", "B", [(X_FB, -FB_W, Z_BASE), (X_FB, -FB_W, Z_FB_TOP)])
M("FB_L", "frontBulkhead", "B", [(X_FB, FB_W, Z_BASE), (X_FB, FB_W, Z_FB_TOP)])
side("R", -1)
side("L", +1)

_n = (-0.94, 0.0, 0.342)
_k = math.sqrt(sum(c * c for c in _n))
STEERING = dict(center=(800.0, 0.0, 540.0), normal=tuple(c / _k for c in _n), radius=135.0)
WHEELS = [("FL", (1330, 600, 228.6)), ("FR", (1330, -600, 228.6)),
          ("RL", (-300, 575, 228.6)), ("RR", (-300, -575, 228.6))]
WHEEL_R, WHEEL_W = 228.6, 177.8


# ---------------------------------------------------------------- sanity checks (informal, NOT the Lean rule proofs)

def _sub(a, b): return tuple(x - y for x, y in zip(a, b))
def _dot(a, b): return sum(x * y for x, y in zip(a, b))
def _len(a): return math.sqrt(_dot(a, a))
def _ang(a, b): return math.degrees(math.acos(max(-1, min(1, _dot(a, b) / (_len(a) * _len(b))))))


def _seg_dist2d(p, a, b):
    ab, ap = (b[0] - a[0], b[1] - a[1]), (p[0] - a[0], p[1] - a[1])
    t = max(0, min(1, (ap[0] * ab[0] + ap[1] * ab[1]) / (ab[0] ** 2 + ab[1] ** 2)))
    return math.dist(p, (a[0] + t * ab[0], a[1] + t * ab[1]))


def checks():
    by = {m["id"]: m for m in MEMBERS}
    out = []
    def chk(name, ok, detail): out.append((name, ok, detail))
    r = OD / 2
    minbend = min(f for m in MEMBERS for f in m["fillets"])
    chk("F.5.2.1 bend radius >= 3 x OD", minbend >= 3 * OD, f"min R {minbend} vs {3 * OD}")
    lsim_bottom = Z_BASE - r
    usim_top = Z_USIM + r
    chk("F.6.4.4.b USIM top 290-345 above LSIM bottom", 290 <= usim_top - lsim_bottom <= 345, f"{usim_top - lsim_bottom:.1f}")
    chk("F.5.8.4 MH inside width >= 380", 2 * MH_W - OD >= 380, f"{2 * MH_W - OD:.1f}")
    mh_top = Z_MH_TOP + r
    mhb = by["MHB_R"]["pts"]
    chk("F.5.9.4 MH brace <=160 below MH top", mh_top - mhb[0][2] <= 160, f"{mh_top - mhb[0][2]:.1f}")
    ang = _ang((0, 0, -1), _sub(mhb[1], mhb[0]))
    chk("F.5.9.5 MH/brace angle >= 30", ang >= 30, f"{ang:.1f} deg")
    fh_top = Z_FH_TOP + r
    sc, sn, sr = STEERING["center"], STEERING["normal"], STEERING["radius"]
    sw_top = sc[2] + sr * math.sqrt(1 - sn[2] ** 2)
    chk("F.5.7.4 FH top >= steering wheel top", fh_top >= sw_top, f"FH {fh_top:.1f} vs SW {sw_top:.1f}")
    chk("F.5.7.5 FH <= 250 fwd of steering wheel", 0 <= X_FH - sc[0] <= 250, f"{X_FH - sc[0]:.0f}")
    fhb = by["FHB_R"]["pts"]
    chk("F.6.3.4 FH brace <=50 below FH top", fh_top - fhb[0][2] <= 50, f"{fh_top - fhb[0][2]:.1f}")
    fbs = by["FBS_U_R"]["pts"]
    chk("F.6.2.3.a upper support <=50 below FB top", Z_FB_TOP + r - fbs[0][2] <= 50, f"{Z_FB_TOP + r - fbs[0][2]:.1f}")
    chk("F.6.2.3.a upper support meets FH <=50 below USIM top", 0 <= usim_top - fbs[1][2] <= 50, f"{usim_top - fbs[1][2]:.1f}")
    sid = by["SID_R"]["pts"]
    chk("F.6.4.6.a diagonal strictly between MH and FH", 0 < sid[0][0] < X_FH and 0 < sid[1][0] < X_FH, f"x {sid[0][0]}..{sid[1][0]}")
    # Driver template (side view, y = 0). Hips at H, seat back 20 deg from vertical.
    H = (330.0, 180.0)
    a = math.radians(20)
    S = (H[0] - 490 * math.sin(a), H[1] + 490 * math.cos(a))
    T = (S[0] - 280 * math.sin(a), S[1] + 280 * math.cos(a))
    mh_top_pt, fh_top_pt = (0.0, mh_top), (float(X_FH), fh_top)
    brace_low = (mhb[1][0], mhb[1][2])
    d1 = _seg_dist2d(T, mh_top_pt, fh_top_pt) - 150
    d2 = _seg_dist2d(T, mh_top_pt, brace_low) - 150
    chk("F.5.6.4.a helmet >= 50 from MH-top/FH-top line", d1 >= 50, f"{d1:.1f}")
    chk("F.5.6.4.b helmet >= 50 from MH-top/brace-end line", d2 >= 50, f"{d2:.1f}")
    chk("F.5.6.6 hips >= 915 behind pedals", H[0] + 915 < X_FB - 100, f"pedal face x>={H[0] + 915:.0f}, FB at {X_FB}")
    chk("F.5.6.5 shoulder circle clear of MH rear face", S[0] - 100 > r, f"{S[0] - 100:.1f} > {r}")
    return out


# ---------------------------------------------------------------- Fusion builder

def build(app=None, out_json=None, placement="auto", allow_direct=False):
    """Draw the frame in a new Fusion document, check it strictly, export it if clean. Returns the report."""
    sys.path.insert(0, os.path.join(REPO, "fusion", "FSAEExport"))
    from fsae_export import drawing
    from fsae_export.fusion_adapter import check_design, export_design

    design = drawing.new_design(app)
    drawing.set_vehicle(design, "IC")
    for m in MEMBERS:
        drawing.draw_tube(design, m["id"], m["pts"], m["fillets"] or None, role=m["role"], size=m["size"],
                          placement=placement, allow_direct=allow_direct)
    drawing.draw_steering_wheel(design, STEERING["center"], STEERING["normal"], STEERING["radius"],
                                placement=placement, allow_direct=allow_direct)
    for pos, ctr in WHEELS:
        drawing.draw_wheel(design, pos, ctr, (0, 1, 0), WHEEL_R, WHEEL_W, placement=placement,
                           allow_direct=allow_direct)
    report = check_design(design, strict=True)
    if out_json and report.ok:
        export_design(design, out_json, strict=True)
    return report


if __name__ == "__main__":
    bad = 0
    for name, ok, detail in checks():
        print(("PASS " if ok else "FAIL ") + name, "-", detail)
        bad += not ok
    print(len(MEMBERS), "members;", bad, "check(s) failed")
