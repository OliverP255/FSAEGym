"""FSAE tube-frame spec (mm; x forward, y left, z up) + sanity checks + Fusion builder.

Written by the AI agent on its first run through the Fusion MCP (its original is
in original/), then reworked:
  * build() now uses fsae_export.drawing, which places tilted tubes, fillets and
    tags them from millimetre coordinates, and keeps the design parametric.
  * The side-impact diagonals' lower end was (50, -245, 100), 2.5 mm off the lower
    side-impact tube's centreline; the exporter's joint check now warns about
    that. It is (50, -247.5, 100) here, on the centreline.

Pure-Python part (SPEC, checks) runs anywhere. build() needs Fusion's adsk.
"""
import math
import os
import sys

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # <repo>/examples/agent-frame
OD = 25.4
WALL = {"A": 2.4, "B": 1.65, "C": 1.25}   # same as fsae_export's size presets A, B, C

MEMBERS = []   # dict(id, role, size, pts, fillets)


def M(mid, role, size, pts, fillets=()):
    MEMBERS.append(dict(id=mid, role=role, size=size, pts=[tuple(map(float, p)) for p in pts], fillets=list(fillets)))


def side(sfx, sg):
    """Members that exist once per side. Coordinates written for the right side (y<0); sg=-1 right, +1 left."""
    f = lambda p: (p[0], p[1] * -sg, p[2])   # right side (sg=-1): as written; left (sg=+1): y mirrored
    def m(name, role, size, pts):
        M(f"{name}_{sfx}", role, size, [f(p) for p in pts])
    m("SIL", "sideImpactLower", "B", [(0, -250, 100), (1000, -200, 100)])
    m("SIU", "sideImpactUpper", "B", [(0, -250, 390), (1000, -200, 390)])
    m("SID", "sideImpactDiagonal", "B", [(50, -247.5, 100), (950, -202.5, 390)])  # was -245: 2.5 mm off SIL
    m("MHB", "mainHoopBrace", "B", [(0, -250, 1030), (-650, -200, 260)])
    m("MHBS_L", "mainHoopBraceSupport", "C", [(-650, -200, 260), (0, -250, 100)])
    m("MHBS_U", "mainHoopBraceSupport", "C", [(-650, -200, 260), (0, -250, 390)])
    m("FHB", "frontHoopBrace", "B", [(1000, -100, 720), (1500, -150, 450)])
    m("FBS_U", "frontBulkheadSupport", "C", [(1500, -150, 450), (1000, -200, 390)])
    m("FBS_L", "frontBulkheadSupport", "C", [(1500, -150, 100), (1000, -200, 100)])
    m("FBS_D", "frontBulkheadSupport", "C", [(1500, -150, 100), (1000, -200, 390)])


M("MH", "mainHoop", "A", [(0, -250, 100), (0, -250, 1150), (0, 250, 1150), (0, 250, 100)], [100, 100])
M("FH", "frontHoop", "A", [(1000, -200, 100), (1000, -200, 720), (1000, 200, 720), (1000, 200, 100)], [80, 80])
M("SHB", "shoulderHarnessBar", "A", [(0, -250, 740), (0, 250, 740)])
M("MH_BASE", "structural", "C", [(0, -250, 100), (0, 250, 100)])
M("FH_BASE", "structural", "C", [(1000, -200, 100), (1000, 200, 100)])
M("REAR_X", "structural", "C", [(-650, -200, 260), (-650, 200, 260)])
M("FB_B", "frontBulkhead", "B", [(1500, -150, 100), (1500, 150, 100)])
M("FB_T", "frontBulkhead", "B", [(1500, -150, 450), (1500, 150, 450)])
M("FB_R", "frontBulkhead", "B", [(1500, -150, 100), (1500, -150, 450)])
M("FB_L", "frontBulkhead", "B", [(1500, 150, 100), (1500, 150, 450)])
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
    lsim_bottom = by["SIL_R"]["pts"][0][2] - r
    usim_top = by["SIU_R"]["pts"][0][2] + r
    chk("F.6.4.4.b USIM top 290-345 above LSIM bottom", 290 <= usim_top - lsim_bottom <= 345, f"{usim_top - lsim_bottom:.1f}")
    chk("F.5.8.4 MH inside width >= 380", 500 - OD >= 380, f"{500 - OD:.1f}")
    mh_top = 1150 + r
    mhb = by["MHB_R"]["pts"]
    chk("F.5.9.4 MH brace <=160 below MH top", mh_top - mhb[0][2] <= 160, f"{mh_top - mhb[0][2]:.1f}")
    chk("F.5.9.5 MH/brace angle >= 30", _ang((0, 0, -1), _sub(mhb[1], mhb[0])) >= 30, f"{_ang((0, 0, -1), _sub(mhb[1], mhb[0])):.1f} deg")
    fh_top = 720 + r
    sc, sn, sr = STEERING["center"], STEERING["normal"], STEERING["radius"]
    sw_top = sc[2] + sr * math.sqrt(1 - sn[2] ** 2)
    chk("F.5.7.4 FH top >= steering wheel top", fh_top >= sw_top, f"FH {fh_top:.1f} vs SW {sw_top:.1f}")
    chk("F.5.7.5 FH <= 250 fwd of steering wheel", 0 <= 1000 - sc[0] <= 250, f"{1000 - sc[0]:.0f}")
    fhb = by["FHB_R"]["pts"]
    chk("F.6.3.4 FH brace <=50 below FH top", fh_top - fhb[0][2] <= 50, f"{fh_top - fhb[0][2]:.1f}")
    fbs = by["FBS_U_R"]["pts"]
    chk("F.6.2.3.a upper support <=50 below FB top", 450 + r - fbs[0][2] <= 50, f"{450 + r - fbs[0][2]:.1f}")
    chk("F.6.2.3.a upper support meets FH <=50 below USIM top", 0 <= usim_top - fbs[1][2] <= 50, f"{usim_top - fbs[1][2]:.1f}")
    sid = by["SID_R"]["pts"]
    chk("F.6.4.6.a diagonal strictly between MH and FH", 0 < sid[0][0] < 1000 and 0 < sid[1][0] < 1000, f"x {sid[0][0]}..{sid[1][0]}")
    # Driver template (side view, y = 0). Hips at H, seat back 20 deg from vertical.
    H = (330.0, 180.0)
    a = math.radians(20)
    S = (H[0] - 490 * math.sin(a), H[1] + 490 * math.cos(a))
    T = (S[0] - 280 * math.sin(a), S[1] + 280 * math.cos(a))
    mh_top_pt, fh_top_pt = (0.0, mh_top), (1000.0, fh_top)
    brace_low = (mhb[1][0], mhb[1][2])
    d1 = _seg_dist2d(T, mh_top_pt, fh_top_pt) - 150
    d2 = _seg_dist2d(T, mh_top_pt, brace_low) - 150
    chk("F.5.6.4.a helmet >= 50 from MH-top/FH-top line", d1 >= 50, f"{d1:.1f} (head centre {T[0]:.0f},{T[1]:.0f})")
    chk("F.5.6.4.b helmet >= 50 from MH-top/brace-end line", d2 >= 50, f"{d2:.1f}")
    chk("F.5.6.6 hips >= 915 behind pedals (pedal face x>=%d)" % (H[0] + 915), H[0] + 915 < 1500 - 100, f"pedal face x>={H[0] + 915:.0f}, FB at 1500")
    chk("F.5.6.5 shoulder circle clear of MH rear face", S[0] - 100 > r, f"{S[0] - 100:.1f} > {r}")
    return out


# ---------------------------------------------------------------- Fusion builder


def build(app=None, out_json=None, placement="auto", allow_direct=False):
    """Draw the frame in a new Fusion document, check it, and export it if clean.
    Returns the dry-run report (print report.text())."""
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
