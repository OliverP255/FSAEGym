"""A parametric FSAE tube frame for rule tests.

The defaults are an AI agent's corrected frame (formerly examples/frame-v2),
with a driver template added.
Each parameter can be changed to build a mutant that breaks one rule. The frame
is drawn with fsae_export.drawing in the stand-in Fusion and exported, so the
whole pipeline (draw -> export -> Lean) runs for every mutant.
"""

from __future__ import annotations

import math
from typing import Dict, List

from adsk import core  # stand-in

from fsae_export import drawing
from fsae_export.core import export_text
from fsae_export.fusion_adapter import collect

DEFAULTS = dict(
    MH_W=260.0, FH_W=210.0, FB_W=150.0,
    X_MH=0.0, X_FH=1000.0, X_FB=1500.0, X_REAR=-650.0, Z_REAR=260.0,
    Z_BASE=100.0, Z_USIM=390.0, Z_MH_TOP=1150.0, Z_FH_TOP=720.0, Z_SHB=740.0, Z_FB_TOP=450.0,
    MHB_Z=1030.0, FHB_Y=100.0,
    MH_FILLET=100.0, FH_FILLET=80.0,
    MH_LEAN_X=0.0,            # x of the Main Hoop top relative to its base (forward > 0)
    SID_LOW_OFFSET=0.0,       # lateral error (mm) of the diagonals' lower ends
    STEER_C=(800.0, 0.0, 540.0), STEER_N=(-0.94, 0.0, 0.342), STEER_R=135.0,
    WHEELS=(("FL", (1330.0, 600.0, 228.6)), ("FR", (1330.0, -600.0, 228.6)),
            ("RL", (-300.0, 575.0, 228.6)), ("RR", (-300.0, -575.0, 228.6))),
    SECTION={},               # member id -> (od, wall) override
    MATERIAL={},              # member id -> material override
    DROP=(),                  # member ids to leave out
    EXTRA=(),                 # extra members: (id, role, size, [points]) or with a fillet radius after the points
    FH_DIP=0.0,               # depth of a dip in the middle of the Front Hoop top (mm)
    # F.5.6.5 driver template: hip centre (x, z), seat back and neck angles from vertical (deg); None for no template
    TEMPLATE=dict(hip=(487.5, 200.0), back=40.0, neck=15.0),
)


def members(p: Dict) -> List[dict]:
    out: List[dict] = []

    def M(mid, role, size, pts, fillets=None):
        out.append(dict(id=mid, role=role, size=size, pts=[tuple(map(float, q)) for q in pts], fillets=fillets))

    def mhx(z):  # x of the Main Hoop at height z (straight lean from the base)
        return p["X_MH"] + p["MH_LEAN_X"] * (z - p["Z_BASE"]) / (p["Z_MH_TOP"] - p["Z_BASE"])

    def half_width_at(x, z):
        x0 = mhx(z)
        return p["MH_W"] + (p["FH_W"] - p["MH_W"]) * (x - x0) / (p["X_FH"] - x0)

    def side(sfx, sg):
        def P(x, z, w=None):
            return (x, sg * (half_width_at(x, z) if w is None else w), z)

        def m(name, role, size, pts):
            M(f"{name}_{sfx}", role, size, pts)

        xb, xu = mhx(p["Z_BASE"]), mhx(p["Z_USIM"])
        m("SIL", "sideImpactLower", "B", [P(xb, p["Z_BASE"]), P(p["X_FH"], p["Z_BASE"])])
        m("SIU", "sideImpactUpper", "B", [P(xu, p["Z_USIM"]), P(p["X_FH"], p["Z_USIM"])])
        low = P(50 + xb, p["Z_BASE"])
        low = (low[0], low[1] + sg * p["SID_LOW_OFFSET"], low[2])
        m("SID", "sideImpactDiagonal", "B", [low, P(950, p["Z_USIM"])])
        rear = (p["X_REAR"], sg * (p["MH_W"] - 50), p["Z_REAR"])
        m("MHB", "mainHoopBrace", "B", [(mhx(p["MHB_Z"]), sg * p["MH_W"], p["MHB_Z"]), rear])
        m("MHBS_L", "mainHoopBraceSupport", "C", [rear, P(xb, p["Z_BASE"])])
        m("MHBS_U", "mainHoopBraceSupport", "C", [rear, P(xu, p["Z_USIM"])])
        fb_top = P(p["X_FB"], p["Z_FB_TOP"], w=p["FB_W"])
        m("FHB", "frontHoopBrace", "B", [P(p["X_FH"], p["Z_FH_TOP"], w=p["FHB_Y"]), fb_top])
        m("FBS_U", "frontBulkheadSupport", "C", [fb_top, P(p["X_FH"], p["Z_USIM"])])
        m("FBS_L", "frontBulkheadSupport", "C", [P(p["X_FB"], p["Z_BASE"], w=p["FB_W"]), P(p["X_FH"], p["Z_BASE"])])
        m("FBS_D", "frontBulkheadSupport", "C", [P(p["X_FB"], p["Z_BASE"], w=p["FB_W"]), P(p["X_FH"], p["Z_USIM"])])

    zb, zt = p["Z_BASE"], p["Z_MH_TOP"]
    M("MH", "mainHoop", "A", [(mhx(zb), -p["MH_W"], zb), (mhx(zt), -p["MH_W"], zt), (mhx(zt), p["MH_W"], zt),
                              (mhx(zb), p["MH_W"], zb)], p["MH_FILLET"])
    dip = [(p["X_FH"], 0.0, p["Z_FH_TOP"] - p["FH_DIP"])] if p["FH_DIP"] else []
    M("FH", "frontHoop", "A", [(p["X_FH"], -p["FH_W"], zb), (p["X_FH"], -p["FH_W"], p["Z_FH_TOP"]), *dip,
                               (p["X_FH"], p["FH_W"], p["Z_FH_TOP"]), (p["X_FH"], p["FH_W"], zb)], p["FH_FILLET"])
    M("SHB", "shoulderHarnessBar", "A", [(mhx(p["Z_SHB"]), -p["MH_W"], p["Z_SHB"]),
                                         (mhx(p["Z_SHB"]), p["MH_W"], p["Z_SHB"])])
    M("MH_BASE", "structural", "C", [(mhx(zb), -p["MH_W"], zb), (mhx(zb), p["MH_W"], zb)])
    M("FH_BASE", "structural", "C", [(p["X_FH"], -p["FH_W"], zb), (p["X_FH"], p["FH_W"], zb)])
    M("REAR_X", "structural", "C", [(p["X_REAR"], -(p["MH_W"] - 50), p["Z_REAR"]),
                                    (p["X_REAR"], p["MH_W"] - 50, p["Z_REAR"])])
    for name, pts in (("FB_B", [(p["X_FB"], -p["FB_W"], zb), (p["X_FB"], p["FB_W"], zb)]),
                      ("FB_T", [(p["X_FB"], -p["FB_W"], p["Z_FB_TOP"]), (p["X_FB"], p["FB_W"], p["Z_FB_TOP"])]),
                      ("FB_R", [(p["X_FB"], -p["FB_W"], zb), (p["X_FB"], -p["FB_W"], p["Z_FB_TOP"])]),
                      ("FB_L", [(p["X_FB"], p["FB_W"], zb), (p["X_FB"], p["FB_W"], p["Z_FB_TOP"])])):
        M(name, "frontBulkhead", "B", pts)
    side("R", -1)
    side("L", +1)
    for e in p["EXTRA"]:
        M(*e)
    return [m for m in out if m["id"] not in p["DROP"]]


def build(**overrides) -> str:
    """design.json text for the reference frame with `overrides` applied."""
    text, _ = export_text(collect(build_design(**overrides)), exported_at="")
    return text


def build_design(**overrides):
    """The reference frame drawn in the stand-in Fusion, with `overrides` applied."""
    p = dict(DEFAULTS)
    p.update(overrides)
    core.reset_behaviour()
    drawing._chosen.clear()
    drawing._offset_planes.clear()
    design = drawing.new_design()
    drawing.set_vehicle(design, "IC")
    for m in members(p):
        from fsae_export import contract
        if m["id"] in p["SECTION"]:
            od, wall = p["SECTION"][m["id"]]
            kw = dict(od_mm=od, wall_mm=wall)
        elif m["id"] in p["MATERIAL"]:
            od, wall = contract.SIZE_PRESETS[m["size"]]
            kw = dict(od_mm=od, wall_mm=wall)
        else:
            kw = dict(size=m["size"])
        drawing.draw_tube(design, m["id"], m["pts"], m["fillets"], role=m["role"],
                          material=p["MATERIAL"].get(m["id"], "steel"), **kw)
    n = p["STEER_N"]
    k = math.sqrt(sum(c * c for c in n))
    drawing.draw_steering_wheel(design, p["STEER_C"], tuple(c / k for c in n), p["STEER_R"])
    for pos, c in p["WHEELS"]:
        drawing.draw_wheel(design, pos, c, (0, 1, 0), 228.6, 177.8)
    t = p["TEMPLATE"]
    if t is not None:
        drawing.draw_driver_template(design, t["hip"], t["back"], t["neck"])
    return design
