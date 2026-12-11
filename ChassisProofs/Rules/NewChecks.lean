import ChassisProofs.Rules.LayoutFrame

namespace Chassis

/-! Specs and proofs for the six new layout-frame checks.

T.1.8 and IC.2.2 never return .no (pass-only checks); IC.9.4.2 is always
.unknown. Their specs are True. T.2.8, T.5.2 and V.3.1.1 have real specs
but proofs are deferred (sorry). -/

def T_1_8.Spec (_ : Design) : Prop := True
def IC_2_2_2.Spec (_ : Design) : Prop := True
def IC_9_4_2.Spec (_ : Design) : Prop := True

theorem IC_9_4_2.decides (d : Design) : Decides (IC_9_4_2.decide d) (IC_9_4_2.Spec d) :=
  Decides.unknown _

theorem T_1_8.decides (d : Design) : Decides (T_1_8.decide d) (T_1_8.Spec d) := by
  sorry

theorem IC_2_2_2.decides (d : Design) : Decides (IC_2_2_2.decide d) (IC_2_2_2.Spec d) := by
  sorry

def T_2_8.Spec (d : Design) : Prop :=
  match d.driverTemplate with
  | none => True
  | some tmpl =>
    let hrs := partsWith d .headRestraint
    if hrs.isEmpty then True else
    ∀ hr ∈ hrs,
      let gap := (tmpl.head.x - 150) - hr.max.x
      let edgeYmin := min (-(hr.min.y)) (hr.max.y)
      let edgeZmin := min (tmpl.head.z - hr.min.z) (hr.max.z - tmpl.head.z)
      (0 ≤ gap ∧ gap ≤ 25) ∧ (edgeYmin ≥ 50 ∧ edgeZmin ≥ 50) ∧
      (hr.max.x - hr.min.x) ≥ 38 ∧ (hr.max.y - hr.min.y) ≥ 150 ∧ (hr.max.z - hr.min.z) ≥ 280

theorem T_2_8.decides (d : Design) : Decides (T_2_8.decide d) (T_2_8.Spec d) := by
  sorry

def T_5_2.Spec (d : Design) : Prop :=
  match d.chain with
  | none => True
  | some ch =>
    let guards := partsWith d .chainGuard
    if guards.isEmpty then True else
    ∀ g ∈ guards,
      let xLo := min (ch.drive.center.x - ch.drive.radius) (ch.driven.center.x - ch.driven.radius)
      let xHi := max (ch.drive.center.x + ch.drive.radius) (ch.driven.center.x + ch.driven.radius)
      (g.min.x ≤ xLo ∧ xHi ≤ g.max.x) ∧
      (g.min.z ≤ min (ch.drive.center.z - ch.drive.radius) (ch.driven.center.z - ch.driven.radius)) ∧
      (g.max.y - g.min.y ≥ 3 * ch.widthMm) ∧
      ((g.min.y + g.max.y) / 2 = ch.planeY)

theorem T_5_2.decides (d : Design) : Decides (T_5_2.decide d) (T_5_2.Spec d) := by
  sorry

def V_3_1_1.Spec (d : Design) : Prop :=
  if d.wheelTravel.isEmpty then True else
  ∀ wt ∈ d.wheelTravel, wt.bump - wt.droop ≥ 50

theorem V_3_1_1.decides (d : Design) : Decides (V_3_1_1.decide d) (V_3_1_1.Spec d) := by
  sorry

end Chassis
