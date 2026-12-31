import Fsae.DetailChecks
import FsaeProofs.Details
import FsaeProofs.Rules.Enclosed
import FsaeProofs.Rules.Sizes
import FsaeProofs.Rules.Geometry
import FsaeProofs.Rules.Structure
import FsaeProofs.Rules.Template
import FsaeProofs.Rules.Envelope
import FsaeProofs.Rules.Seat
import FsaeProofs.Rules.LapPosition
import FsaeProofs.Rules.CockpitTemplates
import FsaeProofs.Rules.Steering
import FsaeProofs.Rules.Intake
import FsaeProofs.Rules.Ground
import FsaeProofs.Rules.Triangulation
import FsaeProofs.Rules.Supports
import FsaeProofs.Rules.Aero
import FsaeProofs.Rules.Shutdown
import FsaeProofs.Rules.Fluids
import FsaeProofs.Rules.Exhaust
import FsaeProofs.Rules.Drivetrain
import FsaeProofs.Rules.Floor
import FsaeProofs.Rules.Lines
import FsaeProofs.Rules.Fasteners
import FsaeProofs.Rules.BrakeSystem
import FsaeProofs.Rules.DriverSystems
import FsaeProofs.Rules.PowertrainSystems
import FsaeProofs.Rules.IdentificationSystems
import FsaeProofs.Rules.SightLines
import FsaeProofs.Rules.Stability
import FsaeProofs.Idealise

/-!
# Every check the command runs is proved

`verified` pairs each rule check with its statement over ℝ (`Spec`) and a proof
that the check's three-valued answer is correct about it: `yes` implies the
statement, `no` implies its negation, for every design.

`all_checks_verified` holds by `rfl`: the list of checks in `verified` is
literally `Fsae.allChecks`, the list `fsae-check` runs. A check added to
the command without a proof here breaks the build.
-/

namespace Fsae

structure VerifiedRule where
  entry : CheckEntry
  Spec : Design → Prop
  correct : ∀ d, Decides (entry.decide d) (Spec d)

theorem VerifiedRule.sound (r : VerifiedRule) (d : Design) : r.entry.decide d = .yes → r.Spec d :=
  (r.correct d).yes

theorem VerifiedRule.refute (r : VerifiedRule) (d : Design) : r.entry.decide d = .no → ¬ r.Spec d :=
  (r.correct d).no

def roleSizeRule (e : CheckEntry) (roles : List Role) (h : ∀ d, e.decide d = Tri.all (d.withRoles roles) roleSizeTri) :
    VerifiedRule :=
  ⟨e, RoleSizeSpec roles, fun d => by rw [h]; exact Decides.all (fun m _ => decides_roleSize m)⟩

def verified : List VerifiedRule := [
  -- A. tube sizes
  ⟨F_3_2_1, F_3_2_1.Spec, F_3_2_1.decides⟩,
  ⟨F_3_5_3_a, F_3_5_3_a.Spec, F_3_5_3_a.decides⟩,
  roleSizeRule F_5_7_1 [.frontHoop] (fun _ => rfl),
  ⟨F_5_8_1, F_5_8_1.Spec, F_5_8_1.decides⟩,
  roleSizeRule F_5_9_1_size [.mainHoopBrace] (fun _ => rfl),
  ⟨F_5_10_1_b, F_5_10_1_b.Spec, F_5_10_1_b.decides⟩,
  roleSizeRule F_6_1 [.frontBulkhead] (fun _ => rfl),
  roleSizeRule F_6_2_1 [.frontBulkheadSupport] (fun _ => rfl),
  roleSizeRule F_6_3_1 [.frontHoopBrace] (fun _ => rfl),
  roleSizeRule F_6_4_1 [.sideImpactUpper, .sideImpactLower, .sideImpactDiagonal] (fun _ => rfl),
  ⟨F_6_5_1_a, F_6_5_1_a.Spec, F_6_5_1_a.decides⟩,
  roleSizeRule F_6_6_1 [.mainHoopBraceSupport] (fun _ => rfl),
  -- B. lengths and heights
  ⟨F_5_2_1, F_5_2_1.Spec, F_5_2_1.decides⟩,
  ⟨F_5_8_4, F_5_8_4.Spec, F_5_8_4.decides⟩,
  ⟨F_5_9_4, F_5_9_4.Spec, F_5_9_4.decides⟩,
  ⟨F_6_3_4, F_6_3_4.Spec, F_6_3_4.decides⟩,
  ⟨F_5_7_4, F_5_7_4.Spec, F_5_7_4.decides⟩,
  ⟨F_5_7_5, F_5_7_5.Spec, F_5_7_5.decides⟩,
  ⟨F_6_4_4_b, F_6_4_4_b.Spec, F_6_4_4_b.decides⟩,
  ⟨V_1_2_side, V_1_2_side.Spec, V_1_2_side.decides⟩,
  ⟨V_1_2_axle, V_1_2_axle.Spec, V_1_2_axle.decides⟩,
  ⟨V_1_3_2, V_1_3_2.Spec, V_1_3_2.decides⟩,
  ⟨V_1_4_2, V_1_4_2.Spec, V_1_4_2.decides⟩,
  ⟨V_1_4_2_should, V_1_4_2_should.Spec, V_1_4_2_should.decides⟩,
  -- C. angles
  ⟨F_5_8_3_a, F_5_8_3_a.Spec, F_5_8_3_a.decides⟩,
  ⟨F_5_8_3_b, F_5_8_3_b.Spec, F_5_8_3_b.decides⟩,
  ⟨F_5_7_6, F_5_7_6.Spec, F_5_7_6.decides⟩,
  ⟨F_5_9_5_3d, F_5_9_5_3d.Spec, F_5_9_5_3d.decides⟩,
  ⟨F_5_9_5_side, F_5_9_5_side.Spec, F_5_9_5_side.decides⟩,
  -- D. structure
  ⟨F_5_6_1, F_5_6_1.Spec, F_5_6_1.decides⟩,
  ⟨F_5_8_2, F_5_8_2.Spec, F_5_8_2.decides⟩,
  ⟨F_5_7_3, F_5_7_3.Spec, F_5_7_3.decides⟩,
  ⟨F_5_9_2, F_5_9_2.Spec, F_5_9_2.decides⟩,
  ⟨F_5_9_6, F_5_9_6.Spec, F_5_9_6.decides⟩,
  ⟨F_6_3_2, F_6_3_2.Spec, F_6_3_2.decides⟩,
  ⟨F_6_3_3, F_6_3_3.Spec, F_6_3_3.decides⟩,
  ⟨F_6_3_6, F_6_3_6.Spec, F_6_3_6.decides⟩,
  ⟨F_6_4_3, F_6_4_3.Spec, F_6_4_3.decides⟩,
  ⟨F_6_4_4_a, F_6_4_4_a.Spec, F_6_4_4_a.decides⟩,
  ⟨F_6_4_5, F_6_4_5.Spec, F_6_4_5.decides⟩,
  ⟨F_6_4_6_a, F_6_4_6_a.Spec, F_6_4_6_a.decides⟩,
  ⟨F_6_4_6_a_incl, F_6_4_6_a_incl.Spec, F_6_4_6_a_incl.decides⟩,
  ⟨F_6_2_3_count, F_6_2_3_count.Spec, F_6_2_3_count.decides⟩,
  ⟨F_6_5_1_b, F_6_5_1_b.Spec, F_6_5_1_b.decides⟩,
  ⟨F_6_6_2_a, F_6_6_2_a.Spec, F_6_6_2_a.decides⟩,
  ⟨F_6_6_2_b, F_6_6_2_b.Spec, F_6_6_2_b.decides⟩,
  ⟨F_5_10_1_a, F_5_10_1_a.Spec, F_5_10_1_a.decides⟩,
  -- triangulation (F.1.17)
  ⟨F_6_4_6_b, F_6_4_6_b.Spec, F_6_4_6_b.decides⟩,
  ⟨F_6_2_3_d, F_6_2_3_d.Spec, F_6_2_3_d.decides⟩,
  ⟨F_6_6_2, F_6_6_2.Spec, F_6_6_2.decides⟩,
  ⟨F_5_6_2, F_5_6_2.Spec, F_5_6_2.decides⟩,
  ⟨F_5_6_3, F_5_6_3.Spec, F_5_6_3.decides⟩,
  ⟨F_5_9_3, F_5_9_3.Spec, F_5_9_3.decides⟩,
  ⟨F_5_7_8, F_5_7_8.Spec, F_5_7_8.decides⟩,
  -- supports and straight members
  ⟨F_6_2_3_a, F_6_2_3_a.Spec, F_6_2_3_a.decides⟩,
  ⟨F_6_2_3_b, F_6_2_3_b.Spec, F_6_2_3_b.decides⟩,
  ⟨F_6_2_3_c, F_6_2_3_c.Spec, F_6_2_3_c.decides⟩,
  ⟨F_6_3_5, F_6_3_5.Spec, F_6_3_5.decides⟩,
  ⟨F_6_5_2, F_6_5_2.Spec, F_6_5_2.decides⟩,
  ⟨F_5_2_3, F_5_2_3.Spec, F_5_2_3.decides⟩,
  -- E. driver template
  ⟨F_5_6_5, F_5_6_5.Spec, F_5_6_5.decides⟩,
  ⟨F_5_6_4_a, F_5_6_4_a.Spec, F_5_6_4_a.decides⟩,
  ⟨F_5_6_4_b, F_5_6_4_b.Spec, F_5_6_4_b.decides⟩,
  ⟨F_5_6_4_c, F_5_6_4_c.Spec, F_5_6_4_c.decides⟩
]

/-- The checks with proofs are exactly the checks the command runs, in order. -/
theorem all_checks_verified : verified.map (·.entry) = allChecks := rfl

/-! ## The car layout checks

`layout-check` runs `Fsae.layoutChecks` on a car layout. The same holds:
every check it runs is proved, and V.1.2 / V.1.3.2 are literally the frame
checker's own checks and proofs. -/

def layoutVerified : List VerifiedRule := [
  ⟨V_1_2_side, V_1_2_side.Spec, V_1_2_side.decides⟩,
  ⟨V_1_2_axle, V_1_2_axle.Spec, V_1_2_axle.decides⟩,
  ⟨V_1_3_2, V_1_3_2.Spec, V_1_3_2.decides⟩,
  ⟨V_1_1_c, V_1_1_c.Spec, V_1_1_c.decides⟩,
  ⟨F_8_2_1, F_8_2_1.Spec, F_8_2_1.decides⟩,
  ⟨F_8_5_7_a, F_8_5_7_a.Spec, F_8_5_7_a.decides⟩,
  ⟨F_8_5_7_b, F_8_5_7_b.Spec, F_8_5_7_b.decides⟩,
  ⟨F_8_6_3_a, F_8_6_3_a.Spec, F_8_6_3_a.decides⟩,
  ⟨F_8_6_3_c, F_8_6_3_c.Spec, F_8_6_3_c.decides⟩,
  ⟨T_3_4_2_c, T_3_4_2_c.Spec, T_3_4_2_c.decides⟩,
  ⟨T_9_3_1_a, T_9_3_1_a.Spec, T_9_3_1_a.decides⟩,
  ⟨T_9_3_1_c, T_9_3_1_c.Spec, T_9_3_1_c.decides⟩
]

/-- The layout checks with proofs are exactly the checks `layout-check` runs, in order. -/
theorem layout_checks_verified : layoutVerified.map (·.entry) = layoutChecks := rfl

/-- With `--frame`: the layout checks, the rules needing both, and the frame
checker's own driver template checks and proofs. -/
def layoutFrameExtra : List VerifiedRule := [
  ⟨F_8_6_3_b, F_8_6_3_b.Spec, F_8_6_3_b.decides⟩,
  ⟨F_8_5_6_a, F_8_5_6_a.Spec, F_8_5_6_a.decides⟩,
  ⟨F_8_4_3, F_8_4_3.Spec, F_8_4_3.decides⟩,
  ⟨F_5_6_5, F_5_6_5.Spec, F_5_6_5.decides⟩,
  ⟨F_5_6_4_a, F_5_6_4_a.Spec, F_5_6_4_a.decides⟩,
  ⟨F_5_6_4_b, F_5_6_4_b.Spec, F_5_6_4_b.decides⟩,
  ⟨F_5_6_4_c, F_5_6_4_c.Spec, F_5_6_4_c.decides⟩,
  ⟨T_1_4_4, T_1_4_4.Spec, T_1_4_4.decides⟩,
  ⟨T_9_2_1, T_9_2_1.Spec, T_9_2_1.decides⟩,
  ⟨T_1_5_1, T_1_5_1.Spec, T_1_5_1.decides⟩,
  ⟨IC_1_2, IC_1_2.Spec, IC_1_2.decides⟩,
  ⟨T_9_3_1_b, T_9_3_1_b.Spec, T_9_3_1_b.decides⟩,
  ⟨T_1_8, T_1_8.Spec, T_1_8.decides⟩,
  ⟨T_2_8, T_2_8.Spec, T_2_8.decides⟩,
  ⟨IC_2_2_2, IC_2_2_2.Spec, IC_2_2_2.decides⟩,
  ⟨IC_9_4_2, IC_9_4_2.Spec, IC_9_4_2.decides⟩,
  ⟨V_3_1_1, V_3_1_1.Spec, V_3_1_1.decides⟩,
  ⟨T_2_5_4_a, T_2_5_4_a.Spec, T_2_5_4_a.decides⟩,
  ⟨T_2_5_5, T_2_5_5.Spec, T_2_5_5.decides⟩,
  ⟨T_2_6_2, T_2_6_2.Spec, T_2_6_2.decides⟩,
  ⟨T_2_6_3_a, T_2_6_3_a.Spec, T_2_6_3_a.decides⟩,
  ⟨T_2_7_2_a, T_2_7_2_a.Spec, T_2_7_2_a.decides⟩,
  ⟨T_2_4_1, T_2_4_1.Spec, T_2_4_1.decides⟩,
  ⟨T_3_1_9, T_3_1_9.Spec, T_3_1_9.decides⟩,
  ⟨T_3_1_3, T_3_1_3.Spec, T_3_1_3.decides⟩,
  ⟨T_3_1_4, T_3_1_4.Spec, T_3_1_4.decides⟩,
  ⟨T_2_6_1, T_2_6_1.Spec, T_2_6_1.decides⟩,
  ⟨F_9_1_2, F_9_1_2.Spec, F_9_1_2.decides⟩,
  ⟨F_9_1_1_a, F_9_1_1_a.Spec, F_9_1_1_a.decides⟩,
  ⟨F_9_1_1_b, F_9_1_1_b.Spec, F_9_1_1_b.decides⟩,
  ⟨IC_5_4_1, IC_5_4_1.Spec, IC_5_4_1.decides⟩,
  ⟨IC_5_4_2_a, IC_5_4_2_a.Spec, IC_5_4_2_a.decides⟩,
  ⟨IC_5_4_2_b, IC_5_4_2_b.Spec, IC_5_4_2_b.decides⟩,
  ⟨IC_5_4_3, IC_5_4_3.Spec, IC_5_4_3.decides⟩,
  ⟨V_1_1_a, V_1_1_a.Spec, V_1_1_a.decides⟩,
  ⟨V_1_1_b, V_1_1_b.Spec, V_1_1_b.decides⟩,
  ⟨F_8_6_1, F_8_6_1.Spec, F_8_6_1.decides⟩,
  ⟨VE_2_1_2_d, VE_2_1_2_d.Spec, VE_2_1_2_d.decides⟩,
  ⟨VE_2_1_2_e, VE_2_1_2_e.Spec, VE_2_1_2_e.decides⟩,
  ⟨VE_2_1_2_f, VE_2_1_2_f.Spec, VE_2_1_2_f.decides⟩,
  ⟨VE_2_1_2_g, VE_2_1_2_g.Spec, VE_2_1_2_g.decides⟩,
  ⟨VE_2_1_2_h, VE_2_1_2_h.Spec, VE_2_1_2_h.decides⟩,
  ⟨VE_2_1_2_i, VE_2_1_2_i.Spec, VE_2_1_2_i.decides⟩,
  ⟨IC_7_2_2_a, IC_7_2_2_a.Spec, IC_7_2_2_a.decides⟩,
  ⟨IC_7_2_2_b, IC_7_2_2_b.Spec, IC_7_2_2_b.decides⟩,
  ⟨T_2_5_4_b, T_2_5_4_b.Spec, T_2_5_4_b.decides⟩,
  ⟨T_1_1, T_1_1.Spec, T_1_1.decides⟩,
  ⟨T_1_2, T_1_2.Spec, T_1_2.decides⟩,
  ⟨V_3_2_4_a, V_3_2_4_a.Spec, V_3_2_4_a.decides⟩,
  ⟨V_3_2_5, V_3_2_5.Spec, V_3_2_5.decides⟩,
  ⟨IC_2_4_1, IC_2_4_1.Spec, IC_2_4_1.decides⟩,
  ⟨IC_2_4_2, IC_2_4_2.Spec, IC_2_4_2.decides⟩,
  ⟨IC_2_4_3, IC_2_4_3.Spec, IC_2_4_3.decides⟩,
  ⟨IC_3_1_1, IC_3_1_1.Spec, IC_3_1_1.decides⟩,
  ⟨V_1_4_1, V_1_4_1.Spec, V_1_4_1.decides⟩,
  ⟨V_1_4_2, V_1_4_2.Spec, V_1_4_2.decides⟩,
  ⟨V_1_4_2_should, V_1_4_2_should.Spec, V_1_4_2_should.decides⟩,
  ⟨V_1_4_2_a, V_1_4_2_a.Spec, V_1_4_2_a.decides⟩,
  ⟨T_7_1_2, T_7_1_2.Spec, T_7_1_2.decides⟩,
  ⟨T_7_1_3, T_7_1_3.Spec, T_7_1_3.decides⟩,
  ⟨T_7_1_4, T_7_1_4.Spec, T_7_1_4.decides⟩,
  ⟨T_7_1_5, T_7_1_5.Spec, T_7_1_5.decides⟩,
  ⟨T_7_2_3, T_7_2_3.Spec, T_7_2_3.decides⟩,
  ⟨T_7_2_4, T_7_2_4.Spec, T_7_2_4.decides⟩,
  ⟨T_7_4, T_7_4.Spec, T_7_4.decides⟩,
  ⟨T_7_5, T_7_5.Spec, T_7_5.decides⟩,
  ⟨T_7_6, T_7_6.Spec, T_7_6.decides⟩,
  ⟨T_7_7_1, T_7_7_1.Spec, T_7_7_1.decides⟩,
  ⟨T_7_7_2, T_7_7_2.Spec, T_7_7_2.decides⟩,
  ⟨IC_9_1_1, IC_9_1_1.Spec, IC_9_1_1.decides⟩,
  ⟨IC_9_1_2, IC_9_1_2.Spec, IC_9_1_2.decides⟩,
  ⟨IC_9_1_3, IC_9_1_3.Spec, IC_9_1_3.decides⟩,
  ⟨IC_9_2_1, IC_9_2_1.Spec, IC_9_2_1.decides⟩,
  ⟨IC_9_2_2_a, IC_9_2_2_a.Spec, IC_9_2_2_a.decides⟩,
  ⟨IC_9_2_2_b, IC_9_2_2_b.Spec, IC_9_2_2_b.decides⟩,
  ⟨IC_9_3_2_a, IC_9_3_2_a.Spec, IC_9_3_2_a.decides⟩,
  ⟨IC_9_3_2_b, IC_9_3_2_b.Spec, IC_9_3_2_b.decides⟩,
  ⟨IC_9_4_1_a, IC_9_4_1_a.Spec, IC_9_4_1_a.decides⟩,
  ⟨IC_9_4_1_b, IC_9_4_1_b.Spec, IC_9_4_1_b.decides⟩,
  ⟨T_3_3_2_a, T_3_3_2_a.Spec, T_3_3_2_a.decides⟩,
  ⟨T_3_3_2_b, T_3_3_2_b.Spec, T_3_3_2_b.decides⟩,
  ⟨T_3_3_3, T_3_3_3.Spec, T_3_3_3.decides⟩,
  ⟨T_3_3_4, T_3_3_4.Spec, T_3_3_4.decides⟩,
  ⟨T_3_3_5, T_3_3_5.Spec, T_3_3_5.decides⟩,
  ⟨T_9_4_1, T_9_4_1.Spec, T_9_4_1.decides⟩,
  ⟨T_9_4_2, T_9_4_2.Spec, T_9_4_2.decides⟩,
  ⟨T_9_4_3_a, T_9_4_3_a.Spec, T_9_4_3_a.decides⟩,
  ⟨T_9_4_3_b, T_9_4_3_b.Spec, T_9_4_3_b.decides⟩,
  ⟨T_9_4_3_c, T_9_4_3_c.Spec, T_9_4_3_c.decides⟩,
  ⟨T_5_5_1, T_5_5_1.Spec, T_5_5_1.decides⟩,
  ⟨T_5_5_2, T_5_5_2.Spec, T_5_5_2.decides⟩,
  ⟨T_5_5_3, T_5_5_3.Spec, T_5_5_3.decides⟩,
  ⟨T_5_5_4, T_5_5_4.Spec, T_5_5_4.decides⟩,
  ⟨T_5_5_5, T_5_5_5.Spec, T_5_5_5.decides⟩,
  ⟨T_5_6_1, T_5_6_1.Spec, T_5_6_1.decides⟩,
  ⟨T_5_6_2_a, T_5_6_2_a.Spec, T_5_6_2_a.decides⟩,
  ⟨T_5_6_2_b, T_5_6_2_b.Spec, T_5_6_2_b.decides⟩,
  ⟨T_5_6_2_c, T_5_6_2_c.Spec, T_5_6_2_c.decides⟩,
  ⟨T_5_6_3, T_5_6_3.Spec, T_5_6_3.decides⟩,
  ⟨T_5_6_4, T_5_6_4.Spec, T_5_6_4.decides⟩,
  ⟨T_5_6_5, T_5_6_5.Spec, T_5_6_5.decides⟩,
  ⟨IC_7_1_1, IC_7_1_1.Spec, IC_7_1_1.decides⟩,
  ⟨T_1_6_3, T_1_6_3.Spec, T_1_6_3.decides⟩,
  ⟨IC_7_2_3, IC_7_2_3.Spec, IC_7_2_3.decides⟩,
  ⟨T_1_6_1, T_1_6_1.Spec, T_1_6_1.decides⟩,
  ⟨IC_7_2_1, IC_7_2_1.Spec, IC_7_2_1.decides⟩,
  ⟨IC_7_2_4, IC_7_2_4.Spec, IC_7_2_4.decides⟩,
  ⟨IC_7_3_2, IC_7_3_2.Spec, IC_7_3_2.decides⟩,
  ⟨IC_7_4, IC_7_4.Spec, IC_7_4.decides⟩,
  ⟨T_5_2_1, T_5_2_1.Spec, T_5_2_1.decides⟩,
  ⟨T_5_2_2_a, T_5_2_2_a.Spec, T_5_2_2_a.decides⟩,
  ⟨T_5_2_2_b, T_5_2_2_b.Spec, T_5_2_2_b.decides⟩,
  ⟨T_5_2_2_c, T_5_2_2_c.Spec, T_5_2_2_c.decides⟩,
  ⟨T_5_2_2_d, T_5_2_2_d.Spec, T_5_2_2_d.decides⟩,
  ⟨T_5_2_5, T_5_2_5.Spec, T_5_2_5.decides⟩,
  ⟨T_5_2_7_a, T_5_2_7_a.Spec, T_5_2_7_a.decides⟩,
  ⟨T_5_2_7_b, T_5_2_7_b.Spec, T_5_2_7_b.decides⟩,
  ⟨T_5_2_7_c, T_5_2_7_c.Spec, T_5_2_7_c.decides⟩,
  ⟨T_5_2_7_d, T_5_2_7_d.Spec, T_5_2_7_d.decides⟩,
  ⟨T_5_2_9, T_5_2_9.Spec, T_5_2_9.decides⟩,
  ⟨T_5_2_10_a, T_5_2_10_a.Spec, T_5_2_10_a.decides⟩,
  ⟨T_5_2_10_b, T_5_2_10_b.Spec, T_5_2_10_b.decides⟩,
  ⟨T_5_2_10_c, T_5_2_10_c.Spec, T_5_2_10_c.decides⟩,
  ⟨T_3_1_8, T_3_1_8.Spec, T_3_1_8.decides⟩,
  ⟨IC_2_3_3_a, IC_2_3_3_a.Spec, IC_2_3_3_a.decides⟩,
  ⟨IC_2_3_3_b, IC_2_3_3_b.Spec, IC_2_3_3_b.decides⟩,
  ⟨IC_5_3_1_a, IC_5_3_1_a.Spec, IC_5_3_1_a.decides⟩,
  ⟨IC_5_3_1_b, IC_5_3_1_b.Spec, IC_5_3_1_b.decides⟩,
  ⟨T_1_7_1, T_1_7_1.Spec, T_1_7_1.decides⟩,
  ⟨T_1_7_2, T_1_7_2.Spec, T_1_7_2.decides⟩,
  ⟨T_1_7_3, T_1_7_3.Spec, T_1_7_3.decides⟩,
  ⟨T_1_7_4, T_1_7_4.Spec, T_1_7_4.decides⟩,
  ⟨T_1_8_1, T_1_8_1.Spec, T_1_8_1.decides⟩,
  ⟨T_1_8_3_a, T_1_8_3_a.Spec, T_1_8_3_a.decides⟩,
  ⟨T_1_8_3_b, T_1_8_3_b.Spec, T_1_8_3_b.decides⟩,
  ⟨T_1_8_4_a, T_1_8_4_a.Spec, T_1_8_4_a.decides⟩,
  ⟨T_1_8_4_b, T_1_8_4_b.Spec, T_1_8_4_b.decides⟩,
  ⟨T_1_8_6_a, T_1_8_6_a.Spec, T_1_8_6_a.decides⟩,
  ⟨T_1_8_6_b, T_1_8_6_b.Spec, T_1_8_6_b.decides⟩,
  ⟨T_1_8_6_c, T_1_8_6_c.Spec, T_1_8_6_c.decides⟩,
  ⟨T_1_8_6_d, T_1_8_6_d.Spec, T_1_8_6_d.decides⟩,
  ⟨T_1_8_6_e, T_1_8_6_e.Spec, T_1_8_6_e.decides⟩
]

def layoutFrameVerified : List VerifiedRule := layoutVerified ++ layoutFrameExtra

set_option maxRecDepth 2000 in
/-- The checks `layout-check --frame` runs are exactly these proved ones, in order. -/
theorem layout_frame_checks_verified : layoutFrameVerified.map (·.entry) = layoutFrameChecks := rfl

/-- The checks of `systems-check` (`systems.json` with a layout and frame), proved. -/
def systemsVerified : List VerifiedRule := [
  ⟨L_T_1_6_3, L_T_1_6_3.Spec, L_T_1_6_3.decides⟩,
  ⟨L_IC_7_1_1, L_IC_7_1_1.Spec, L_IC_7_1_1.decides⟩,
  ⟨L_IC_3_3_1_a, L_IC_3_3_1_a.Spec, L_IC_3_3_1_a.decides⟩,
  ⟨L_IC_3_3_1_b, L_IC_3_3_1_b.Spec, L_IC_3_3_1_b.decides⟩,
  ⟨L_IC_3_3_1_c, L_IC_3_3_1_c.Spec, L_IC_3_3_1_c.decides⟩,
  ⟨L_IC_3_3_1_d, L_IC_3_3_1_d.Spec, L_IC_3_3_1_d.decides⟩,
  ⟨L_T_3_1_7, L_T_3_1_7.Spec, L_T_3_1_7.decides⟩,
  ⟨L_T_3_1_9, L_T_3_1_9.Spec, L_T_3_1_9.decides⟩,
  ⟨L_F_9_1_1_a, L_F_9_1_1_a.Spec, L_F_9_1_1_a.decides⟩,
  ⟨L_F_9_1_2, L_F_9_1_2.Spec, L_F_9_1_2.decides⟩,
  ⟨L_IC_5_6_1, L_IC_5_6_1.Spec, L_IC_5_6_1.decides⟩,
  ⟨L_IC_5_6_2, L_IC_5_6_2.Spec, L_IC_5_6_2.decides⟩,
  ⟨L_IC_5_6_3, L_IC_5_6_3.Spec, L_IC_5_6_3.decides⟩,
  ⟨L_IC_5_7_1, L_IC_5_7_1.Spec, L_IC_5_7_1.decides⟩,
  ⟨L_IC_5_7_2, L_IC_5_7_2.Spec, L_IC_5_7_2.decides⟩,
  ⟨L_IC_5_7_3, L_IC_5_7_3.Spec, L_IC_5_7_3.decides⟩,
  ⟨L_IC_5_7_4, L_IC_5_7_4.Spec, L_IC_5_7_4.decides⟩,
  ⟨L_IC_5_7_5, L_IC_5_7_5.Spec, L_IC_5_7_5.decides⟩,
  ⟨L_IC_6_1_1, L_IC_6_1_1.Spec, L_IC_6_1_1.decides⟩,
  ⟨L_T_5_2_2_d, L_T_5_2_2_d.Spec, L_T_5_2_2_d.decides⟩,
  ⟨L_T_5_6_5, L_T_5_6_5.Spec, L_T_5_6_5.decides⟩,
  ⟨L_T_1_8_1_a, L_T_1_8_1_a.Spec, L_T_1_8_1_a.decides⟩,
  ⟨L_T_1_8_6_d, L_T_1_8_6_d.Spec, L_T_1_8_6_d.decides⟩,
  ⟨L_T_8_2_1, L_T_8_2_1.Spec, L_T_8_2_1.decides⟩,
  ⟨L_T_8_2_2, L_T_8_2_2.Spec, L_T_8_2_2.decides⟩,
  ⟨L_T_8_2_3, L_T_8_2_3.Spec, L_T_8_2_3.decides⟩,
  ⟨L_T_8_2_4, L_T_8_2_4.Spec, L_T_8_2_4.decides⟩,
  ⟨L_T_8_2_5, L_T_8_2_5.Spec, L_T_8_2_5.decides⟩,
  ⟨L_T_8_3_1, L_T_8_3_1.Spec, L_T_8_3_1.decides⟩,
  ⟨L_T_8_3_3, L_T_8_3_3.Spec, L_T_8_3_3.decides⟩,
  ⟨L_T_8_4, L_T_8_4.Spec, L_T_8_4.decides⟩,
  ⟨L_V_3_1_4, L_V_3_1_4.Spec, L_V_3_1_4.decides⟩,
  ⟨L_V_3_1_5, L_V_3_1_5.Spec, L_V_3_1_5.decides⟩,
  ⟨L_V_3_2_8, L_V_3_2_8.Spec, L_V_3_2_8.decides⟩,
  ⟨L_T_3_1_10, L_T_3_1_10.Spec, L_T_3_1_10.decides⟩,
  ⟨L_IC_6_1_2_d, L_IC_6_1_2_d.Spec, L_IC_6_1_2_d.decides⟩,
  ⟨S_T_5_2_9, S_T_5_2_9.Spec, S_T_5_2_9.decides⟩,
  ⟨L_T_2_4_3_a, L_T_2_4_3_a.Spec, L_T_2_4_3_a.decides⟩,
  ⟨L_T_2_4_3_b, L_T_2_4_3_b.Spec, L_T_2_4_3_b.decides⟩,
  ⟨L_T_2_4_3_c, L_T_2_4_3_c.Spec, L_T_2_4_3_c.decides⟩,
  ⟨L_T_2_4_3_d, L_T_2_4_3_d.Spec, L_T_2_4_3_d.decides⟩,
  ⟨L_T_2_4_4_a, L_T_2_4_4_a.Spec, L_T_2_4_4_a.decides⟩,
  ⟨L_T_2_4_4_b, L_T_2_4_4_b.Spec, L_T_2_4_4_b.decides⟩,
  ⟨L_T_2_4_4_c, L_T_2_4_4_c.Spec, L_T_2_4_4_c.decides⟩,
  ⟨L_T_2_5_8, L_T_2_5_8.Spec, L_T_2_5_8.decides⟩,
  ⟨L_T_2_6_4, L_T_2_6_4.Spec, L_T_2_6_4.decides⟩,
  ⟨L_T_2_7_5, L_T_2_7_5.Spec, L_T_2_7_5.decides⟩,
  ⟨L_F_5_4_1, L_F_5_4_1.Spec, L_F_5_4_1.decides⟩,
  ⟨L_F_5_4_2, L_F_5_4_2.Spec, L_F_5_4_2.decides⟩,
  ⟨L_F_5_4_3, L_F_5_4_3.Spec, L_F_5_4_3.decides⟩,
  ⟨L_T_3_1_1, L_T_3_1_1.Spec, L_T_3_1_1.decides⟩,
  ⟨L_T_3_1_2_a, L_T_3_1_2_a.Spec, L_T_3_1_2_a.decides⟩,
  ⟨L_T_3_1_2_b, L_T_3_1_2_b.Spec, L_T_3_1_2_b.decides⟩,
  ⟨L_T_3_1_2_c, L_T_3_1_2_c.Spec, L_T_3_1_2_c.decides⟩,
  ⟨L_T_3_1_3, L_T_3_1_3.Spec, L_T_3_1_3.decides⟩,
  ⟨L_T_3_1_4, L_T_3_1_4.Spec, L_T_3_1_4.decides⟩,
  ⟨L_T_3_1_6, L_T_3_1_6.Spec, L_T_3_1_6.decides⟩,
  ⟨L_T_3_2_1, L_T_3_2_1.Spec, L_T_3_2_1.decides⟩,
  ⟨L_T_3_2_2, L_T_3_2_2.Spec, L_T_3_2_2.decides⟩,
  ⟨L_T_3_2_3, L_T_3_2_3.Spec, L_T_3_2_3.decides⟩,
  ⟨L_T_3_3_1, L_T_3_3_1.Spec, L_T_3_3_1.decides⟩,
  ⟨L_T_3_4_1, L_T_3_4_1.Spec, L_T_3_4_1.decides⟩,
  ⟨L_T_3_4_2_a, L_T_3_4_2_a.Spec, L_T_3_4_2_a.decides⟩,
  ⟨L_T_3_4_2_b, L_T_3_4_2_b.Spec, L_T_3_4_2_b.decides⟩,
  ⟨L_T_3_4_3, L_T_3_4_3.Spec, L_T_3_4_3.decides⟩,
  ⟨L_T_3_4_4, L_T_3_4_4.Spec, L_T_3_4_4.decides⟩,
  ⟨L_T_1_3_1, L_T_1_3_1.Spec, L_T_1_3_1.decides⟩,
  ⟨L_T_1_3_2, L_T_1_3_2.Spec, L_T_1_3_2.decides⟩,
  ⟨L_T_1_3_3, L_T_1_3_3.Spec, L_T_1_3_3.decides⟩,
  ⟨L_T_1_3_4, L_T_1_3_4.Spec, L_T_1_3_4.decides⟩,
  ⟨L_T_1_4_1, L_T_1_4_1.Spec, L_T_1_4_1.decides⟩,
  ⟨L_T_1_4_2, L_T_1_4_2.Spec, L_T_1_4_2.decides⟩,
  ⟨L_T_1_4_3, L_T_1_4_3.Spec, L_T_1_4_3.decides⟩,
  ⟨L_T_2_2_1, L_T_2_2_1.Spec, L_T_2_2_1.decides⟩,
  ⟨L_T_2_2_2, L_T_2_2_2.Spec, L_T_2_2_2.decides⟩,
  ⟨L_T_2_2_3, L_T_2_2_3.Spec, L_T_2_2_3.decides⟩,
  ⟨L_T_2_2_4, L_T_2_2_4.Spec, L_T_2_2_4.decides⟩,
  ⟨L_T_2_2_5, L_T_2_2_5.Spec, L_T_2_2_5.decides⟩,
  ⟨L_T_2_2_6, L_T_2_2_6.Spec, L_T_2_2_6.decides⟩,
  ⟨L_T_2_3_1, L_T_2_3_1.Spec, L_T_2_3_1.decides⟩,
  ⟨L_T_2_3_2, L_T_2_3_2.Spec, L_T_2_3_2.decides⟩,
  ⟨L_T_2_3_3, L_T_2_3_3.Spec, L_T_2_3_3.decides⟩,
  ⟨L_T_2_4_2, L_T_2_4_2.Spec, L_T_2_4_2.decides⟩,
  ⟨L_T_2_4_5, L_T_2_4_5.Spec, L_T_2_4_5.decides⟩,
  ⟨L_T_2_4_6, L_T_2_4_6.Spec, L_T_2_4_6.decides⟩,
  ⟨L_T_2_5_1, L_T_2_5_1.Spec, L_T_2_5_1.decides⟩,
  ⟨L_T_2_5_2, L_T_2_5_2.Spec, L_T_2_5_2.decides⟩,
  ⟨L_T_2_5_3, L_T_2_5_3.Spec, L_T_2_5_3.decides⟩,
  ⟨L_T_2_5_6, L_T_2_5_6.Spec, L_T_2_5_6.decides⟩,
  ⟨L_T_2_5_7, L_T_2_5_7.Spec, L_T_2_5_7.decides⟩,
  ⟨L_T_2_6_3, L_T_2_6_3.Spec, L_T_2_6_3.decides⟩,
  ⟨L_T_2_7_1, L_T_2_7_1.Spec, L_T_2_7_1.decides⟩,
  ⟨L_T_2_7_3, L_T_2_7_3.Spec, L_T_2_7_3.decides⟩,
  ⟨L_T_2_7_4, L_T_2_7_4.Spec, L_T_2_7_4.decides⟩,
  ⟨L_T_2_8_1, L_T_2_8_1.Spec, L_T_2_8_1.decides⟩,
  ⟨L_T_2_8_2, L_T_2_8_2.Spec, L_T_2_8_2.decides⟩,
  ⟨L_T_2_8_3, L_T_2_8_3.Spec, L_T_2_8_3.decides⟩,
  ⟨L_T_2_8_4, L_T_2_8_4.Spec, L_T_2_8_4.decides⟩,
  ⟨L_T_2_8_5, L_T_2_8_5.Spec, L_T_2_8_5.decides⟩,
  ⟨L_T_2_8_7_a, L_T_2_8_7_a.Spec, L_T_2_8_7_a.decides⟩,
  ⟨L_T_2_8_7_e, L_T_2_8_7_e.Spec, L_T_2_8_7_e.decides⟩,
  ⟨L_V_3_1_1, L_V_3_1_1.Spec, L_V_3_1_1.decides⟩,
  ⟨L_V_3_1_3, L_V_3_1_3.Spec, L_V_3_1_3.decides⟩,
  ⟨L_V_3_2_1, L_V_3_2_1.Spec, L_V_3_2_1.decides⟩,
  ⟨L_V_3_2_2, L_V_3_2_2.Spec, L_V_3_2_2.decides⟩,
  ⟨L_V_3_2_3, L_V_3_2_3.Spec, L_V_3_2_3.decides⟩,
  ⟨L_V_3_2_6, L_V_3_2_6.Spec, L_V_3_2_6.decides⟩,
  ⟨L_V_3_2_7, L_V_3_2_7.Spec, L_V_3_2_7.decides⟩,
  ⟨L_V_3_2_9, L_V_3_2_9.Spec, L_V_3_2_9.decides⟩,
  ⟨L_V_3_2_10, L_V_3_2_10.Spec, L_V_3_2_10.decides⟩,
  ⟨L_V_3_3_2, L_V_3_3_2.Spec, L_V_3_3_2.decides⟩,
  ⟨L_V_3_3_3, L_V_3_3_3.Spec, L_V_3_3_3.decides⟩,
  ⟨L_V_3_3_4, L_V_3_3_4.Spec, L_V_3_3_4.decides⟩,
  ⟨L_V_4_1, L_V_4_1.Spec, L_V_4_1.decides⟩,
  ⟨L_V_4_2_1, L_V_4_2_1.Spec, L_V_4_2_1.decides⟩,
  ⟨L_V_4_2_2, L_V_4_2_2.Spec, L_V_4_2_2.decides⟩,
  ⟨L_V_4_2_3, L_V_4_2_3.Spec, L_V_4_2_3.decides⟩,
  ⟨L_V_4_3_2, L_V_4_3_2.Spec, L_V_4_3_2.decides⟩,
  ⟨L_V_4_3_4, L_V_4_3_4.Spec, L_V_4_3_4.decides⟩,
  ⟨L_V_4_3_5, L_V_4_3_5.Spec, L_V_4_3_5.decides⟩,
  ⟨L_IC_2_3_1, L_IC_2_3_1.Spec, L_IC_2_3_1.decides⟩,
  ⟨L_IC_2_3_2, L_IC_2_3_2.Spec, L_IC_2_3_2.decides⟩,
  ⟨L_IC_2_3_3_a, L_IC_2_3_3_a.Spec, L_IC_2_3_3_a.decides⟩,
  ⟨L_IC_2_3_3_b, L_IC_2_3_3_b.Spec, L_IC_2_3_3_b.decides⟩,
  ⟨L_IC_2_4_4, L_IC_2_4_4.Spec, L_IC_2_4_4.decides⟩,
  ⟨L_IC_2_4_5, L_IC_2_4_5.Spec, L_IC_2_4_5.decides⟩,
  ⟨L_IC_2_4_6, L_IC_2_4_6.Spec, L_IC_2_4_6.decides⟩,
  ⟨L_IC_2_5_1, L_IC_2_5_1.Spec, L_IC_2_5_1.decides⟩,
  ⟨L_IC_2_5_2, L_IC_2_5_2.Spec, L_IC_2_5_2.decides⟩,
  ⟨L_IC_2_5_3, L_IC_2_5_3.Spec, L_IC_2_5_3.decides⟩,
  ⟨L_IC_2_5_4, L_IC_2_5_4.Spec, L_IC_2_5_4.decides⟩,
  ⟨L_IC_2_6, L_IC_2_6.Spec, L_IC_2_6.decides⟩,
  ⟨L_IC_3_3_2, L_IC_3_3_2.Spec, L_IC_3_3_2.decides⟩,
  ⟨L_IC_3_3_3, L_IC_3_3_3.Spec, L_IC_3_3_3.decides⟩,
  ⟨L_IC_5_2_1_a, L_IC_5_2_1_a.Spec, L_IC_5_2_1_a.decides⟩,
  ⟨L_IC_5_2_1_b, L_IC_5_2_1_b.Spec, L_IC_5_2_1_b.decides⟩,
  ⟨L_IC_5_2_1_c, L_IC_5_2_1_c.Spec, L_IC_5_2_1_c.decides⟩,
  ⟨L_IC_5_3_1_b, L_IC_5_3_1_b.Spec, L_IC_5_3_1_b.decides⟩,
  ⟨L_IC_5_3_2, L_IC_5_3_2.Spec, L_IC_5_3_2.decides⟩,
  ⟨L_IC_5_3_4, L_IC_5_3_4.Spec, L_IC_5_3_4.decides⟩,
  ⟨L_IC_5_3_5, L_IC_5_3_5.Spec, L_IC_5_3_5.decides⟩,
  ⟨L_IC_5_4_4_a, L_IC_5_4_4_a.Spec, L_IC_5_4_4_a.decides⟩,
  ⟨L_IC_5_4_4_b, L_IC_5_4_4_b.Spec, L_IC_5_4_4_b.decides⟩,
  ⟨L_IC_5_4_4_c, L_IC_5_4_4_c.Spec, L_IC_5_4_4_c.decides⟩,
  ⟨L_IC_5_4_5, L_IC_5_4_5.Spec, L_IC_5_4_5.decides⟩,
  ⟨L_IC_5_4_6, L_IC_5_4_6.Spec, L_IC_5_4_6.decides⟩,
  ⟨L_IC_5_4_7, L_IC_5_4_7.Spec, L_IC_5_4_7.decides⟩,
  ⟨L_IC_5_4_8, L_IC_5_4_8.Spec, L_IC_5_4_8.decides⟩,
  ⟨L_IC_6_1, L_IC_6_1.Spec, L_IC_6_1.decides⟩,
  ⟨L_IC_6_1_2_b, L_IC_6_1_2_b.Spec, L_IC_6_1_2_b.decides⟩,
  ⟨L_IC_6_1_2_c, L_IC_6_1_2_c.Spec, L_IC_6_1_2_c.decides⟩,
  ⟨L_IC_7_2_4, L_IC_7_2_4.Spec, L_IC_7_2_4.decides⟩,
  ⟨L_IC_7_3_2, L_IC_7_3_2.Spec, L_IC_7_3_2.decides⟩,
  ⟨L_IC_7_4, L_IC_7_4.Spec, L_IC_7_4.decides⟩,
  ⟨L_IC_7_5_1, L_IC_7_5_1.Spec, L_IC_7_5_1.decides⟩,
  ⟨L_T_5_4_1, L_T_5_4_1.Spec, L_T_5_4_1.decides⟩,
  ⟨L_T_5_5_1, L_T_5_5_1.Spec, L_T_5_5_1.decides⟩,
  ⟨L_T_5_6_2_a, L_T_5_6_2_a.Spec, L_T_5_6_2_a.decides⟩,
  ⟨L_T_5_6_2_c, L_T_5_6_2_c.Spec, L_T_5_6_2_c.decides⟩,
  ⟨L_T_5_2_5, L_T_5_2_5.Spec, L_T_5_2_5.decides⟩,
  ⟨L_T_5_2_7_a, L_T_5_2_7_a.Spec, L_T_5_2_7_a.decides⟩,
  ⟨L_T_5_2_10_c, L_T_5_2_10_c.Spec, L_T_5_2_10_c.decides⟩,
  ⟨L_IC_8_1, L_IC_8_1.Spec, L_IC_8_1.decides⟩,
  ⟨L_IC_8_3_1, L_IC_8_3_1.Spec, L_IC_8_3_1.decides⟩,
  ⟨L_IC_9_1_3, L_IC_9_1_3.Spec, L_IC_9_1_3.decides⟩,
  ⟨L_IC_9_4_2, L_IC_9_4_2.Spec, L_IC_9_4_2.decides⟩,
  ⟨L_T_9_2_2, L_T_9_2_2.Spec, L_T_9_2_2.decides⟩,
  ⟨L_T_9_2_3, L_T_9_2_3.Spec, L_T_9_2_3.decides⟩,
  ⟨L_T_9_2_4, L_T_9_2_4.Spec, L_T_9_2_4.decides⟩,
  ⟨L_T_9_2_5, L_T_9_2_5.Spec, L_T_9_2_5.decides⟩,
  ⟨L_T_9_2_6, L_T_9_2_6.Spec, L_T_9_2_6.decides⟩,
  ⟨L_T_9_3_1_d, L_T_9_3_1_d.Spec, L_T_9_3_1_d.decides⟩,
  ⟨L_T_9_3_2_a, L_T_9_3_2_a.Spec, L_T_9_3_2_a.decides⟩,
  ⟨L_T_9_3_2_b, L_T_9_3_2_b.Spec, L_T_9_3_2_b.decides⟩,
  ⟨L_T_9_3_2_c, L_T_9_3_2_c.Spec, L_T_9_3_2_c.decides⟩,
  ⟨L_T_9_3_2_d, L_T_9_3_2_d.Spec, L_T_9_3_2_d.decides⟩,
  ⟨L_T_9_3_2_e, L_T_9_3_2_e.Spec, L_T_9_3_2_e.decides⟩,
  ⟨L_T_9_4_2, L_T_9_4_2.Spec, L_T_9_4_2.decides⟩,
  ⟨L_T_9_4_3_a, L_T_9_4_3_a.Spec, L_T_9_4_3_a.decides⟩,
  ⟨L_T_1_8_3_a, L_T_1_8_3_a.Spec, L_T_1_8_3_a.decides⟩,
  ⟨L_T_1_8_4_a, L_T_1_8_4_a.Spec, L_T_1_8_4_a.decides⟩,
  ⟨L_T_1_8_4_b, L_T_1_8_4_b.Spec, L_T_1_8_4_b.decides⟩,
  ⟨L_T_1_8_6_b, L_T_1_8_6_b.Spec, L_T_1_8_6_b.decides⟩,
  ⟨L_T_1_8_6_c, L_T_1_8_6_c.Spec, L_T_1_8_6_c.decides⟩,
  ⟨L_F_8_2_3, L_F_8_2_3.Spec, L_F_8_2_3.decides⟩,
  ⟨L_F_8_4_3_a, L_F_8_4_3_a.Spec, L_F_8_4_3_a.decides⟩,
  ⟨L_F_8_5_2, L_F_8_5_2.Spec, L_F_8_5_2.decides⟩,
  ⟨L_F_8_5_3_a, L_F_8_5_3_a.Spec, L_F_8_5_3_a.decides⟩,
  ⟨L_F_8_5_3_b, L_F_8_5_3_b.Spec, L_F_8_5_3_b.decides⟩,
  ⟨L_F_8_5_3_c, L_F_8_5_3_c.Spec, L_F_8_5_3_c.decides⟩,
  ⟨L_F_8_5_3_d, L_F_8_5_3_d.Spec, L_F_8_5_3_d.decides⟩,
  ⟨L_F_8_7_1, L_F_8_7_1.Spec, L_F_8_7_1.decides⟩,
  ⟨L_F_5_3_1, L_F_5_3_1.Spec, L_F_5_3_1.decides⟩,
  ⟨L_F_5_3_3, L_F_5_3_3.Spec, L_F_5_3_3.decides⟩,
  ⟨L_F_5_5_1, L_F_5_5_1.Spec, L_F_5_5_1.decides⟩,
  ⟨L_F_5_5_2, L_F_5_5_2.Spec, L_F_5_5_2.decides⟩,
  ⟨L_F_5_11_2, L_F_5_11_2.Spec, L_F_5_11_2.decides⟩,
  ⟨L_F_5_11_4, L_F_5_11_4.Spec, L_F_5_11_4.decides⟩,
  ⟨L_F_5_11_5, L_F_5_11_5.Spec, L_F_5_11_5.decides⟩,
  ⟨L_F_5_11_6, L_F_5_11_6.Spec, L_F_5_11_6.decides⟩,
  ⟨L_VE_1_1_1_a, L_VE_1_1_1_a.Spec, L_VE_1_1_1_a.decides⟩,
  ⟨L_VE_1_1_1_b, L_VE_1_1_1_b.Spec, L_VE_1_1_1_b.decides⟩,
  ⟨L_VE_1_1_1_c, L_VE_1_1_1_c.Spec, L_VE_1_1_1_c.decides⟩,
  ⟨L_VE_1_1_1_d, L_VE_1_1_1_d.Spec, L_VE_1_1_1_d.decides⟩,
  ⟨L_VE_1_1_1_e, L_VE_1_1_1_e.Spec, L_VE_1_1_1_e.decides⟩,
  ⟨L_VE_1_1_1_f, L_VE_1_1_1_f.Spec, L_VE_1_1_1_f.decides⟩,
  ⟨L_VE_1_1_1_g, L_VE_1_1_1_g.Spec, L_VE_1_1_1_g.decides⟩,
  ⟨L_VE_1_1_1_h, L_VE_1_1_1_h.Spec, L_VE_1_1_1_h.decides⟩,
  ⟨L_VE_1_1_2, L_VE_1_1_2.Spec, L_VE_1_1_2.decides⟩,
  ⟨L_VE_1_2_a, L_VE_1_2_a.Spec, L_VE_1_2_a.decides⟩,
  ⟨L_VE_1_2_b, L_VE_1_2_b.Spec, L_VE_1_2_b.decides⟩,
  ⟨L_VE_1_2_c, L_VE_1_2_c.Spec, L_VE_1_2_c.decides⟩,
  ⟨L_VE_1_3, L_VE_1_3.Spec, L_VE_1_3.decides⟩,
  ⟨L_VE_1_4, L_VE_1_4.Spec, L_VE_1_4.decides⟩,
  ⟨L_VE_1_5_1, L_VE_1_5_1.Spec, L_VE_1_5_1.decides⟩,
  ⟨L_VE_2_1_1, L_VE_2_1_1.Spec, L_VE_2_1_1.decides⟩,
  ⟨L_VE_2_1_2_a, L_VE_2_1_2_a.Spec, L_VE_2_1_2_a.decides⟩,
  ⟨L_VE_2_1_2_b, L_VE_2_1_2_b.Spec, L_VE_2_1_2_b.decides⟩,
  ⟨L_VE_2_1_2_c, L_VE_2_1_2_c.Spec, L_VE_2_1_2_c.decides⟩,
  ⟨L_VE_2_2_a, L_VE_2_2_a.Spec, L_VE_2_2_a.decides⟩,
  ⟨L_VE_2_2_b, L_VE_2_2_b.Spec, L_VE_2_2_b.decides⟩,
  ⟨L_VE_2_3_1, L_VE_2_3_1.Spec, L_VE_2_3_1.decides⟩,
  ⟨L_VE_2_3_2, L_VE_2_3_2.Spec, L_VE_2_3_2.decides⟩,
  ⟨L_VE_2_3_3_a, L_VE_2_3_3_a.Spec, L_VE_2_3_3_a.decides⟩,
  ⟨L_VE_2_3_3_b, L_VE_2_3_3_b.Spec, L_VE_2_3_3_b.decides⟩,
  ⟨L_VE_2_3_3_c, L_VE_2_3_3_c.Spec, L_VE_2_3_3_c.decides⟩,
  ⟨L_VE_2_3_3_d, L_VE_2_3_3_d.Spec, L_VE_2_3_3_d.decides⟩,
  ⟨L_VE_2_5_1, L_VE_2_5_1.Spec, L_VE_2_5_1.decides⟩,
  ⟨L_VE_2_5_2, L_VE_2_5_2.Spec, L_VE_2_5_2.decides⟩,
  ⟨L_VE_2_5_3, L_VE_2_5_3.Spec, L_VE_2_5_3.decides⟩,
  ⟨L_VE_2_5_4, L_VE_2_5_4.Spec, L_VE_2_5_4.decides⟩,
  ⟨L_VE_2_5_5, L_VE_2_5_5.Spec, L_VE_2_5_5.decides⟩,
  ⟨L_T_2_9, L_T_2_9.Spec, L_T_2_9.decides⟩,
  ⟨L_VE_3_1_1, L_VE_3_1_1.Spec, L_VE_3_1_1.decides⟩,
  ⟨L_VE_3_1_3, L_VE_3_1_3.Spec, L_VE_3_1_3.decides⟩,
  ⟨L_VE_3_2_1, L_VE_3_2_1.Spec, L_VE_3_2_1.decides⟩,
  ⟨L_VE_3_2_2, L_VE_3_2_2.Spec, L_VE_3_2_2.decides⟩,
  ⟨L_VE_3_3_1, L_VE_3_3_1.Spec, L_VE_3_3_1.decides⟩,
  ⟨L_VE_3_3_3, L_VE_3_3_3.Spec, L_VE_3_3_3.decides⟩,
  ⟨L_VE_3_3_4, L_VE_3_3_4.Spec, L_VE_3_3_4.decides⟩,
  ⟨L_VE_3_3_5, L_VE_3_3_5.Spec, L_VE_3_3_5.decides⟩,
  ⟨L_VE_3_3_6, L_VE_3_3_6.Spec, L_VE_3_3_6.decides⟩,
  ⟨L_VE_3_3_7_a, L_VE_3_3_7_a.Spec, L_VE_3_3_7_a.decides⟩,
  ⟨L_VE_3_3_7_b, L_VE_3_3_7_b.Spec, L_VE_3_3_7_b.decides⟩,
  ⟨L_T_1_8_2, L_T_1_8_2.Spec, L_T_1_8_2.decides⟩,
  ⟨L_V_1_3_1, L_V_1_3_1.Spec, L_V_1_3_1.decides⟩,
  ⟨L_V_1_4_3, L_V_1_4_3.Spec, L_V_1_4_3.decides⟩,
  ⟨L_IN_11_2_2, L_IN_11_2_2.Spec, L_IN_11_2_2.decides⟩,
  ⟨L_F_8_2_2_a, L_F_8_2_2_a.Spec, L_F_8_2_2_a.decides⟩,
  ⟨L_F_9_2, L_F_9_2.Spec, L_F_9_2.decides⟩,
  ⟨L_V_2_2_a, L_V_2_2_a.Spec, L_V_2_2_a.decides⟩,
  ⟨L_V_2_2_b, L_V_2_2_b.Spec, L_V_2_2_b.decides⟩,
  ⟨L_V_2_2_c, L_V_2_2_c.Spec, L_V_2_2_c.decides⟩
]

set_option maxRecDepth 4000 in
/-- The checks `systems-check` runs are exactly these proved ones, in order. -/
theorem systems_checks_verified : systemsVerified.map (·.entry) = systemsChecks := rfl

/-! ## Design details: one proof (`Cond.decides`) for every rule written as a condition -/

def DetailRule.verified (r : DetailRule) : VerifiedRule :=
  ⟨r.entry, fun d => r.cond.Holds ⟨d, []⟩, fun d => r.cond.decides ⟨d, []⟩⟩

def detailVerified : List VerifiedRule := detailRules.map (·.verified) ++ [
  ⟨Detail.V_2_1_2, Detail.V_2_1_2.Spec, Detail.V_2_1_2.decides⟩,
  ⟨Detail.T_1_3_1, Detail.T_1_3_1.Spec, Detail.T_1_3_1.decides⟩
]

/-- The checks `details-check` runs are exactly these proved ones, in order. -/
theorem detail_checks_verified : detailVerified.map (·.entry) = detailChecks := by
  simp [detailVerified, detailChecks, geometryDetailChecks, DetailRule.verified, Function.comp_def]

/-! ## Results under the input assumptions

`fsae-check` reports a rule as "under A-FRONT-PLANE" or "under
A-LATERAL-PLANE" (or A-LEVEL-TUBE) when its verdict on
`idealise d` differs from its verdict on `d`, the design as exported. What
such a pass or fail means: -/

/-- A pass under the input assumptions: the rule's statement holds for a design
reached from the exported one by A-FRONT-PLANE, A-LEVEL-TUBE and A-LATERAL-PLANE, each step
moving points by at most 10⁻⁹ mm and changing nothing else (`idealise_close`). -/
theorem VerifiedRule.sound_idealised (r : VerifiedRule) (d : Design)
    (h : r.entry.decide (idealise d) = .yes) :
    IdealiseClose bendPlaneTol d (idealise d) ∧ r.Spec (idealise d) :=
  ⟨idealise_close d, r.sound _ h⟩

/-- A fail under the input assumptions: the rule's statement is false for that design. -/
theorem VerifiedRule.refute_idealised (r : VerifiedRule) (d : Design)
    (h : r.entry.decide (idealise d) = .no) :
    IdealiseClose bendPlaneTol d (idealise d) ∧ ¬ r.Spec (idealise d) :=
  ⟨idealise_close d, r.refute _ h⟩

end Fsae
