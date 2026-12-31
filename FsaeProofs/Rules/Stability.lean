import Fsae.Rules.Stability
import FsaeProofs.Rules.Tilt
import FsaeProofs.Rules.SightLines
import FsaeProofs.Rules.GroundContact

/-!
# Tilt test, plate outline, tank protection: statements and proofs

What it means that the car stands at a tilt, and why the checker's yes and no are right about it, is in `FsaeProofs/Rules/Tilt.lean`.
-/

namespace Fsae

/-- With the driver and full fuel, tilted either way, the car stands at every tilt from 0 to 60°. -/
def TiltSpec (d : Design) : Prop := MassReady d ∧ ∀ left ∈ [true, false], Given (tiltCar d left) fun C =>
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 3 → Tilt.StandsAt C θ

theorem tilt_decides (id : String) (d : Design) : Decides ((tiltEntry id).decide d) (TiltSpec d) := by
  show Decides (propTri (TiltOk d) (TiltRolls d)) _
  unfold propTri
  split
  · rename_i h
    refine ⟨fun _ => ⟨h.1, fun left hl => ?_⟩, fun e => nomatch e⟩
    obtain ⟨C, hC, ok⟩ := h.2 left hl
    exact ⟨C, hC, fun θ h0 h1 => Tilt.stands_sound ok h0 h1⟩
  · split
    · rename_i h
      refine ⟨(fun e => nomatch e), fun _ hp => ?_⟩
      obtain ⟨-, left, hl, no⟩ := h
      obtain ⟨C', hC', hs⟩ := hp.2 left hl
      rcases no with ⟨C, hC, no⟩ | ⟨no, -⟩
      swap
      · rw [no] at hC'; cases hC'
      rw [hC] at hC'
      cases hC'
      exact Tilt.rolls_sound no (hs _ (by positivity) le_rfl)
    · exact Decides.unknown _

def L_V_1_3_1.Spec : Design → Prop := TiltSpec
theorem L_V_1_3_1.decides (d : Design) : Decides (L_V_1_3_1.decide d) (L_V_1_3_1.Spec d) := tilt_decides _ d
def L_IN_11_2_2.Spec : Design → Prop := TiltSpec
theorem L_IN_11_2_2.decides (d : Design) : Decides (L_IN_11_2_2.decide d) (L_IN_11_2_2.Spec d) := tilt_decides _ d

/-- A welded plate whose box holds, in front view, both ends of every straight Front Bulkhead tube. -/
def L_F_8_2_2_a.Spec : Design → Prop := fun d => WeldedPlate d ∧ ∃ p ∈ partsWith d .antiIntrusionPlate, PlateCovers d p
theorem L_F_8_2_2_a.decides (d : Design) : Decides (L_F_8_2_2_a.decide d) (L_F_8_2_2_a.Spec d) := sys_decides d

def L_F_9_2.Spec : Design → Prop := fun d => fuelOf d .tank ≠ [] ∧ ∀ p ∈ fuelOf d .tank, SideShielded d p ∧ RearShielded d p
theorem L_F_9_2.decides (d : Design) : Decides (L_F_9_2.decide d) (L_F_9_2.Spec d) := sys_decides d

def L_V_2_2_a.Spec (_ : Design) : Prop := True
theorem L_V_2_2_a.decides (d : Design) : Decides (L_V_2_2_a.decide d) (L_V_2_2_a.Spec d) := Decides.unknown _
def L_V_2_2_b.Spec (_ : Design) : Prop := True
theorem L_V_2_2_b.decides (d : Design) : Decides (L_V_2_2_b.decide d) (L_V_2_2_b.Spec d) := Decides.unknown _
def L_V_2_2_c.Spec (_ : Design) : Prop := True
theorem L_V_2_2_c.decides (d : Design) : Decides (L_V_2_2_c.decide d) (L_V_2_2_c.Spec d) := Decides.unknown _

end Fsae
