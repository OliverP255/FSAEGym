import Fsae.Rules.Stability
import FsaeProofs.Rules.SightLines

/-!
# Tilt test, plate outline, tank protection: statements and proofs

`StandsP` states the tilt test with real numbers: `√3` for `tan 60°`, and the CG turned about the downhill contact line by the
angle whose sine is `s`, so its cosine is `√(1 - s²)`. The checker works with rational bounds; `lean_sound` shows they suffice.
-/

namespace Fsae

/-- The resultant stays inside the downhill contact line at 60°. -/
def StandsP (m h : ℝ) : Prop := √3 * h < m

/-- The same after the body has rolled about that line by the angle with sine `s`. -/
def LeansP (m h s : ℝ) : Prop := StandsP (m * √(1 - s ^ 2) - h * s) (h * √(1 - s ^ 2) + m * s)

theorem inside_iff {m h : ℚ} (h0 : 0 ≤ h) : Inside m h ↔ StandsP m h := by
  have h0' : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h0
  have r0 : (0 : ℝ) ≤ √3 * h := mul_nonneg (Real.sqrt_nonneg _) h0'
  have rs : (√3 * (h : ℝ)) ^ 2 = 3 * (h : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  unfold Inside StandsP
  constructor
  · rintro ⟨a, b⟩
    have a' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast a
    have b' : 3 * (h : ℝ) ^ 2 < (m : ℝ) ^ 2 := by exact_mod_cast b
    exact lt_of_pow_lt_pow_left₀ 2 a'.le (by rw [rs]; exact b')
  · intro a
    have m0 : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt r0 a
    have b : (√3 * (h : ℝ)) ^ 2 < (m : ℝ) ^ 2 := pow_lt_pow_left₀ a r0 (by norm_num)
    rw [rs] at b
    exact ⟨by exact_mod_cast m0, by exact_mod_cast b⟩

theorem lean_sound {t : TiltCase} {s : ℚ} (hh : 0 ≤ t.h) (hm : 0 < t.m) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (h : Inside (leanM t s) (leanH t s)) : LeansP t.m t.h s := by
  have hh' : (0 : ℝ) ≤ (t.h : ℝ) := by exact_mod_cast hh
  have hm' : (0 : ℝ) < (t.m : ℝ) := by exact_mod_cast hm
  have s0' : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast s0
  have s1' : (s : ℝ) ≤ 1 := by exact_mod_cast s1
  have hH : 0 ≤ leanH t s := by unfold leanH; positivity
  have a := (inside_iff hH).mp h
  unfold StandsP leanM leanH at a
  push_cast at a
  unfold LeansP StandsP
  have u0 : (0 : ℝ) ≤ 1 - (s : ℝ) ^ 2 := by nlinarith
  have u1 : (1 : ℝ) - (s : ℝ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s : ℝ)]
  have c1 : √(1 - (s : ℝ) ^ 2) ≤ 1 := Real.sqrt_le_one.mpr u1
  have c0 : 1 - (s : ℝ) ^ 2 ≤ √(1 - (s : ℝ) ^ 2) := by
    have e := Real.sq_sqrt u0
    nlinarith [Real.sqrt_nonneg (1 - (s : ℝ) ^ 2)]
  have e1 : (t.h : ℝ) * √(1 - (s : ℝ) ^ 2) + t.m * s ≤ t.h + t.m * s := by nlinarith
  have e2 : (t.m : ℝ) * (1 - (s : ℝ) ^ 2) - t.h * s ≤ t.m * √(1 - (s : ℝ) ^ 2) - t.h * s := by nlinarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left e1 (Real.sqrt_nonneg _)) (lt_of_lt_of_le a e2)

theorem tiltCase_height {d : Design} {left : Bool} {t : TiltCase} (h : tiltCase d left = some t) : 0 ≤ t.h := by
  simp only [tiltCase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨a, -, b, -, u, -, v, -, hc, e⟩ := h
  subst e
  exact hc.2.2.2.1

/-- With the driver and full fuel, tilted either way, the car stands as a rigid body and with the uphill wheels at full droop. -/
def TiltSpec (d : Design) : Prop := MassReady d ∧ ∀ left ∈ [true, false], Given (tiltCase d left) fun t =>
  StandsP t.m t.h ∧ Given t.lean fun s => LeansP t.m t.h s

theorem tilt_decides (id : String) (d : Design) : Decides ((tiltEntry id).decide d) (TiltSpec d) := by
  show Decides (propTri (TiltOk d) (TiltRolls d)) _
  unfold propTri
  split
  · rename_i h
    refine ⟨fun _ => ⟨h.1, fun left hl => ?_⟩, fun e => nomatch e⟩
    obtain ⟨t, ht, hr, s, hs, s0, s1, hi⟩ := h.2 left hl
    have hh := tiltCase_height ht
    exact ⟨t, ht, (inside_iff hh).mp hr, s, hs, lean_sound hh hr.1 s0 s1 hi⟩
  · split
    · rename_i h
      refine ⟨(fun e => nomatch e), fun _ hp => ?_⟩
      obtain ⟨-, left, hl, t, ht, hn⟩ := h
      obtain ⟨t', ht', hs, -⟩ := hp.2 left hl
      rw [ht] at ht'
      cases ht'
      exact hn ((inside_iff (tiltCase_height ht)).mpr hs)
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
