import Fsae.Rules.Stability
import FsaeProofs.Rules.SightLines
import FsaeProofs.Rules.GroundContact

/-!
# Tilt test, plate outline, tank protection: statements and proofs

The tilt test is stated with real numbers and the true sine and cosine of every tilt `θ` from 0 to 60°. In a pose the body has
turned about the downhill contact line by the angle whose sine is `s`, risen by `r` (sunk, if negative), and moved towards that
line by `e`. The moment of the weight about the line, per unit of weight, is `cos θ * m' - sin θ * h'` for the CG at `m'` across
from the line and `h'` above the ground: while it is positive the uphill tyres still carry load.

* `BoundsOk_sound`: two corner poses, checked with rationals, cover every pose within the bounds and every tilt.
* `no_balance`: when the rigid car is over the line at 60°, no roll, rise or sideways tyre movement balances it.
-/

namespace Fsae

/-- The resultant stays inside the downhill contact line at 60°. -/
def StandsP (m h : ℝ) : Prop := √3 * h < m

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

/-- The CG's distance from the downhill contact line, and its height, in the pose `(s, r, e)`. -/
noncomputable def poseM (m h s e : ℝ) : ℝ := m * √(1 - s ^ 2) - h * s - e
noncomputable def poseH (m h s r : ℝ) : ℝ := h * √(1 - s ^ 2) + m * s + r

/-- The poses the car can have as its uphill tyres come off the ground: the downhill side has risen by up to `rise`, or sunk by
some `d` up to `sink`, which leans the body by up to `d / track` more and takes at least the part `sprung` of the mass down. -/
def Pose (b : TiltBounds) (s r e : ℝ) : Prop :=
  0 ≤ s ∧ 0 ≤ e ∧ e ≤ b.shift ∧
    ((s ≤ b.lean ∧ 0 ≤ r ∧ r ≤ b.rise) ∨
      ∃ d : ℝ, 0 ≤ d ∧ d ≤ b.sink ∧ s ≤ b.lean + d / b.track ∧ r ≤ -(b.sprung * d))

/-- In every pose, at every tilt from 0 to 60°, the weight turns the car back onto its uphill tyres. -/
def StandsInAll (m h : ℝ) (b : TiltBounds) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 3 → ∀ s r e : ℝ, Pose b s r e → Real.sin θ * poseH m h s r < Real.cos θ * poseM m h s e

theorem sin_le_tan60 {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3) :
    0 ≤ Real.sin θ ∧ 0 < Real.cos θ ∧ Real.sin θ ≤ √3 * Real.cos θ := by
  have hp := Real.pi_pos
  have c : 1 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  have s : Real.sin θ ≤ √3 / 2 := by
    rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith), by linarith, by nlinarith [Real.sqrt_nonneg 3]⟩

/-- Standing at a tilt of 0 and of 60° gives standing between. -/
theorem stands_between {θ m h : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3) (a : 0 < m) (b : √3 * h < m) :
    Real.sin θ * h < Real.cos θ * m := by
  obtain ⟨s0, c0, sc⟩ := sin_le_tan60 h0 h1
  rcases le_total h 0 with hh | hh
  · nlinarith [mul_pos c0 a, mul_nonneg s0 (neg_nonneg.mpr hh)]
  · calc Real.sin θ * h ≤ √3 * Real.cos θ * h := mul_le_mul_of_nonneg_right sc hh
      _ = Real.cos θ * (√3 * h) := by ring
      _ < Real.cos θ * m := mul_lt_mul_of_pos_left b c0

/-- Rational bounds of the pose with sine `s`: `1 - s² ≤ √(1 - s²) ≤ 1`. -/
theorem pose_bounds {m h s : ℝ} (r e : ℝ) (hm : 0 < m) (hh : 0 ≤ h) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    m * (1 - s ^ 2) - h * s - e ≤ poseM m h s e ∧ poseH m h s r ≤ h + m * s + r := by
  have u0 : (0 : ℝ) ≤ 1 - s ^ 2 := by nlinarith
  have u1 : (1 : ℝ) - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
  have c1 : √(1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.mpr u1
  have c0 : 1 - s ^ 2 ≤ √(1 - s ^ 2) := by
    have e := Real.sq_sqrt u0
    nlinarith [Real.sqrt_nonneg (1 - s ^ 2)]
  unfold poseM poseH
  constructor <;> nlinarith

/-- `K` times the height taken from the distance, for `K` 0 or √3: positive at a corner the checker accepts. -/
theorem corner {t : TiltCase} {e s r : ℚ} (c : CornerOk t e s r) :
    ∀ K : ℝ, K = 0 ∨ K = √3 →
      0 < t.m * (1 - (s : ℝ) ^ 2) - t.h * s - e - K * (t.h + t.m * s + r) := by
  obtain ⟨c0, c1⟩ := c
  have a0 : (0 : ℝ) < t.m * (1 - (s : ℝ) ^ 2) - t.h * s - e := by
    have : ((0 : ℚ) : ℝ) < (leanM t e s : ℝ) := by exact_mod_cast c0
    simpa [leanM] using this
  rintro K (rfl | rfl)
  · simpa using a0
  · by_cases hn : leanH t s r ≤ 0
    · have : (leanH t s r : ℝ) ≤ ((0 : ℚ) : ℝ) := by exact_mod_cast hn
      have h' : (t.h : ℝ) + t.m * s + r ≤ 0 := by simpa [leanH] using this
      nlinarith [Real.sqrt_nonneg 3, mul_nonneg (Real.sqrt_nonneg 3) (neg_nonneg.mpr h')]
    · have q := (inside_iff (le_of_not_ge hn)).mp (c1.resolve_left hn)
      unfold StandsP leanM leanH at q
      push_cast at q
      linarith

/-- The two corner poses are the worst of all. In the sink `d` the bound is concave, so its least value is at an end. -/
theorem BoundsOk_sound {t : TiltCase} {b : TiltBounds} (hh : 0 ≤ t.h) (hm : 0 < t.m) (ok : BoundsOk t b) :
    StandsInAll t.m t.h b := by
  obtain ⟨l0, r0, k0, t0, p0, -, l1, cr, ck⟩ := ok
  have hh' : (0 : ℝ) ≤ (t.h : ℝ) := by exact_mod_cast hh
  have hm' : (0 : ℝ) < (t.m : ℝ) := by exact_mod_cast hm
  have l0' : (0 : ℝ) ≤ (b.lean : ℝ) := by exact_mod_cast l0
  have r0' : (0 : ℝ) ≤ (b.rise : ℝ) := by exact_mod_cast r0
  have k0' : (0 : ℝ) ≤ (b.sink : ℝ) := by exact_mod_cast k0
  have t0' : (0 : ℝ) < (b.track : ℝ) := by exact_mod_cast t0
  have p0' : (0 : ℝ) ≤ (b.sprung : ℝ) := by exact_mod_cast p0
  have l1' : (b.lean : ℝ) + b.sink / b.track ≤ 1 := by exact_mod_cast l1
  have CR := corner cr
  have CK := corner ck
  push_cast at CK
  -- a pose is no worse than its greatest lean, shift and height
  have mono : ∀ K s s' r r' e : ℝ, 0 ≤ K → 0 ≤ s → s ≤ s' → r ≤ r' → e ≤ b.shift →
      t.m * (1 - s' ^ 2) - t.h * s' - b.shift - K * (t.h + t.m * s' + r') ≤
        t.m * (1 - s ^ 2) - t.h * s - e - K * (t.h + t.m * s + r) := by
    intro K s s' r r' e hK hs hs' hr he
    have a1 : s ^ 2 ≤ s' ^ 2 := by nlinarith
    have a2 := mul_le_mul_of_nonneg_left a1 hm'.le
    have a3 := mul_le_mul_of_nonneg_left hs' hh'
    have a4 : K * (t.h + t.m * s + r) ≤ K * (t.h + t.m * s' + r') :=
      mul_le_mul_of_nonneg_left (by nlinarith) hK
    nlinarith
  rintro θ h0 h1 s r e ⟨s0, -, he, hp⟩
  have key : s ≤ 1 ∧ ∀ K : ℝ, K = 0 ∨ K = √3 →
      0 < t.m * (1 - s ^ 2) - t.h * s - e - K * (t.h + t.m * s + r) := by
    rcases hp with ⟨hs, -, hr⟩ | ⟨d, d0, d1, hs, hr⟩
    · have q : (0 : ℝ) ≤ b.sink / b.track := by positivity
      refine ⟨by linarith, fun K hK => ?_⟩
      have K0 : 0 ≤ K := by rcases hK with rfl | rfl <;> positivity
      exact lt_of_lt_of_le (CR K hK) (mono K s b.lean r b.rise e K0 s0 hs hr he)
    · have q : d / b.track ≤ b.sink / b.track := div_le_div_of_nonneg_right d1 t0'.le
      refine ⟨by linarith, fun K hK => ?_⟩
      have K0 : 0 ≤ K := by rcases hK with rfl | rfl <;> positivity
      refine lt_of_lt_of_le ?_ (mono K s (b.lean + d / b.track) r (-(b.sprung * d)) e K0 s0 hs hr he)
      rcases eq_or_lt_of_le k0' with k | k
      · have d00 : d = 0 := le_antisymm (by linarith) d0
        have := lt_of_lt_of_le (CR K hK) (mono K b.lean b.lean 0 b.rise b.shift K0 l0' le_rfl r0' le_rfl)
        subst d00
        simpa using this
      · -- `d = x * sink`: at least the mean of the two ends, weighted by `x`
        obtain ⟨x, x0, x1, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ d = x * b.sink :=
          ⟨d / b.sink, by positivity, (div_le_one k).mpr d1, by field_simp⟩
        have A := lt_of_lt_of_le (CR K hK) (mono K b.lean b.lean 0 b.rise b.shift K0 l0' le_rfl r0' le_rfl)
        have B := CK K hK
        set L : ℝ := (b.lean : ℝ) with hL
        set g : ℝ := (b.sink : ℝ) / b.track with hg
        have hd : d / b.track = x * g := by rw [hx, hg]; ring
        rw [hd, hx]
        have e1 : t.m * (1 - (L + x * g) ^ 2) - t.h * (L + x * g) - b.shift - K * (t.h + t.m * (L + x * g) + -(b.sprung * (x * b.sink)))
            = (1 - x) * (t.m * (1 - L ^ 2) - t.h * L - b.shift - K * (t.h + t.m * L + 0))
              + x * (t.m * (1 - (L + g) ^ 2) - t.h * (L + g) - b.shift - K * (t.h + t.m * (L + g) + -(b.sprung * b.sink)))
              + t.m * (x * (1 - x) * g ^ 2) := by ring
        rw [e1]
        have z1 : 0 ≤ t.m * (x * (1 - x) * g ^ 2) :=
          mul_nonneg hm'.le (mul_nonneg (mul_nonneg x0 (by linarith)) (sq_nonneg g))
        rcases eq_or_lt_of_le x0 with x00 | x00
        · subst x00; simp at z1 ⊢; linarith
        · have z2 := mul_pos x00 B
          have z3 := mul_nonneg (sub_nonneg.mpr x1) A.le
          linarith
  obtain ⟨s1, F⟩ := key
  obtain ⟨p1, p2⟩ := pose_bounds r e hm' hh' s0 s1
  have F0 := F 0 (Or.inl rfl)
  have F3 := F √3 (Or.inr rfl)
  refine stands_between h0 h1 (by linarith) ?_
  have := mul_le_mul_of_nonneg_left p2 (Real.sqrt_nonneg 3)
  linarith

/-- When the resultant is on or past the line for the rigid car at 60°, it is so in every pose with any roll, any rise of the body
and any movement towards the line: no such pose leaves load on the uphill tyres, so the car rolls. -/
theorem no_balance {m h s r e : ℝ} (hh : 0 ≤ h) (hm : ¬StandsP m h) (m0 : 0 ≤ m) (s0 : 0 ≤ s) (r0 : 0 ≤ r) (e0 : 0 ≤ e) :
    Real.cos (Real.pi / 3) * poseM m h s e ≤ Real.sin (Real.pi / 3) * poseH m h s r := by
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold StandsP at hm
  unfold poseM poseH
  have q := Real.sqrt_nonneg (3 : ℝ)
  have a := mul_le_mul_of_nonneg_right (not_lt.mp hm) (Real.sqrt_nonneg (1 - s ^ 2))
  have b := mul_nonneg q (mul_nonneg m0 s0)
  have c := mul_nonneg q r0
  have d := mul_nonneg hh s0
  nlinarith

theorem tiltCase_height {d : Design} {left : Bool} {t : TiltCase} (h : tiltCase d left = some t) : 0 ≤ t.h := by
  simp only [tiltCase, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨a, -, b, -, u, -, v, -, hc, e⟩ := h
  subst e
  exact hc.2.2.2.1

/-- With the driver and full fuel, tilted either way, the car stands as a rigid body at 60°, and in every pose within its bounds
at every tilt up to 60°. -/
def TiltSpec (d : Design) : Prop := MassReady d ∧ ∀ left ∈ [true, false], Given (tiltCase d left) fun t =>
  StandsP t.m t.h ∧ Given t.bounds fun b => StandsInAll t.m t.h b

theorem tilt_decides (id : String) (d : Design) : Decides ((tiltEntry id).decide d) (TiltSpec d) := by
  show Decides (propTri (TiltOk d) (TiltRolls d)) _
  unfold propTri
  split
  · rename_i h
    refine ⟨fun _ => ⟨h.1, fun left hl => ?_⟩, fun e => nomatch e⟩
    obtain ⟨t, ht, hr, b, hb, ok⟩ := h.2 left hl
    have hh := tiltCase_height ht
    exact ⟨t, ht, (inside_iff hh).mp hr, b, hb, BoundsOk_sound hh hr.1 ok⟩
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
