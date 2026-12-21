import ChassisProofs.Real.Geometry
import ChassisProofs.Decides

/-!
# Geometry kit: the checker's rational computations are correct

* `decides_onPiece`, `decides_onMember`, `decides_onRole`: "a point lies on a
  tube" is decided exactly for straight segments and soundly (yes/no/unknown)
  for arcs.
* `holds_pairsSupI`, `holds_topI`, ...: the surface-extreme intervals contain
  the real extremes.
-/

namespace Chassis

open Interval

/-! ## Distance to a segment -/

noncomputable def clampR (t : ℝ) : ℝ := if t < 0 then 0 else if 1 < t then 1 else t

theorem cast_clamp01 (q : ℚ) : ((clamp01 q : ℚ) : ℝ) = clampR (q : ℝ) := by
  unfold clamp01 clampR
  by_cases h1 : q < 0
  · have : (q : ℝ) < 0 := by exact_mod_cast h1
    simp [h1, this]
  · have h1' : ¬ (q : ℝ) < 0 := by exact_mod_cast h1
    by_cases h2 : 1 < q
    · have : (1 : ℝ) < q := by exact_mod_cast h2
      simp [h1, h1', h2, this]
    · have h2' : ¬ (1 : ℝ) < q := by exact_mod_cast h2
      simp [h1, h1', h2, h2']

theorem clampR_mem (t : ℝ) : 0 ≤ clampR t ∧ clampR t ≤ 1 := by
  unfold clampR; split_ifs <;> constructor <;> linarith

/-- The clamped minimiser of a convex quadratic on [0, 1]. -/
theorem clamp_min {A B C t : ℝ} (hA : 0 < A) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    C - 2 * clampR (B / A) * B + clampR (B / A) ^ 2 * A ≤ C - 2 * t * B + t ^ 2 * A := by
  unfold clampR
  by_cases h1 : B / A < 0
  · simp only [h1, ite_true]
    have hB : B < 0 := by rwa [div_lt_iff₀ hA, zero_mul] at h1
    nlinarith
  · by_cases h2 : 1 < B / A
    · simp only [h1, h2, ite_true, ite_false]
      have hB : A < B := by rwa [lt_div_iff₀ hA, one_mul] at h2
      have h := mul_nonneg (sub_nonneg.mpr ht1) (by nlinarith : 0 ≤ 2 * B - A * (1 + t))
      nlinarith
    · simp only [h1, h2, ite_false]
      have key : C - 2 * t * B + t ^ 2 * A - (C - 2 * (B / A) * B + (B / A) ^ 2 * A) = (A * t - B) ^ 2 / A := by
        field_simp; ring
      have : 0 ≤ (A * t - B) ^ 2 / A := div_nonneg (sq_nonneg _) hA.le
      linarith

theorem normSq_sub_smul (W U : RV) (t : ℝ) :
    RV.normSq (W - RV.smul t U) = RV.normSq W - 2 * t * RV.dot W U + t ^ 2 * RV.normSq U := by
  simp [RV.normSq, RV.dot, RV.smul]; ring

/-- The rational squared distance is the minimum over the segment, attained at a point of it. -/
theorem lineDist2_spec (p a b : Vec3) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((lineDist2 p a b : ℚ) : ℝ) ≤ RV.normSq (p.toR - (a.toR + RV.smul t (b.toR - a.toR)))) ∧
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ((lineDist2 p a b : ℚ) : ℝ) = RV.normSq (p.toR - (a.toR + RV.smul t (b.toR - a.toR)))) := by
  set W := (p - a).toR
  set U := (b - a).toR
  have hW : p.toR - (a.toR + RV.smul 0 (b.toR - a.toR)) = W := by
    ext <;> simp [W, Vec3.toR, RV.smul]
  have hgen : ∀ t : ℝ, p.toR - (a.toR + RV.smul t (b.toR - a.toR)) = W - RV.smul t U := by
    intro t; ext <;> simp [W, U, Vec3.toR, RV.smul] <;> ring
  unfold lineDist2
  dsimp only
  by_cases hu : (b - a).normSq = 0
  · have hU : RV.normSq U = 0 := by rw [← Vec3.cast_normSq]; exact_mod_cast hu
    have hU0 : U = ⟨0, 0, 0⟩ := by
      have h := RV.normSq_eq U
      have hx : U.x = 0 := by nlinarith [sq_nonneg U.x, sq_nonneg U.y, sq_nonneg U.z]
      have hy : U.y = 0 := by nlinarith [sq_nonneg U.x, sq_nonneg U.y, sq_nonneg U.z]
      have hz : U.z = 0 := by nlinarith [sq_nonneg U.x, sq_nonneg U.y, sq_nonneg U.z]
      ext <;> simp [hx, hy, hz]
    have hconst : ∀ t : ℝ, W - RV.smul t U = W := by intro t; rw [hU0]; ext <;> simp [RV.smul]
    simp only [hu, ite_true]
    rw [Vec3.cast_normSq]
    refine ⟨fun t _ _ => by rw [hgen, hconst], ⟨0, le_refl 0, zero_le_one, by rw [hgen, hconst]⟩⟩
  · simp only [hu, ite_false]
    have hpos : 0 < RV.normSq U := by
      rcases (RV.normSq_nonneg U).lt_or_eq with h | h
      · exact h
      · exfalso; apply hu; rw [← Vec3.cast_normSq] at h; exact_mod_cast h.symm
    set tc := clamp01 (Vec3.dot (p - a) (b - a) / (b - a).normSq)
    have htc : (tc : ℝ) = clampR (RV.dot W U / RV.normSq U) := by
      simp only [tc, cast_clamp01]; push_cast [Vec3.cast_dot, Vec3.cast_normSq]; rfl
    have hval : ((Vec3.normSq ((p - a) - Vec3.smul tc (b - a)) : ℚ) : ℝ) = RV.normSq (W - RV.smul tc U) := by
      rw [Vec3.cast_normSq, Vec3.toR_sub, Vec3.toR_smul]
    rw [hval]
    constructor
    · intro t ht0 ht1
      rw [hgen, normSq_sub_smul, normSq_sub_smul, htc]
      exact clamp_min hpos ht0 ht1
    · refine ⟨tc, ?_, ?_, by rw [hgen]⟩
      · rw [htc]; exact (clampR_mem _).1
      · rw [htc]; exact (clampR_mem _).2

/-! ## Lying on a piece -/

theorem decides_onPiece (d : Design) (p : Vec3) (s : Segment) :
    Decides (onPieceTri d p s) (OnPiece d p.toR s) := by
  cases s with
  | line i j =>
    unfold onPieceTri OnPiece pieceSet
    apply Decides.ofBool
    simp only [decide_eq_true_eq]
    rw [show ((onTol : ℝ)) ^ 2 = ((onTol * onTol : ℚ) : ℝ) by push_cast; ring]
    obtain ⟨hmin, t0, h0, h1, heq⟩ := lineDist2_spec p (Segment.a d (.line i j)) (Segment.b d (.line i j))
    constructor
    · intro h
      refine ⟨_, ⟨t0, h0, h1, rfl⟩, ?_⟩
      rw [← heq]; exact_mod_cast h
    · rintro ⟨q, ⟨t, ht0, ht1, rfl⟩, hq⟩
      have := le_trans (hmin t ht0 ht1) hq
      exact_mod_cast this
  | arc i v j =>
    unfold onPieceTri
    dsimp only
    set a := Segment.a d (.arc i v j)
    set b := Segment.b d (.arc i v j)
    split_ifs with hnear hfar
    · -- near an end node
      refine ⟨fun _ => ?_, (fun h => nomatch h)⟩
      unfold OnPiece
      rw [show ((onTol : ℝ)) ^ 2 = ((onTol * onTol : ℚ) : ℝ) by push_cast; ring]
      rcases hnear with ha | hb
      · refine ⟨a.toR, Or.inl rfl, ?_⟩
        rw [← Vec3.toR_sub, ← Vec3.cast_normSq]; exact_mod_cast ha
      · refine ⟨b.toR, Or.inr (Or.inl rfl), ?_⟩
        rw [← Vec3.toR_sub, ← Vec3.cast_normSq]; exact_mod_cast hb
    · -- far from both end nodes and from the whole circle
      refine ⟨(fun h => nomatch h), fun _ => ?_⟩
      push Not at hnear
      rintro ⟨q, hq, hd⟩
      have hfa : ((onTol * onTol : ℚ) : ℝ) < RV.normSq (p.toR - a.toR) := by
        rw [← Vec3.toR_sub, ← Vec3.cast_normSq]; exact_mod_cast hnear.1
      have hfb : ((onTol * onTol : ℚ) : ℝ) < RV.normSq (p.toR - b.toR) := by
        rw [← Vec3.toR_sub, ← Vec3.cast_normSq]; exact_mod_cast hnear.2
      have htol : ((onTol * onTol : ℚ) : ℝ) = (onTol : ℝ) ^ 2 := by push_cast; ring
      rw [htol] at hfa hfb
      rcases hq with rfl | rfl | ⟨hcirc, _, _⟩
      · linarith
      · linarith
      · -- |p − q| ≥ |‖p − c‖ − ‖q − c‖| = |D − R| > onTol
        set c := (circumcentre a v b).toR
        have hDI := holds_sqrt ((p - Segment.center d (.arc i v j)).normSq)
        have hRI := holds_sqrt (Segment.radius2 d (.arc i v j))
        have hD : Real.sqrt (((p - Segment.center d (.arc i v j)).normSq : ℚ) : ℝ) = Real.sqrt (RV.normSq (p.toR - c)) := by
          rw [Vec3.cast_normSq, Vec3.toR_sub]; rfl
        have hR : Real.sqrt ((Segment.radius2 d (.arc i v j) : ℚ) : ℝ) = Real.sqrt (RV.normSq (q - c)) := by
          rw [hcirc]; unfold Segment.radius2; rw [Vec3.cast_normSq, Vec3.toR_sub]; rfl
        rw [hD] at hDI
        rw [hR] at hRI
        have htri := RV.abs_sqrt_sub_le (p.toR - c) (q - c)
        have hpq : p.toR - c - (q - c) = p.toR - q := by ext <;> simp
        rw [hpq] at htri
        have hgap : (onTol : ℝ) < |Real.sqrt (RV.normSq (p.toR - c)) - Real.sqrt (RV.normSq (q - c))| := by
          rcases hfar with h | h
          · have : (onTol : ℝ) < ((Interval.sqrt (p - Segment.center d (.arc i v j)).normSq).lo : ℝ) -
                ((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) := by exact_mod_cast h
            exact lt_of_lt_of_le (by linarith [hDI.1, hRI.2]) (le_abs_self _)
          · have : (onTol : ℝ) < ((Interval.sqrt (Segment.radius2 d (.arc i v j))).lo : ℝ) -
                ((Interval.sqrt (p - Segment.center d (.arc i v j)).normSq).hi : ℝ) := by exact_mod_cast h
            rw [abs_sub_comm]
            exact lt_of_lt_of_le (by linarith [hDI.2, hRI.1]) (le_abs_self _)
        have hlt : (onTol : ℝ) < Real.sqrt (RV.normSq (p.toR - q)) := lt_of_lt_of_le hgap htri
        have hnn : (0 : ℝ) ≤ onTol := by unfold onTol Limits.mergeTol; norm_num
        have : (onTol : ℝ) ^ 2 < RV.normSq (p.toR - q) := by
          have := (Real.lt_sqrt hnn).mp hlt
          linarith
        linarith
    · exact Decides.unknown _

theorem decides_onMember (d : Design) (p : Vec3) (m : Member) :
    Decides (onMemberTri d p m) (OnMember d p.toR m) :=
  Decides.any (fun s _ => decides_onPiece d p s)

theorem decides_onRole (d : Design) (p : Vec3) (r : Role) :
    Decides (onRoleTri d p r) (OnRole d p.toR r) :=
  Decides.any (fun m _ => decides_onMember d p m)

end Chassis
