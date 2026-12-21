import ChassisProofs.Decides

/-!
# Intervals contain what they claim

`Interval.Holds I x` says the real number `x` lies in `I`. Each constructor in
`Chassis/Exact/Interval.lean` gets a lemma here, and each comparison returns a
`Decides`.
-/

namespace Chassis.Interval

/-- The real number `x` lies in the interval. -/
def Holds (I : Interval) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

theorem holds_exact (q : ℚ) : Holds (exact q) (q : ℝ) := by simp [Holds, exact]

theorem holds_add {a b : Interval} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (add a b) (x + y) := by
  simp only [Holds, add, Rat.cast_add] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem holds_sub {a b : Interval} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (sub a b) (x - y) := by
  simp only [Holds, sub, Rat.cast_sub] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem holds_scale {a : Interval} {x : ℝ} (k : ℚ) (ha : Holds a x) :
    Holds (scale k a) ((k : ℝ) * x) := by
  unfold scale Holds at *
  split
  · rename_i hk
    have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left ha.1 hk', mul_le_mul_of_nonneg_left ha.2 hk'⟩
  · rename_i hk
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hk))
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left ha.2 hk', mul_le_mul_of_nonpos_left ha.1 hk'⟩

theorem holds_max {a b : Interval} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (max a b) (Max.max x y) := by
  simp only [Holds, max, Rat.cast_max] at *
  exact ⟨max_le_max ha.1 hb.1, max_le_max ha.2 hb.2⟩

theorem holds_min {a b : Interval} {x y : ℝ} (ha : Holds a x) (hb : Holds b y) :
    Holds (min a b) (Min.min x y) := by
  simp only [Holds, min, Rat.cast_min] at *
  exact ⟨min_le_min ha.1 hb.1, min_le_min ha.2 hb.2⟩

theorem holds_mulNonneg {a b : Interval} {x y : ℝ} (ha : Holds a x) (hb : Holds b y)
    (ha0 : 0 ≤ a.lo) (hb0 : 0 ≤ b.lo) : Holds (mulNonneg a b) (x * y) := by
  simp only [Holds, mulNonneg, Rat.cast_mul] at *
  have ha0' : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha0
  have hb0' : (0 : ℝ) ≤ b.lo := by exact_mod_cast hb0
  constructor
  · exact mul_le_mul ha.1 hb.1 hb0' (le_trans ha0' ha.1)
  · exact mul_le_mul ha.2 hb.2 (le_trans hb0' hb.1) (le_trans (le_trans ha0' ha.1) ha.2)

theorem holds_pi : Holds pi Real.pi := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [Holds, pi]
  constructor
  · push_cast; norm_num at h1 ⊢; linarith
  · push_cast; norm_num at h2 ⊢; linarith

theorem holds_sqrt (x : ℚ) : Holds (sqrt x) (Real.sqrt (x : ℝ)) := by
  unfold sqrt Holds
  dsimp only
  split
  · rename_i h
    obtain ⟨h0, hlo, h1, hhi⟩ := h
    have h0' : (0 : ℝ) ≤ (sqrtApprox x).1 := by exact_mod_cast h0
    have h1' : (0 : ℝ) ≤ (sqrtApprox x).2 := by exact_mod_cast h1
    have hlo' : ((sqrtApprox x).1 : ℝ) * (sqrtApprox x).1 ≤ x := by exact_mod_cast hlo
    have hhi' : (x : ℝ) ≤ ((sqrtApprox x).2 : ℝ) * (sqrtApprox x).2 := by exact_mod_cast hhi
    constructor
    · exact Real.le_sqrt_of_sq_le (by nlinarith)
    · rw [show ((sqrtApprox x).2 : ℝ) = Real.sqrt (((sqrtApprox x).2 : ℝ) * (sqrtApprox x).2) by
            rw [Real.sqrt_mul_self h1']]
      exact Real.sqrt_le_sqrt hhi'
  · constructor
    · simp [Real.sqrt_nonneg]
    · push_cast
      by_cases hx : (x : ℝ) ≤ 1
      · calc Real.sqrt x ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx
          _ = 1 := Real.sqrt_one
          _ ≤ _ := le_max_left _ _
      · push_neg at hx
        calc Real.sqrt x ≤ x := by
              rw [Real.sqrt_le_left (by linarith)]
              nlinarith
          _ ≤ _ := le_max_right _ _

/-! ## Comparisons -/

theorem decides_ge {I : Interval} {x : ℝ} (h : Holds I x) (c : ℚ) : Decides (geTri I c) ((c : ℝ) ≤ x) := by
  unfold geTri
  constructor
  · intro e; split at e
    · rename_i hc; exact le_trans (by exact_mod_cast hc) h.1
    · split at e <;> simp at e
  · intro e; split at e
    · simp at e
    · split at e
      · rename_i _ hc; intro hx; have : (I.hi : ℝ) < c := by exact_mod_cast hc
        linarith [h.2]
      · simp at e

theorem decides_le {I : Interval} {x : ℝ} (h : Holds I x) (c : ℚ) : Decides (leTri I c) (x ≤ (c : ℝ)) := by
  unfold leTri
  constructor
  · intro e; split at e
    · rename_i hc; exact le_trans h.2 (by exact_mod_cast hc)
    · split at e <;> simp at e
  · intro e; split at e
    · simp at e
    · split at e
      · rename_i _ hc; intro hx; have : (c : ℝ) < I.lo := by exact_mod_cast hc
        linarith [h.1]
      · simp at e

theorem decides_gt {I : Interval} {x : ℝ} (h : Holds I x) (c : ℚ) : Decides (gtTri I c) ((c : ℝ) < x) := by
  unfold gtTri
  constructor
  · intro e; split at e
    · rename_i hc; exact lt_of_lt_of_le (by exact_mod_cast hc) h.1
    · split at e <;> simp at e
  · intro e; split at e
    · simp at e
    · split at e
      · rename_i _ hc; intro hx; have : (I.hi : ℝ) ≤ c := by exact_mod_cast hc
        linarith [h.2]
      · simp at e

theorem decides_lt {I : Interval} {x : ℝ} (h : Holds I x) (c : ℚ) : Decides (ltTri I c) (x < (c : ℝ)) := by
  unfold ltTri
  constructor
  · intro e; split at e
    · rename_i hc; exact lt_of_le_of_lt h.2 (by exact_mod_cast hc)
    · split at e <;> simp at e
  · intro e; split at e
    · simp at e
    · split at e
      · rename_i _ hc; intro hx; have : (c : ℝ) ≤ I.lo := by exact_mod_cast hc
        linarith [h.1]
      · simp at e

theorem decides_leI {I J : Interval} {x y : ℝ} (hx : Holds I x) (hy : Holds J y) :
    Decides (leI I J) (x ≤ y) := by
  unfold leI
  constructor
  · intro e; split at e
    · rename_i hc; have : (I.hi : ℝ) ≤ J.lo := by exact_mod_cast hc
      linarith [hx.2, hy.1]
    · split at e <;> simp at e
  · intro e; split at e
    · simp at e
    · split at e
      · rename_i _ hc; intro hxy; have : (J.hi : ℝ) < I.lo := by exact_mod_cast hc
        linarith [hx.1, hy.2]
      · simp at e

end Chassis.Interval
