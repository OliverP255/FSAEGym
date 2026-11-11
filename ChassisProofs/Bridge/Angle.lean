import ChassisProofs.Decides

/-!
# Exact angle tests

The rulebook limits angles at 10° (π/18), 20° (π/9) and 30° (π/6). The
checker decides them with polynomial inequalities on rationals; this file
proves those inequalities say exactly what the angle statements say.

For 10° and 20° the key is the triple-angle formula cos 3θ = 4cos³θ − 3cos θ:
cos 30° = √3/2 and cos 60° = 1/2 are known exactly, and t ↦ 4t³ − 3t is
increasing on [1/2, 1], so "θ < 10°" becomes a polynomial condition on cos θ.
-/

namespace Chassis

open Real

/-- Inclination from vertical (radians) of the side-view vector (dx, dz):
the angle between the line along (dx, dz) and the vertical. -/
noncomputable def inclR (dx dz : ℝ) : ℝ := Real.arccos (|dz| / Real.sqrt (dx ^ 2 + dz ^ 2))

/-- The angle (radians, in [0, π/2]) between two lines with directions u and v. -/
noncomputable def lineAngleR (uv uu vv : ℝ) : ℝ := Real.arccos (|uv| / (Real.sqrt uu * Real.sqrt vv))

/-! ## arccos against a threshold -/

theorem arccos_lt_iff {c θ : ℝ} (hc : c ≤ 1) (hθ0 : 0 ≤ θ) (hθ : θ ≤ π) :
    Real.arccos c < θ ↔ Real.cos θ < c := by
  have hk : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := Real.arccos_le_arccos hle
    rw [Real.arccos_cos hθ0 hθ] at this
    linarith
  · intro h
    have := Real.arccos_lt_arccos hk h hc
    rwa [Real.arccos_cos hθ0 hθ] at this

theorem arccos_le_iff {c θ : ℝ} (hc1 : -1 ≤ c) (_hc : c ≤ 1) (hθ0 : 0 ≤ θ) (hθ : θ ≤ π) :
    Real.arccos c ≤ θ ↔ Real.cos θ ≤ c := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have := Real.arccos_lt_arccos hc1 hlt (Real.cos_le_one θ)
    rw [Real.arccos_cos hθ0 hθ] at this
    linarith
  · intro h
    have := Real.arccos_le_arccos h
    rwa [Real.arccos_cos hθ0 hθ] at this

/-! ## The cubic t ↦ 4t³ − 3t -/

/-- 4t³ − 3t is strictly increasing on [1/2, ∞). -/
theorem cubic_lt {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b) : 4 * a ^ 3 - 3 * a < 4 * b ^ 3 - 3 * b := by
  have hb : 1 / 2 < b := by linarith
  have h : 4 * b ^ 3 - 3 * b - (4 * a ^ 3 - 3 * a) = (b - a) * (4 * (a ^ 2 + a * b + b ^ 2) - 3) := by ring
  have h2 : 0 < 4 * (a ^ 2 + a * b + b ^ 2) - 3 := by nlinarith
  nlinarith

/-- For a threshold θ in (0, π/3): cos θ < c ⇔ c > 1/2 and the cubic of c exceeds cos 3θ. -/
theorem cos_lt_iff_cubic {θ c : ℝ} (hθ0 : 0 < θ) (hθ : θ < π / 3) :
    Real.cos θ < c ↔ (1 / 2 < c ∧ Real.cos (3 * θ) < 4 * c ^ 3 - 3 * c) := by
  have hk : 1 / 2 < Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]) hθ
  rw [Real.cos_three_mul]
  constructor
  · intro h
    exact ⟨by linarith, cubic_lt hk.le h⟩
  · rintro ⟨h1, h2⟩
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have := cubic_lt h1.le hlt
      linarith
    · rw [heq] at h2; linarith

theorem cos_le_iff_cubic {θ c : ℝ} (hθ0 : 0 < θ) (hθ : θ < π / 3) :
    Real.cos θ ≤ c ↔ (1 / 2 < c ∧ Real.cos (3 * θ) ≤ 4 * c ^ 3 - 3 * c) := by
  have hk : 1 / 2 < Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos]) hθ
  rw [Real.cos_three_mul]
  constructor
  · intro h
    refine ⟨by linarith, ?_⟩
    rcases h.lt_or_eq with hlt | heq
    · exact (cubic_lt hk.le hlt).le
    · rw [heq]
  · rintro ⟨h1, h2⟩
    by_contra hlt
    push Not at hlt
    have := cubic_lt h1.le hlt
    linarith

/-! ## From the cubic of |dz|/√(dx² + dz²) to a polynomial -/

/-- With c = |dz|/√s and s = dx² + dz² > 0, and K > 0:
c > 1/2 ∧ 4c³ − 3c > K ⇔ dz² > 3dx² ∧ 4dz²(dz² − 3dx²)² > 4K²·s³. -/
theorem cubic_poly_lt {dx dz K : ℝ} (hs : 0 < dx ^ 2 + dz ^ 2) (hK : 0 < K) :
    (1 / 2 < |dz| / Real.sqrt (dx ^ 2 + dz ^ 2) ∧
      K < 4 * (|dz| / Real.sqrt (dx ^ 2 + dz ^ 2)) ^ 3 - 3 * (|dz| / Real.sqrt (dx ^ 2 + dz ^ 2))) ↔
    (3 * dx ^ 2 < dz ^ 2 ∧ 4 * K ^ 2 * (dx ^ 2 + dz ^ 2) ^ 3 < 4 * dz ^ 2 * (dz ^ 2 - 3 * dx ^ 2) ^ 2) := by
  set s := dx ^ 2 + dz ^ 2 with hsdef
  set r := Real.sqrt s with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
  have ha : 0 ≤ |dz| := abs_nonneg dz
  have ha2 : |dz| ^ 2 = dz ^ 2 := sq_abs dz
  -- 4c³ − 3c = |dz|(dz² − 3dx²)/(r·s)
  have hcub : 4 * (|dz| / r) ^ 3 - 3 * (|dz| / r) = |dz| * (dz ^ 2 - 3 * dx ^ 2) / (r * s) := by
    field_simp
    rw [ha2, hr2, hsdef]; ring
  rw [hcub]
  have hrs : 0 < r * s := mul_pos hr hs
  rw [lt_div_iff₀ hrs, div_lt_div_iff₀ (by norm_num) hr]
  constructor
  · rintro ⟨h1, h2⟩
    have hpos : 0 < dz ^ 2 - 3 * dx ^ 2 := by
      by_contra hn
      push Not at hn
      have : |dz| * (dz ^ 2 - 3 * dx ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hn
      nlinarith
    refine ⟨by linarith, ?_⟩
    -- square both sides of K·(r·s) < |dz|(dz² − 3dx²)
    have h3 : (K * (r * s)) ^ 2 < (|dz| * (dz ^ 2 - 3 * dx ^ 2)) ^ 2 := by
      have h0 : 0 ≤ K * (r * s) := by positivity
      exact pow_lt_pow_left₀ h2 h0 (by norm_num)
    have : (K * (r * s)) ^ 2 = K ^ 2 * s ^ 3 := by
      have : (r * s) ^ 2 = r ^ 2 * s ^ 2 := by ring
      rw [mul_pow, this, hr2]; ring
    rw [this] at h3
    have : (|dz| * (dz ^ 2 - 3 * dx ^ 2)) ^ 2 = dz ^ 2 * (dz ^ 2 - 3 * dx ^ 2) ^ 2 := by
      rw [mul_pow, ha2]
    rw [this] at h3
    linarith
  · rintro ⟨h1, h2⟩
    have hpos : 0 < dz ^ 2 - 3 * dx ^ 2 := by linarith
    have hdz : 0 < |dz| := by
      rcases ha.lt_or_eq with h | h
      · exact h
      · exfalso
        have : dz ^ 2 = 0 := by rw [← ha2, ← h]; ring
        nlinarith [sq_nonneg dx]
    constructor
    · -- r < 2|dz| ⇔ s < 4 dz²
      have hs4 : s < 4 * dz ^ 2 := by nlinarith [sq_nonneg dx]
      have : r ^ 2 < (2 * |dz|) ^ 2 := by rw [hr2, mul_pow, ha2]; nlinarith
      have h2r : r < 2 * |dz| := by
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
      linarith
    · have hsq : (K * (r * s)) ^ 2 < (|dz| * (dz ^ 2 - 3 * dx ^ 2)) ^ 2 := by
        have e1 : (K * (r * s)) ^ 2 = K ^ 2 * s ^ 3 := by
          have : (r * s) ^ 2 = r ^ 2 * s ^ 2 := by ring
          rw [mul_pow, this, hr2]; ring
        have e2 : (|dz| * (dz ^ 2 - 3 * dx ^ 2)) ^ 2 = dz ^ 2 * (dz ^ 2 - 3 * dx ^ 2) ^ 2 := by
          rw [mul_pow, ha2]
        rw [e1, e2]; linarith
      have hR : 0 ≤ |dz| * (dz ^ 2 - 3 * dx ^ 2) := by positivity
      exact lt_of_pow_lt_pow_left₀ 2 hR hsq


theorem cubic_poly_le {dx dz K : ℝ} (hs : 0 < dx ^ 2 + dz ^ 2) (hK : 0 < K) :
    (1 / 2 < |dz| / Real.sqrt (dx ^ 2 + dz ^ 2) ∧
      K ≤ 4 * (|dz| / Real.sqrt (dx ^ 2 + dz ^ 2)) ^ 3 - 3 * (|dz| / Real.sqrt (dx ^ 2 + dz ^ 2))) ↔
    (3 * dx ^ 2 < dz ^ 2 ∧ 4 * K ^ 2 * (dx ^ 2 + dz ^ 2) ^ 3 ≤ 4 * dz ^ 2 * (dz ^ 2 - 3 * dx ^ 2) ^ 2) := by
  set s := dx ^ 2 + dz ^ 2 with hsdef
  set r := Real.sqrt s with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
  have ha : 0 ≤ |dz| := abs_nonneg dz
  have ha2 : |dz| ^ 2 = dz ^ 2 := sq_abs dz
  have hcub : 4 * (|dz| / r) ^ 3 - 3 * (|dz| / r) = |dz| * (dz ^ 2 - 3 * dx ^ 2) / (r * s) := by
    field_simp
    rw [ha2, hr2, hsdef]; ring
  rw [hcub]
  have hrs : 0 < r * s := mul_pos hr hs
  rw [le_div_iff₀ hrs, div_lt_div_iff₀ (by norm_num) hr]
  have e1 : (K * (r * s)) ^ 2 = K ^ 2 * s ^ 3 := by
    have : (r * s) ^ 2 = r ^ 2 * s ^ 2 := by ring
    rw [mul_pow, this, hr2]; ring
  have e2 : (|dz| * (dz ^ 2 - 3 * dx ^ 2)) ^ 2 = dz ^ 2 * (dz ^ 2 - 3 * dx ^ 2) ^ 2 := by
    rw [mul_pow, ha2]
  constructor
  · rintro ⟨h1, h2⟩
    have hKrs : 0 < K * (r * s) := by positivity
    have hpos : 0 < dz ^ 2 - 3 * dx ^ 2 := by
      by_contra hn
      push Not at hn
      have : |dz| * (dz ^ 2 - 3 * dx ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hn
      linarith
    refine ⟨by linarith, ?_⟩
    have h3 : (K * (r * s)) ^ 2 ≤ (|dz| * (dz ^ 2 - 3 * dx ^ 2)) ^ 2 :=
      pow_le_pow_left₀ hKrs.le h2 2
    rw [e1, e2] at h3
    linarith
  · rintro ⟨h1, h2⟩
    have hpos : 0 < dz ^ 2 - 3 * dx ^ 2 := by linarith
    constructor
    · have hs4 : s < 4 * dz ^ 2 := by nlinarith [sq_nonneg dx]
      have : r ^ 2 < (2 * |dz|) ^ 2 := by rw [hr2, mul_pow, ha2]; nlinarith
      have h2r : r < 2 * |dz| := lt_of_pow_lt_pow_left₀ 2 (by positivity) this
      linarith
    · have hsq : (K * (r * s)) ^ 2 ≤ (|dz| * (dz ^ 2 - 3 * dx ^ 2)) ^ 2 := by
        rw [e1, e2]; linarith
      have hR : 0 ≤ |dz| * (dz ^ 2 - 3 * dx ^ 2) := by positivity
      exact le_of_pow_le_pow_left₀ (by norm_num) hR hsq

/-! ## The checker's tests -/

theorem abs_div_sqrt_le_one {dx dz : ℝ} : |dz| / Real.sqrt (dx ^ 2 + dz ^ 2) ≤ 1 := by
  rcases (sq_nonneg dx).lt_or_eq.symm.elim (fun h => Or.inl h) (fun h => Or.inr h) with h | h
  all_goals
    by_cases hs : dx ^ 2 + dz ^ 2 = 0
    · rw [hs, Real.sqrt_zero, div_zero]; norm_num
    · have hs' : 0 < dx ^ 2 + dz ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hs)
      rw [div_le_one (Real.sqrt_pos.mpr hs')]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg dx])

theorem pi18_lt : Real.pi / 18 < Real.pi / 3 := by linarith [Real.pi_pos]
theorem pi9_lt : Real.pi / 9 < Real.pi / 3 := by linarith [Real.pi_pos]

theorem rat_lt_iff {a b : ℚ} : a < b ↔ (a : ℝ) < (b : ℝ) := Rat.cast_lt.symm
theorem rat_le_iff {a b : ℚ} : a ≤ b ↔ (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.symm

/-- The two rational conditions of `within10`/`within20`/`atMost10`, over ℝ. -/
theorem poly_cast (dx dz c : ℚ) :
    (3 * (dx * dx) < dz * dz ∧ c * (dx * dx + dz * dz) ^ 3 < 4 * (dz * dz) * (dz * dz - 3 * (dx * dx)) ^ 2) ↔
    (3 * (dx : ℝ) ^ 2 < (dz : ℝ) ^ 2 ∧
      (c : ℝ) * ((dx : ℝ) ^ 2 + (dz : ℝ) ^ 2) ^ 3 < 4 * (dz : ℝ) ^ 2 * ((dz : ℝ) ^ 2 - 3 * (dx : ℝ) ^ 2) ^ 2) := by
  rw [rat_lt_iff, rat_lt_iff]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

theorem poly_cast_le (dx dz c : ℚ) :
    (3 * (dx * dx) < dz * dz ∧ c * (dx * dx + dz * dz) ^ 3 ≤ 4 * (dz * dz) * (dz * dz - 3 * (dx * dx)) ^ 2) ↔
    (3 * (dx : ℝ) ^ 2 < (dz : ℝ) ^ 2 ∧
      (c : ℝ) * ((dx : ℝ) ^ 2 + (dz : ℝ) ^ 2) ^ 3 ≤ 4 * (dz : ℝ) ^ 2 * ((dz : ℝ) ^ 2 - 3 * (dx : ℝ) ^ 2) ^ 2) := by
  rw [rat_lt_iff, rat_le_iff]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

theorem sqrt3_sq : 4 * (Real.sqrt 3 / 2) ^ 2 = 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `within10` decides "inclined less than 10° from vertical". -/
theorem within10_iff {dx dz : ℚ} (h : (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 ≠ 0) :
    within10 dx dz = true ↔ inclR dx dz < Real.pi / 18 := by
  have hs : 0 < (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  unfold inclR
  rw [arccos_lt_iff abs_div_sqrt_le_one (by positivity) (by linarith [Real.pi_pos]),
    cos_lt_iff_cubic (by positivity) pi18_lt,
    show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.cos_pi_div_six,
    cubic_poly_lt hs (by positivity), sqrt3_sq]
  have := poly_cast dx dz 3
  push_cast at this
  rw [← this]
  simp [within10]

/-- `within20` decides "inclined less than 20° from vertical". -/
theorem within20_iff {dx dz : ℚ} (h : (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 ≠ 0) :
    within20 dx dz = true ↔ inclR dx dz < Real.pi / 9 := by
  have hs : 0 < (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  unfold inclR
  rw [arccos_lt_iff abs_div_sqrt_le_one (by positivity) (by linarith [Real.pi_pos]),
    cos_lt_iff_cubic (by positivity) pi9_lt,
    show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three,
    cubic_poly_lt hs (by positivity), show (4 : ℝ) * (1 / 2) ^ 2 = 1 by norm_num]
  have := poly_cast dx dz 1
  push_cast at this
  rw [one_mul] at this
  rw [← this]
  simp [within20]

/-- `atMost10` decides "inclined at most 10° from vertical". -/
theorem atMost10_iff {dx dz : ℚ} (h : (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 ≠ 0) :
    atMost10 dx dz = true ↔ inclR dx dz ≤ Real.pi / 18 := by
  have hs : 0 < (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hc1 : -1 ≤ |(dz : ℝ)| / Real.sqrt ((dx : ℝ) ^ 2 + (dz : ℝ) ^ 2) :=
    le_trans (by norm_num) (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  unfold inclR
  rw [arccos_le_iff hc1 abs_div_sqrt_le_one (by positivity) (by linarith [Real.pi_pos]),
    cos_le_iff_cubic (by positivity) pi18_lt,
    show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.cos_pi_div_six,
    cubic_poly_le hs (by positivity), sqrt3_sq]
  have := poly_cast_le dx dz 3
  push_cast at this
  rw [← this]
  simp [atMost10]

/-- `lineAngleGe30` decides "the angle between two lines is at least 30°". -/
theorem lineAngleGe30_iff {uv uu vv : ℝ} (huu : 0 < uu) (hvv : 0 < vv) (hcs : uv ^ 2 ≤ uu * vv) :
    π / 6 ≤ lineAngleR uv uu vv ↔ 4 * uv ^ 2 ≤ 3 * uu * vv := by
  unfold lineAngleR
  have hden : 0 < Real.sqrt uu * Real.sqrt vv := mul_pos (Real.sqrt_pos.mpr huu) (Real.sqrt_pos.mpr hvv)
  have hden2 : (Real.sqrt uu * Real.sqrt vv) ^ 2 = uu * vv := by
    rw [mul_pow, Real.sq_sqrt huu.le, Real.sq_sqrt hvv.le]
  have hx0 : 0 ≤ |uv| / (Real.sqrt uu * Real.sqrt vv) := div_nonneg (abs_nonneg _) hden.le
  have hx1 : |uv| / (Real.sqrt uu * Real.sqrt vv) ≤ 1 := by
    rw [div_le_one hden]
    have : |uv| ^ 2 ≤ (Real.sqrt uu * Real.sqrt vv) ^ 2 := by rw [sq_abs, hden2]; exact hcs
    exact le_of_pow_le_pow_left₀ (by norm_num) hden.le this
  rw [← not_lt, arccos_lt_iff hx1 (by positivity) (by linarith [Real.pi_pos]), Real.cos_pi_div_six, not_lt,
    div_le_iff₀ hden]
  constructor
  · intro h
    have h2 : |uv| ^ 2 ≤ (Real.sqrt 3 / 2 * (Real.sqrt uu * Real.sqrt vv)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow, hden2, div_pow, Real.sq_sqrt (by norm_num)] at h2
    nlinarith
  · intro h
    have h2 : |uv| ^ 2 ≤ (Real.sqrt 3 / 2 * (Real.sqrt uu * Real.sqrt vv)) ^ 2 := by
      rw [sq_abs, mul_pow, hden2, div_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2

end Chassis
