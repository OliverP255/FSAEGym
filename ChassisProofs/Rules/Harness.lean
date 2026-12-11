import ChassisProofs.Rules.NewChecks
import ChassisProofs.Bridge.Angle

/-!
# T.2 harness mounting: statements and proofs

Angles are inclinations from vertical, `inclR dx dz` (radians), of side-view
vectors. The lap belt reading is the line from the anchor to the hip circle
centre (the team's decision).
-/

namespace Chassis

open Real

/-! ## Exact inclination tests -/

theorem cdiv_nonneg {dx dz : ℝ} : 0 ≤ |dz| / Real.sqrt (dx ^ 2 + dz ^ 2) :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem cdiv_eq_sqrt {dx dz : ℝ} (hs : 0 < dx ^ 2 + dz ^ 2) :
    |dz| / Real.sqrt (dx ^ 2 + dz ^ 2) = Real.sqrt (dz ^ 2 / (dx ^ 2 + dz ^ 2)) := by
  rw [Real.sqrt_div' _ hs.le, Real.sqrt_sq_eq_abs]

/-- `inclR ≤ θ` when `cos θ = √q`, `0 ≤ θ ≤ π`: compare the squared cosine. -/
theorem incl_le_of_sq {dx dz θ q : ℝ} (hs : 0 < dx ^ 2 + dz ^ 2) (hq : 0 ≤ q) (hθ0 : 0 ≤ θ) (hθ : θ ≤ π)
    (hcos : Real.cos θ = Real.sqrt q) :
    inclR dx dz ≤ θ ↔ q * (dx ^ 2 + dz ^ 2) ≤ dz ^ 2 := by
  unfold inclR
  rw [arccos_le_iff (le_trans (by norm_num) cdiv_nonneg) abs_div_sqrt_le_one hθ0 hθ, hcos, cdiv_eq_sqrt hs,
    Real.sqrt_le_sqrt_iff (div_nonneg (sq_nonneg _) hs.le), le_div_iff₀ hs]

theorem inclAtMost30_iff {dx dz : ℚ} (h : (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 ≠ 0) :
    inclAtMost30 dx dz = true ↔ inclR dx dz ≤ π / 6 := by
  have hs : 0 < (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [incl_le_of_sq hs (by norm_num : (0 : ℝ) ≤ 3 / 4) (by positivity) (by linarith [Real.pi_pos])
    (by rw [Real.cos_pi_div_six, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)])]
  simp only [inclAtMost30, decide_eq_true_eq]
  constructor
  · intro hq; have : (3 : ℝ) * dx ^ 2 ≤ dz ^ 2 := by exact_mod_cast (by nlinarith : (3 : ℚ) * dx ^ 2 ≤ dz ^ 2)
    nlinarith
  · intro hq; have : (3 : ℝ) * dx ^ 2 ≤ dz ^ 2 := by nlinarith
    have : (3 : ℚ) * dx ^ 2 ≤ dz ^ 2 := by exact_mod_cast this
    nlinarith

theorem inclAtMost45_iff {dx dz : ℚ} (h : (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 ≠ 0) :
    inclAtMost45 dx dz = true ↔ inclR dx dz ≤ π / 4 := by
  have hs : 0 < (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [incl_le_of_sq hs (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity) (by linarith [Real.pi_pos])
    (by rw [Real.cos_pi_div_four, show (1 : ℝ) / 2 = 2 / 4 by norm_num,
        Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])]
  simp only [inclAtMost45, decide_eq_true_eq]
  constructor
  · intro hq; have : (dx : ℝ) ^ 2 ≤ dz ^ 2 := by exact_mod_cast (by nlinarith : (dx : ℚ) ^ 2 ≤ dz ^ 2)
    nlinarith
  · intro hq; have : (dx : ℝ) ^ 2 ≤ dz ^ 2 := by nlinarith
    have : (dx : ℚ) ^ 2 ≤ dz ^ 2 := by exact_mod_cast this
    nlinarith

theorem atMost20_iff {dx dz : ℚ} (h : (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 ≠ 0) :
    atMost20 dx dz = true ↔ inclR dx dz ≤ Real.pi / 9 := by
  have hs : 0 < (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hc1 : -1 ≤ |(dz : ℝ)| / Real.sqrt ((dx : ℝ) ^ 2 + (dz : ℝ) ^ 2) := le_trans (by norm_num) cdiv_nonneg
  unfold inclR
  rw [arccos_le_iff hc1 abs_div_sqrt_le_one (by positivity) (by linarith [Real.pi_pos]),
    cos_le_iff_cubic (by positivity) pi9_lt,
    show 3 * (Real.pi / 9) = Real.pi / 3 by ring, Real.cos_pi_div_three,
    cubic_poly_le hs (by positivity), show (4 : ℝ) * (1 / 2) ^ 2 = 1 by norm_num]
  have := poly_cast_le dx dz 1
  push_cast at this
  rw [one_mul] at this
  rw [← this]
  simp [atMost20]

/-- `ltSqrt3 a b` decides `a < √3 b` for `b > 0`. -/
theorem ltSqrt3_iff {a b : ℚ} (hb : 0 < b) : ltSqrt3 a b = true ↔ (a : ℝ) < Real.sqrt 3 * b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [ltSqrt3, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (ha | ha)
    · have : (a : ℝ) < 0 := by exact_mod_cast ha
      nlinarith
    · have ha' : (a : ℝ) * a < 3 * (b * b) := by exact_mod_cast ha
      by_contra hc
      push Not at hc
      have h0 : 0 ≤ Real.sqrt 3 * b := by positivity
      have := mul_self_le_mul_self h0 hc
      nlinarith
  · intro ha
    by_cases hn : a < 0
    · exact Or.inl hn
    · right
      have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast not_lt.mp hn
      have : (a : ℝ) * a < 3 * (b * b) := by nlinarith
      exact_mod_cast this

theorem cos5pi12_sq : 4 * Real.cos (5 * Real.pi / 12) ^ 2 = 2 - Real.sqrt 3 := by
  rw [Real.cos_sq, show 2 * (5 * Real.pi / 12) = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_six]
  ring

theorem cos5pi12_pos : 0 < Real.cos (5 * Real.pi / 12) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

theorem inclBelow25_iff {dx dz : ℚ} (h : (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 ≠ 0) :
    inclBelow25 dx dz = true ↔ inclR dx dz < 5 * Real.pi / 36 := by
  have hs : 0 < (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hsq : 0 < dx * dx + dz * dz := by
    have : (0 : ℝ) < ((dx * dx + dz * dz : ℚ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  unfold inclR
  rw [arccos_lt_iff abs_div_sqrt_le_one (by positivity) (by linarith [Real.pi_pos]),
    cos_lt_iff_cubic (by positivity) (by linarith [Real.pi_pos]),
    show 3 * (5 * Real.pi / 36) = 5 * Real.pi / 12 by ring,
    cubic_poly_lt hs cos5pi12_pos, cos5pi12_sq]
  simp only [inclBelow25, Bool.and_eq_true, decide_eq_true_eq]
  rw [ltSqrt3_iff (pow_pos hsq 3)]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    have h1r : (3 : ℝ) * ((dx : ℝ) * dx) < (dz : ℝ) * dz := by exact_mod_cast h1
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    have h1' : 3 * ((dx : ℚ) * dx) < dz * dz := by
      have : (3 : ℝ) * ((dx : ℝ) * dx) < (dz : ℝ) * dz := by nlinarith
      exact_mod_cast this
    exact ⟨h1', by nlinarith⟩

/-! ## T.2.5.4.a and T.2.5.5 -/

def UprightP (t : DriverTemplate) : Prop := inclR (backVec t).1 (backVec t).2 ≤ Real.pi / 6

/-- The lap belt line from the anchor up to the hip centre is 45°–65° to the horizontal. -/
def LapUprightP (t : DriverTemplate) (a : Vec3) : Prop :=
  0 < (lapVec t a).2 ∧ 5 * Real.pi / 36 ≤ inclR (lapVec t a).1 (lapVec t a).2 ∧
    inclR (lapVec t a).1 (lapVec t a).2 ≤ Real.pi / 4

/-- The lap belt line from the anchor up to the hip centre is 60°–80° to the horizontal. -/
def LapReclinedP (t : DriverTemplate) (a : Vec3) : Prop :=
  0 < (lapVec t a).2 ∧ Real.pi / 18 ≤ inclR (lapVec t a).1 (lapVec t a).2 ∧
    inclR (lapVec t a).1 (lapVec t a).2 ≤ Real.pi / 6

theorem nondeg_ne {v : ℚ × ℚ} (h : nondegenerate v = true) : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≠ 0 := by
  simp only [nondegenerate, decide_eq_true_eq] at h
  intro h0
  have h1 : (v.1 : ℝ) = 0 := by nlinarith [sq_nonneg (v.1 : ℝ), sq_nonneg (v.2 : ℝ)]
  have h2 : (v.2 : ℝ) = 0 := by nlinarith [sq_nonneg (v.1 : ℝ), sq_nonneg (v.2 : ℝ)]
  rcases h with h | h
  · exact h (by exact_mod_cast h1)
  · exact h (by exact_mod_cast h2)

theorem pos_ne {dx dz : ℚ} (h : 0 < dz) : (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 ≠ 0 := by
  have : (0 : ℝ) < dz := by exact_mod_cast h
  positivity

theorem lapUprightOK_iff (t : DriverTemplate) (a : Vec3) : lapUprightOK t a = true ↔ LapUprightP t a := by
  unfold lapUprightOK LapUprightP
  dsimp only
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hz, h25⟩, h45⟩
    have hne := pos_ne (dx := (lapVec t a).1) hz
    refine ⟨by exact_mod_cast hz, ?_, (inclAtMost45_iff hne).mp h45⟩
    by_contra hlt; push Not at hlt
    have := (inclBelow25_iff hne).mpr hlt
    rw [this] at h25; exact absurd h25 (by decide)
  · rintro ⟨hz, h25, h45⟩
    have hz' : 0 < (lapVec t a).2 := by exact_mod_cast hz
    have hne := pos_ne (dx := (lapVec t a).1) hz'
    refine ⟨⟨hz', ?_⟩, (inclAtMost45_iff hne).mpr h45⟩
    cases hb : inclBelow25 (lapVec t a).1 (lapVec t a).2
    · rfl
    · exact absurd ((inclBelow25_iff hne).mp hb) (not_lt.mpr h25)

theorem lapReclinedOK_iff (t : DriverTemplate) (a : Vec3) : lapReclinedOK t a = true ↔ LapReclinedP t a := by
  unfold lapReclinedOK LapReclinedP
  dsimp only
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hz, h10⟩, h30⟩
    have hne := pos_ne (dx := (lapVec t a).1) hz
    refine ⟨by exact_mod_cast hz, ?_, (inclAtMost30_iff hne).mp h30⟩
    by_contra hlt; push Not at hlt
    have := (within10_iff hne).mpr hlt
    rw [this] at h10; exact absurd h10 (by decide)
  · rintro ⟨hz, h10, h30⟩
    have hz' : 0 < (lapVec t a).2 := by exact_mod_cast hz
    have hne := pos_ne (dx := (lapVec t a).1) hz'
    refine ⟨⟨hz', ?_⟩, (inclAtMost30_iff hne).mpr h30⟩
    cases hb : within10 (lapVec t a).1 (lapVec t a).2
    · rfl
    · exact absurd ((within10_iff hne).mp hb) (not_lt.mpr h10)

def T_2_5_4_a.Spec (d : Design) : Prop :=
  match d.driverTemplate with
  | none => True
  | some t => UprightP t → ∀ a ∈ lapAnchors d, LapUprightP t a.at_

def T_2_5_5.Spec (d : Design) : Prop :=
  match d.driverTemplate with
  | none => True
  | some t => ¬ UprightP t → ∀ a ∈ lapAnchors d, LapReclinedP t a.at_

theorem T_2_5_4_a.decides (d : Design) : Decides (T_2_5_4_a.decide d) (T_2_5_4_a.Spec d) := by
  show Decides (match d.driverTemplate with
    | none => .unknown
    | some t =>
      if !nondegenerate (backVec t) || (lapAnchors d).isEmpty then .unknown
      else if isUpright t then Tri.ofBool ((lapAnchors d).all fun a => lapUprightOK t a.at_) else .yes) _
  unfold T_2_5_4_a.Spec
  rcases d.driverTemplate with _ | t
  · exact Decides.unknown _
  · show Decides (if !nondegenerate (backVec t) || (lapAnchors d).isEmpty then .unknown
      else if isUpright t then Tri.ofBool ((lapAnchors d).all fun a => lapUprightOK t a.at_) else .yes) _
    split
    · exact Decides.unknown _
    · rename_i hg
      have hnd : nondegenerate (backVec t) = true := by simp_all
      have hu := inclAtMost30_iff (nondeg_ne hnd)
      split
      · rename_i hup
        apply Decides.ofBool
        simp only [List.all_eq_true, lapUprightOK_iff]
        exact ⟨fun h _ => h, fun h => h (hu.mp hup)⟩
      · rename_i hup
        exact ⟨fun _ hp => absurd (hu.mpr hp) hup, (fun e => nomatch e)⟩

theorem T_2_5_5.decides (d : Design) : Decides (T_2_5_5.decide d) (T_2_5_5.Spec d) := by
  show Decides (match d.driverTemplate with
    | none => .unknown
    | some t =>
      if !nondegenerate (backVec t) || (lapAnchors d).isEmpty then .unknown
      else if isUpright t then .yes else Tri.ofBool ((lapAnchors d).all fun a => lapReclinedOK t a.at_)) _
  unfold T_2_5_5.Spec
  rcases d.driverTemplate with _ | t
  · exact Decides.unknown _
  · show Decides (if !nondegenerate (backVec t) || (lapAnchors d).isEmpty then .unknown
      else if isUpright t then .yes else Tri.ofBool ((lapAnchors d).all fun a => lapReclinedOK t a.at_)) _
    split
    · exact Decides.unknown _
    · rename_i hg
      have hnd : nondegenerate (backVec t) = true := by simp_all
      have hu := inclAtMost30_iff (nondeg_ne hnd)
      split
      · rename_i hup
        exact ⟨fun _ hn => absurd (hu.mp hup) hn, (fun e => nomatch e)⟩
      · rename_i hup
        apply Decides.ofBool
        simp only [List.all_eq_true, lapReclinedOK_iff]
        exact ⟨fun h _ => h, fun h => h (fun hp => hup (hu.mpr hp))⟩

/-! ## T.2.6.2, T.2.6.3.a -/

def T_2_6_2.Spec (d : Design) : Prop :=
  match shoulderAnchors d with
  | [a, b] => 175 ≤ shoulderSpacing a b ∧ shoulderSpacing a b ≤ 235
  | _ => True

theorem T_2_6_2.decides (d : Design) : Decides (T_2_6_2.decide d) (T_2_6_2.Spec d) := by
  show Decides (match shoulderAnchors d with
    | [a, b] => Tri.ofBool (decide (175 ≤ shoulderSpacing a b ∧ shoulderSpacing a b ≤ 235))
    | _ => .unknown) _
  unfold T_2_6_2.Spec
  split
  · exact Decides.ofBoolDecide
  · exact Decides.unknown _

/-- Every shoulder belt anchor is on the Shoulder Harness Bar's centreline. -/
def T_2_6_3_a.Spec (d : Design) : Prop := ∀ a ∈ shoulderAnchors d, OnRole d a.at_.toR .shoulderHarnessBar

theorem T_2_6_3_a.decides (d : Design) : Decides (T_2_6_3_a.decide d) (T_2_6_3_a.Spec d) := by
  show Decides (if (shoulderAnchors d).isEmpty then .unknown
    else (Tri.all (shoulderAnchors d) fun a => onRoleTri d a.at_ .shoulderHarnessBar).onlyYes) _
  split
  · exact Decides.unknown _
  · exact (Decides.all fun a _ => decides_onRole d a.at_ .shoulderHarnessBar).onlyYes

/-! ## T.2.6.1 -/

/-- Rearwards, and at most 10° above or 20° below the horizontal (angle from horizontal is
`inclR dz dx`). -/
def ShoulderAngleP (t : DriverTemplate) (r : ℚ) (a : Vec3) : Prop :=
  (shoulderVec t r a).1 < 0 ∧
    (if 0 ≤ (shoulderVec t r a).2 then inclR (shoulderVec t r a).2 (shoulderVec t r a).1 ≤ Real.pi / 18
     else inclR (shoulderVec t r a).2 (shoulderVec t r a).1 ≤ Real.pi / 9)

def T_2_6_1.Spec (d : Design) : Prop :=
  match d.driverTemplate, shbRadius d with
  | some t, some r => ∀ a ∈ shoulderAnchors d, ShoulderAngleP t r a.at_
  | _, _ => True

theorem shoulderAngleOK_iff (t : DriverTemplate) (r : ℚ) (a : Vec3) :
    shoulderAngleOK t r a = true ↔ ShoulderAngleP t r a := by
  unfold shoulderAngleOK ShoulderAngleP
  dsimp only
  set v := shoulderVec t r a
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, h⟩
    have hne : (v.2 : ℝ) ^ 2 + (v.1 : ℝ) ^ 2 ≠ 0 := by
      have : (v.1 : ℝ) < 0 := by exact_mod_cast hx
      exact ne_of_gt (by nlinarith [sq_nonneg (v.2 : ℝ), mul_pos_of_neg_of_neg this this])
    refine ⟨hx, ?_⟩
    by_cases hz : 0 ≤ v.2
    · simp only [hz, decide_true, ↓reduceIte] at h ⊢; exact (atMost10_iff hne).mp h
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact (atMost20_iff hne).mp h
  · rintro ⟨hx, h⟩
    have hne : (v.2 : ℝ) ^ 2 + (v.1 : ℝ) ^ 2 ≠ 0 := by
      have : (v.1 : ℝ) < 0 := by exact_mod_cast hx
      exact ne_of_gt (by nlinarith [sq_nonneg (v.2 : ℝ), mul_pos_of_neg_of_neg this this])
    refine ⟨hx, ?_⟩
    by_cases hz : 0 ≤ v.2
    · simp only [hz, decide_true, ↓reduceIte] at h ⊢; exact (atMost10_iff hne).mpr h
    · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact (atMost20_iff hne).mpr h

theorem T_2_6_1.decides (d : Design) : Decides (T_2_6_1.decide d) (T_2_6_1.Spec d) := by
  show Decides (match d.driverTemplate, shbRadius d with
    | some t, some r => if (shoulderAnchors d).isEmpty then .unknown
      else Tri.ofBool ((shoulderAnchors d).all fun a => shoulderAngleOK t r a.at_)
    | _, _ => .unknown) _
  unfold T_2_6_1.Spec
  rcases d.driverTemplate with _ | t <;> rcases shbRadius d with _ | r
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · show Decides (if (shoulderAnchors d).isEmpty then .unknown
      else Tri.ofBool ((shoulderAnchors d).all fun a => shoulderAngleOK t r a.at_)) _
    split
    · exact Decides.unknown _
    · apply Decides.ofBool
      simp only [List.all_eq_true, shoulderAngleOK_iff]

/-! ## T.2.7.2.a -/

/-- From the groin down to the anchor: vertical or at most 20° rearwards in side view. -/
def AntiSubP (g a : Vec3) : Prop :=
  a.z - g.z < 0 ∧ a.x - g.x ≤ 0 ∧ inclR (a.x - g.x : ℚ) (a.z - g.z : ℚ) ≤ Real.pi / 9

def T_2_7_2_a.Spec (d : Design) : Prop :=
  match d.point? .groin with
  | none => True
  | some g => ∀ a ∈ antiSubAnchors d, AntiSubP g.at_ a.at_

theorem antiSubOK_iff (g a : Vec3) : antiSubOK g a = true ↔ AntiSubP g a := by
  unfold antiSubOK AntiSubP
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hz, hx⟩, h20⟩
    have hne : ((a.x - g.x : ℚ) : ℝ) ^ 2 + ((a.z - g.z : ℚ) : ℝ) ^ 2 ≠ 0 := by
      have : ((a.z - g.z : ℚ) : ℝ) < 0 := by exact_mod_cast hz
      exact ne_of_gt (by nlinarith [sq_nonneg ((a.x - g.x : ℚ) : ℝ), mul_pos_of_neg_of_neg this this])
    exact ⟨hz, hx, (atMost20_iff hne).mp h20⟩
  · rintro ⟨hz, hx, h20⟩
    have hne : ((a.x - g.x : ℚ) : ℝ) ^ 2 + ((a.z - g.z : ℚ) : ℝ) ^ 2 ≠ 0 := by
      have : ((a.z - g.z : ℚ) : ℝ) < 0 := by exact_mod_cast hz
      exact ne_of_gt (by nlinarith [sq_nonneg ((a.x - g.x : ℚ) : ℝ), mul_pos_of_neg_of_neg this this])
    exact ⟨⟨hz, hx⟩, (atMost20_iff hne).mpr h20⟩

theorem T_2_7_2_a.decides (d : Design) : Decides (T_2_7_2_a.decide d) (T_2_7_2_a.Spec d) := by
  show Decides (match d.point? .groin with
    | none => .unknown
    | some g => if (antiSubAnchors d).isEmpty then .unknown
      else Tri.ofBool ((antiSubAnchors d).all fun a => antiSubOK g.at_ a.at_)) _
  unfold T_2_7_2_a.Spec
  rcases d.point? .groin with _ | g
  · exact Decides.unknown _
  · show Decides (if (antiSubAnchors d).isEmpty then .unknown
      else Tri.ofBool ((antiSubAnchors d).all fun a => antiSubOK g.at_ a.at_)) _
    split
    · exact Decides.unknown _
    · apply Decides.ofBool
      simp only [List.all_eq_true, antiSubOK_iff]

/-! ## T.2.4.1 -/

/-- The anchor is within the solid of a Primary Structure tube: within its radius of a
point of its centreline. -/
def InPrimaryP (d : Design) (p : Vec3) : Prop :=
  ∃ m ∈ d.members, primaryRoles.contains m.role ∧ 0 ≤ (m.r : ℝ) ∧
    ∃ s ∈ m.segments, ∃ q ∈ pieceSet d s,
      (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 + (p.z - q.z) ^ 2 ≤ (m.r : ℝ) ^ 2

def T_2_4_1.Spec (d : Design) : Prop := ∀ a ∈ beltAnchors d, InPrimaryP d a.at_

theorem inPrimary_yes (d : Design) (p : Vec3) (h : inPrimary d p = true) : InPrimaryP d p := by
  simp only [inPrimary, List.any_eq_true, List.mem_filter] at h
  obtain ⟨m, ⟨hm, hrole⟩, hin⟩ := h
  simp only [inTubeSolid, List.any_eq_true] at hin
  obtain ⟨s, hs, hseg⟩ := hin
  cases s with
  | arc i v j => simp at hseg
  | line i j =>
    simp only [decide_eq_true_eq] at hseg
    obtain ⟨t0, t1, hr, hd⟩ := hseg
    set t := projT (d.pos i) (d.pos j) p
    refine ⟨m, hm, hrole, by exact_mod_cast hr, .line i j, hs,
      ⟨(d.pos i).x + t * ((d.pos j).x - (d.pos i).x), (d.pos i).y + t * ((d.pos j).y - (d.pos i).y),
       (d.pos i).z + t * ((d.pos j).z - (d.pos i).z)⟩, ⟨t, by exact_mod_cast t0, by exact_mod_cast t1, ?_⟩, ?_⟩
    · ext <;> simp [RV.smul, Segment.a, Segment.b, Segment.start, Segment.stop]
    · have : ((dist2 p (lerp (d.pos i) (d.pos j) t) : ℚ) : ℝ) ≤ ((m.r * m.r : ℚ) : ℝ) := by exact_mod_cast hd
      simp only [dist2, lerp] at this
      push_cast at this ⊢
      nlinarith [this]

theorem T_2_4_1.decides (d : Design) : Decides (T_2_4_1.decide d) (T_2_4_1.Spec d) := by
  show Decides (if (beltAnchors d).isEmpty then .unknown
    else (Tri.ofBool ((beltAnchors d).all fun a => inPrimary d a.at_)).onlyYes) _
  split
  · exact Decides.unknown _
  · refine ⟨fun hy a ha => ?_, fun hn => by
      cases hb : (beltAnchors d).all fun a => inPrimary d a.at_ <;> simp_all [Tri.ofBool, Tri.onlyYes]⟩
    have hy := onlyYes_eq_yes hy
    have hall : ((beltAnchors d).all fun a => inPrimary d a.at_) = true := by
      cases hb : (beltAnchors d).all fun a => inPrimary d a.at_ <;> simp_all [Tri.ofBool]
    exact inPrimary_yes d a.at_ (List.all_eq_true.mp hall a ha)

end Chassis
