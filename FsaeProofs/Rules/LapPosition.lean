import ChassisProofs.Rules.Jacking

/-! # T.2.5.4.b: statement and proof -/

namespace Chassis

/-- Where the seat back (tangent to the rear of the hip and shoulder circles) meets the
seat bottom z = hip − 100. -/
noncomputable def junctionXR (t : DriverTemplate) : ℝ :=
  (t.hip.x : ℝ) - 100 * ((backVec t).1 + Real.sqrt (((backVec t).1 : ℝ) ^ 2 + ((backVec t).2 : ℝ) ^ 2)) /
    (backVec t).2

/-- The junction lies 100 mm rearward of the hip–shoulder line (so on the tangent line). -/
theorem junction_on_back (t : DriverTemplate) (h : (0 : ℝ) < (backVec t).2) :
    (junctionXR t - t.hip.x) * (backVec t).2 - ((seatBottomZ t : ℝ) - t.hip.z) * (backVec t).1 =
      -100 * Real.sqrt (((backVec t).1 : ℝ) ^ 2 + ((backVec t).2 : ℝ) ^ 2) := by
  unfold junctionXR seatBottomZ
  push_cast
  field_simp
  ring

theorem le_hundred_sqrt {c S : ℝ} (hS : 0 ≤ S) : c ≤ 100 * S ↔ c ≤ 0 ∨ c ^ 2 ≤ 10000 * S ^ 2 := by
  constructor
  · intro h
    by_cases hc : c ≤ 0
    · exact Or.inl hc
    · right; push_neg at hc; nlinarith
  · rintro (h | h)
    · linarith
    · by_contra hc; push_neg at hc; nlinarith

theorem hundred_sqrt_le {e S : ℝ} (hS : 0 ≤ S) : 100 * S ≤ e ↔ 0 ≤ e ∧ 10000 * S ^ 2 ≤ e ^ 2 := by
  constructor
  · intro h; exact ⟨by linarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩; by_contra hc; push_neg at hc; nlinarith

theorem junctionOK_iff (t : DriverTemplate) (a : Vec3) (hb : (0 : ℚ) < (backVec t).2) :
    junctionOK t a = true ↔
      0 ≤ (lapCrossX t a : ℝ) - junctionXR t ∧ (lapCrossX t a : ℝ) - junctionXR t ≤ 75 := by
  have hb' : (0 : ℝ) < (backVec t).2 := by exact_mod_cast hb
  set S := Real.sqrt (((backVec t).1 : ℝ) ^ 2 + ((backVec t).2 : ℝ) ^ 2) with hSdef
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = ((backVec t).1 : ℝ) ^ 2 + ((backVec t).2 : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hdiff : (lapCrossX t a : ℝ) - junctionXR t = (lapDelta t a : ℝ) + 100 * S / (backVec t).2 := by
    unfold junctionXR lapDelta
    push_cast
    field_simp
    ring
  rw [hdiff]
  unfold junctionOK
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have eL : ((backL2 t : ℚ) : ℝ) = S ^ 2 := by rw [hS2]; simp [backL2]
  -- 0 ≤ Δ + 100 S / b_z  ⇔  −Δ b_z ≤ 100 S
  have k1 : (0 : ℝ) ≤ (lapDelta t a : ℝ) + 100 * S / (backVec t).2 ↔
      -(lapDelta t a : ℝ) * (backVec t).2 ≤ 100 * S := by
    rw [show (lapDelta t a : ℝ) + 100 * S / (backVec t).2 = ((lapDelta t a : ℝ) * (backVec t).2 + 100 * S) /
      (backVec t).2 by field_simp, le_div_iff₀ hb']
    constructor <;> intro h <;> linarith
  have k2 : (lapDelta t a : ℝ) + 100 * S / (backVec t).2 ≤ 75 ↔
      100 * S ≤ (75 - (lapDelta t a : ℝ)) * (backVec t).2 := by
    rw [show (lapDelta t a : ℝ) + 100 * S / (backVec t).2 = ((lapDelta t a : ℝ) * (backVec t).2 + 100 * S) /
      (backVec t).2 by field_simp, div_le_iff₀ hb']
    constructor <;> intro h <;> linarith
  rw [k1, k2, le_hundred_sqrt hS, hundred_sqrt_le hS]
  have c1 : ((-lapDelta t a * (backVec t).2 : ℚ) : ℝ) = -(lapDelta t a : ℝ) * (backVec t).2 := by push_cast; ring
  have c2 : (((75 - lapDelta t a) * (backVec t).2 : ℚ) : ℝ) = (75 - (lapDelta t a : ℝ)) * (backVec t).2 := by
    push_cast; ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · left; rw [← c1]; exact_mod_cast h1
      · right; rw [← c1, ← eL]; exact_mod_cast h1
    · rw [← c2]; exact_mod_cast h2
    · rw [← c2, ← eL]; exact_mod_cast h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · left; rw [← c1] at h1; exact_mod_cast h1
      · right; rw [← c1, ← eL] at h1; exact_mod_cast h1
    · rw [← c2] at h2; exact_mod_cast h2
    · rw [← c2, ← eL] at h3; exact_mod_cast h3

def T_2_5_4_b.Spec (d : Design) : Prop :=
  match d.driverTemplate with
  | none => True
  | some t => UprightP t → (0 : ℚ) < (backVec t).2 → (∀ a ∈ lapAnchors d, t.hip.z ≠ a.at_.z) →
      ∀ a ∈ lapAnchors d, 0 ≤ (lapCrossX t a.at_ : ℝ) - junctionXR t ∧ (lapCrossX t a.at_ : ℝ) - junctionXR t ≤ 75

theorem T_2_5_4_b.decides (d : Design) : Decides (T_2_5_4_b.decide d) (T_2_5_4_b.Spec d) := by
  show Decides (match d.driverTemplate with
    | none => .unknown
    | some t =>
      if !nondegenerate (backVec t) || (lapAnchors d).isEmpty then .unknown
      else if isUpright t then
        (if junctionWellPosed d t then Tri.ofBool ((lapAnchors d).all fun a => junctionOK t a.at_) else .unknown)
      else .yes) _
  unfold T_2_5_4_b.Spec
  rcases d.driverTemplate with _ | t
  · exact Decides.unknown _
  · show Decides (if !nondegenerate (backVec t) || (lapAnchors d).isEmpty then .unknown
      else if isUpright t then
        (if junctionWellPosed d t then Tri.ofBool ((lapAnchors d).all fun a => junctionOK t a.at_) else .unknown)
      else .yes) _
    split
    · exact Decides.unknown _
    · rename_i hg
      have hnd : nondegenerate (backVec t) = true := by simp_all
      have hu := inclAtMost30_iff (nondeg_ne hnd)
      split
      · rename_i hup
        split
        · rename_i hwp
          have hwp' := hwp
          simp only [junctionWellPosed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hwp'
          apply Decides.ofBool
          simp only [List.all_eq_true, junctionOK_iff _ _ hwp'.1]
          exact ⟨fun h _ _ _ => h, fun h => h (hu.mp hup) hwp'.1 hwp'.2⟩
        · exact Decides.unknown _
      · rename_i hup
        exact ⟨fun _ hp => absurd (hu.mpr hp) hup, (fun e => nomatch e)⟩

end Chassis
