import ChassisProofs.Rules.Fuel

/-! # V.1.1.a/b, F.8.6.1: statements and proofs -/

namespace Chassis

/-- A point of box `b` lies in tyre `w`'s open plan rectangle, above the wheel centre. -/
def OverTyreP (b : Box) (w : Wheel) : Prop :=
  ∃ x y z : ℝ, InBoxR b x y z ∧ ((w.center.x - w.radius : ℚ) : ℝ) < x ∧ x < ((w.center.x + w.radius : ℚ) : ℝ) ∧
    ((w.center.y - w.width / 2 : ℚ) : ℝ) < y ∧ y < ((w.center.y + w.width / 2 : ℚ) : ℝ) ∧ (w.center.z : ℝ) < z

theorem overTyre_iff (b : Box) (w : Wheel) : overTyre b w = true ↔ OverTyreP b w := by
  unfold overTyre OverTyreP
  simp only [Bool.and_eq_true, meets_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨x, x1, x2, x3, x4⟩, ⟨y, y1, y2, y3, y4⟩⟩, hz, hc⟩
    have hz' : (b.lo.z : ℝ) ≤ b.hi.z := by exact_mod_cast hz
    have hc' : (w.center.z : ℝ) < b.hi.z := by exact_mod_cast hc
    exact ⟨x, y, b.hi.z, ⟨x1, x2, y1, y2, hz', le_refl _⟩, x3, x4, y3, y4, hc'⟩
  · rintro ⟨x, y, z, ⟨x1, x2, y1, y2, z1, z2⟩, x3, x4, y3, y4, hz⟩
    exact ⟨⟨⟨x, x1, x2, x3, x4⟩, ⟨y, y1, y2, y3, y4⟩⟩, by exact_mod_cast le_trans z1 z2,
      by exact_mod_cast lt_of_lt_of_le hz z2⟩

def V_1_1_a.Spec (d : Design) : Prop := ∀ b ∈ d.boxes, ∀ w ∈ d.wheels, ¬ OverTyreP b w

theorem V_1_1_a.decides (d : Design) : Decides (V_1_1_a.decide d) (V_1_1_a.Spec d) := by
  show Decides (if d.wheels.isEmpty then .unknown
    else Tri.ofBool (d.boxes.all fun b => d.wheels.all fun w => !overTyre b w)) _
  split
  · exact Decides.unknown _
  · apply Decides.ofBool
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, V_1_1_a.Spec, ← overTyre_iff]
    simp

/-- A point of the box's side-view rectangle lies in the tyre's open side-view disc. -/
def SideDiscP (b : Box) (w : Wheel) : Prop :=
  ∃ x z : ℝ, (b.lo.x : ℝ) ≤ x ∧ x ≤ b.hi.x ∧ (b.lo.z : ℝ) ≤ z ∧ z ≤ b.hi.z ∧
    (x - w.center.x) ^ 2 + (z - w.center.z) ^ 2 < (w.radius : ℝ) ^ 2

theorem sideOverlap_iff (b : Box) (w : Wheel) : sideOverlap b w = true ↔ SideDiscP b w := by
  unfold sideOverlap SideDiscP
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hx, hz, hlt⟩
    obtain ⟨s, t, s1, s2, t1, t2, es⟩ := gapR_attained (a := (b.lo.x : ℝ)) (b := b.hi.x) (c := w.center.x)
      (d := w.center.x) (by exact_mod_cast hx) (le_refl _)
    obtain ⟨u, v, u1, u2, v1, v2, eu⟩ := gapR_attained (a := (b.lo.z : ℝ)) (b := b.hi.z) (c := w.center.z)
      (d := w.center.z) (by exact_mod_cast hz) (le_refl _)
    have ht : t = w.center.x := le_antisymm t2 t1
    have hv : v = w.center.z := le_antisymm v2 v1
    refine ⟨s, u, s1, s2, u1, u2, ?_⟩
    have hlt' : (((gap b.lo.x b.hi.x w.center.x w.center.x ^ 2 + gap b.lo.z b.hi.z w.center.z w.center.z ^ 2 : ℚ)) : ℝ)
        < ((w.radius ^ 2 : ℚ) : ℝ) := by exact_mod_cast hlt
    push_cast [gap_cast] at hlt'
    rw [ht] at es; rw [hv] at eu
    linarith
  · rintro ⟨x, z, x1, x2, z1, z2, h⟩
    have gx := gapR_le x1 x2 (le_refl (w.center.x : ℝ)) (le_refl _)
    have gz := gapR_le z1 z2 (le_refl (w.center.z : ℝ)) (le_refl _)
    refine ⟨by exact_mod_cast le_trans x1 x2, by exact_mod_cast le_trans z1 z2, ?_⟩
    have : (((gap b.lo.x b.hi.x w.center.x w.center.x ^ 2 + gap b.lo.z b.hi.z w.center.z w.center.z ^ 2 : ℚ)) : ℝ)
        < ((w.radius ^ 2 : ℚ) : ℝ) := by
      push_cast [gap_cast]; linarith
    exact_mod_cast this

def OutboardP (b : Box) (w : Wheel) : Prop :=
  if 0 ≤ w.center.y then b.lo.y ≤ b.hi.y ∧ w.center.y + w.width / 2 < b.hi.y
  else b.lo.y ≤ b.hi.y ∧ b.lo.y < w.center.y - w.width / 2

theorem outboardOf_iff (b : Box) (w : Wheel) : outboardOf b w = true ↔ OutboardP b w := by
  unfold outboardOf OutboardP
  split <;> simp

def V_1_1_b.Spec (d : Design) : Prop := ∀ b ∈ d.boxes, ∀ w ∈ d.wheels, ¬ (OutboardP b w ∧ SideDiscP b w)

theorem V_1_1_b.decides (d : Design) : Decides (V_1_1_b.decide d) (V_1_1_b.Spec d) := by
  show Decides (if d.wheels.isEmpty then .unknown
    else Tri.ofBool (d.boxes.all fun b => d.wheels.all fun w => !(outboardOf b w && sideOverlap b w))) _
  split
  · exact Decides.unknown _
  · apply Decides.ofBool
    simp only [List.all_eq_true, V_1_1_b.Spec, ← outboardOf_iff, ← sideOverlap_iff]
    constructor
    · intro h b hb w hw ⟨h1, h2⟩
      have := h b hb w hw
      simp [h1, h2] at this
    · intro h b hb w hw
      cases h1 : outboardOf b w <;> cases h2 : sideOverlap b w <;> simp_all

def AheadP (front : ℚ) (lo hi : Vec3) : Prop := lo.x ≤ hi.x ∧ front < hi.x

/-- Nothing but the attenuator or bodywork (and the plate itself) reaches forward of the plate's front face. -/
def F_8_6_1.Spec (d : Design) : Prop :=
  match d.part? .antiIntrusionPlate with
  | some pl =>
    (∀ p ∈ d.parts.filter (fun p => p.role != .impactAttenuator && p.role != .bodywork &&
        p.role != .antiIntrusionPlate), ¬ AheadP pl.max.x p.min p.max) ∧
    (∀ q ∈ d.points, ¬ AheadP pl.max.x q.at_ q.at_)
  | none => True

theorem F_8_6_1.decides (d : Design) : Decides (F_8_6_1.decide d) (F_8_6_1.Spec d) := by
  show Decides (match d.part? .antiIntrusionPlate with
    | some pl => Tri.ofBool ((d.parts.filter fun p => p.role != .impactAttenuator && p.role != .bodywork &&
        p.role != .antiIntrusionPlate).all fun p => !aheadOf pl.max.x ⟨p.name, p.min, p.max⟩) |>.and
        (Tri.ofBool (d.points.all fun q => !aheadOf pl.max.x ⟨q.name, q.at_, q.at_⟩))
    | none => .unknown) _
  unfold F_8_6_1.Spec
  rcases d.part? .antiIntrusionPlate with _ | pl
  · exact Decides.unknown _
  · refine Decides.and (Decides.ofBool ?_) (Decides.ofBool ?_)
    · simp only [List.all_eq_true, aheadOf, AheadP, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    · simp only [List.all_eq_true, aheadOf, AheadP, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]

end Chassis
