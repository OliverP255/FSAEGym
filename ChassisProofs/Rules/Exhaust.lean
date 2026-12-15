import ChassisProofs.Rules.Fluids

/-!
# Exhaust protection (IC.7) and thermal protection (T.1.6): statements and proofs

`boxGap2 a b` is the squared closest-point distance between two boxes (exact over ℚ):
an air gap of at least 25 mm is `625 ≤ boxGap2 a b`.
-/

namespace Chassis

/-! ## IC.7.1.1 -/

/-- At least 25 mm of air from `e` to `p`, or `p` is neither flammable, thermally sensitive nor possibly composite. -/
def SepP (e p : Part) : Prop := 625 ≤ boxGap2 e p ∨ (sensitive p = false ∧ maybeComposite p = false)

theorem sep_decides (e p : Part) : Decides (sepTri e p) (SepP e p) := by
  unfold sepTri
  by_cases hg : 625 ≤ boxGap2 e p
  · rw [if_pos (by simp [gap25, hg])]
    exact ⟨fun _ => Or.inl hg, fun h => nomatch h⟩
  · rw [if_neg (by simp [gap25, hg])]
    by_cases hs : sensitive p = true
    · rw [if_pos hs]
      refine ⟨(fun h => nomatch h), fun _ h => ?_⟩
      rcases h with h | h
      · exact hg h
      · rw [hs] at h; exact Bool.noConfusion h.1
    · rw [if_neg hs]
      by_cases hm : maybeComposite p = true
      · rw [if_pos hm]; exact Decides.unknown _
      · rw [if_neg hm]
        exact ⟨fun _ => Or.inr ⟨by simpa using hs, by simpa using hm⟩, fun h => nomatch h⟩

def IC_7_1_1.Spec (d : Design) : Prop := exhausts d ≠ [] ∧ ∀ e ∈ exhausts d, ∀ p ∈ d.parts, SepP e p

theorem IC_7_1_1.decides (d : Design) : Decides (IC_7_1_1.decide d) (IC_7_1_1.Spec d) := by
  show Decides (exhaustSepTri d) _
  unfold exhaustSepTri
  split
  · exact Decides.unknown _
  · rename_i h
    have hne : exhausts d ≠ [] := by simpa using h
    exact (Decides.all fun e _ => Decides.all fun p _ => sep_decides e p).congr ⟨fun q => ⟨hne, q⟩, fun q => q.2⟩

/-! ## T.1.6.3 -/

def T_1_6_3.Spec (d : Design) : Prop :=
  d.parts.filter contactPlace ≠ [] ∧ ∀ pr ∈ heatPairs d, 625 ≤ boxGap2 pr.1 pr.2

theorem T_1_6_3.decides (d : Design) : Decides (T_1_6_3.decide d) (T_1_6_3.Spec d) := by
  show Decides (heatTri d) _
  unfold heatTri
  split
  · exact Decides.unknown _
  · rename_i h
    have hne : d.parts.filter contactPlace ≠ [] := by simpa using h
    exact (Decides.all fun pr _ => Decides.ofBool (by simp [gap25])).congr ⟨fun q => ⟨hne, q⟩, fun q => q.2⟩

/-! ## IC.7.2.3 -/

def IC_7_2_3.Spec (d : Design) : Prop :=
  exhausts d ≠ [] ∧ mainHoopNodes d ≠ [] ∧ ∀ p ∈ exhausts d, ∀ n ∈ mainHoopNodes d, p.max.x ≤ n.x

theorem IC_7_2_3.decides (d : Design) : Decides (IC_7_2_3.decide d) (IC_7_2_3.Spec d) := by
  show Decides (hoopTri d) _
  unfold hoopTri
  split
  · exact Decides.unknown _
  · rename_i h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.isEmpty_eq_false_iff] at h
    split
    · rename_i hall
      simp only [behindHoop, List.all_eq_true, decide_eq_true_eq] at hall
      exact ⟨fun _ => ⟨h.1, h.2, hall⟩, fun h => nomatch h⟩
    · exact Decides.unknown _

/-! ## Evidence -/

def T_1_6_1.Spec (_ : Design) : Prop := True
def IC_7_2_1.Spec (_ : Design) : Prop := True
def IC_7_2_4.Spec (_ : Design) : Prop := True
def IC_7_3_2.Spec (_ : Design) : Prop := True
def IC_7_4.Spec (_ : Design) : Prop := True
theorem T_1_6_1.decides (d : Design) : Decides (T_1_6_1.decide d) (T_1_6_1.Spec d) := Decides.unknown _
theorem IC_7_2_1.decides (d : Design) : Decides (IC_7_2_1.decide d) (IC_7_2_1.Spec d) := Decides.unknown _
theorem IC_7_2_4.decides (d : Design) : Decides (IC_7_2_4.decide d) (IC_7_2_4.Spec d) := Decides.unknown _
theorem IC_7_3_2.decides (d : Design) : Decides (IC_7_3_2.decide d) (IC_7_3_2.Spec d) := Decides.unknown _
theorem IC_7_4.decides (d : Design) : Decides (IC_7_4.decide d) (IC_7_4.Spec d) := Decides.unknown _

end Chassis
