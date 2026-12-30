import FsaeProofs.RealParts.Basic
import FsaeProofs.Rules.SightLines

/-!
# Joined boxes fill the same space

`parts.json` may give a panel as many tiles; the parser joins those that share a whole face. The union does not change, so what is
trusted of the listed boxes (`filled` inside the solid, `cover` around it) holds for the joined ones.
-/

namespace Fsae

/-- The point is in the box. -/
def Box.Holds (b : Box) (v : Vec3) : Prop := ∀ k : Coord, b.lo.on k ≤ v.on k ∧ v.on k ≤ b.hi.on k

/-- The point is in one of the boxes. -/
def InBoxes (bs : List Box) (v : Vec3) : Prop := ∃ b ∈ bs, b.Holds v

theorem Coord.mem_all (k : Coord) : k ∈ Coord.all := by cases k <;> simp [Coord.all]

theorem Vec3.on_put (p : Vec3) (k j : Coord) (c : Rat) : (p.put k c).on j = if j = k then c else p.on j := by
  cases k <;> cases j <;> simp [Vec3.put, Vec3.on]

theorem join2_holds {k : Coord} {a b c : Box} (h : join2 k a b = some c) (v : Vec3) : c.Holds v ↔ a.Holds v ∨ b.Holds v := by
  unfold join2 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨same, h1, h2⟩ := hc
    have same : ∀ j, j ≠ k → a.lo.on j = b.lo.on j ∧ a.hi.on j = b.hi.on j := fun j hj =>
      (same j (Coord.mem_all j)).resolve_left hj
    cases h
    unfold Box.Holds
    simp only [Vec3.on_put]
    constructor
    · intro H
      by_cases hv : v.on k ≤ a.hi.on k
      · refine Or.inl fun j => ?_
        by_cases hj : j = k
        · subst hj; exact ⟨(H j).1, hv⟩
        · have := H j; rw [ite_eq_right hj] at this; exact this
      · refine Or.inr fun j => ?_
        by_cases hj : j = k
        · subst hj
          have := (H j).2; rw [ite_eq_left rfl] at this
          rcases le_max_iff.mp this with q | q
          · exact absurd q hv
          · exact ⟨h2.trans (le_of_not_ge hv), q⟩
        · have := H j; rw [ite_eq_right hj, (same j hj).1, (same j hj).2] at this; exact this
    · rintro (H | H) j
      · by_cases hj : j = k
        · subst hj; rw [ite_eq_left rfl]; exact ⟨(H j).1, (H j).2.trans (le_max_left _ _)⟩
        · rw [ite_eq_right hj]; exact H j
      · by_cases hj : j = k
        · subst hj; rw [ite_eq_left rfl]; exact ⟨h1.trans (H j).1, (H j).2.trans (le_max_right _ _)⟩
        · rw [ite_eq_right hj, (same j hj).1, (same j hj).2]; exact H j
  · cases h

theorem InBoxes.cons {b : Box} {bs : List Box} {v : Vec3} : InBoxes (b :: bs) v ↔ b.Holds v ∨ InBoxes bs v := by
  simp [InBoxes]

theorem joinRun_within (k : Coord) (bs : List Box) (v : Vec3) : InBoxes (joinRun k bs) v ↔ InBoxes bs v := by
  fun_induction joinRun k bs with
  | case1 => rfl
  | case2 => rfl
  | case3 a b rest c hc ih => rw [ih, InBoxes.cons, InBoxes.cons, InBoxes.cons, join2_holds hc, or_assoc]
  | case4 a b rest hc ih => rw [InBoxes.cons, ih, InBoxes.cons, InBoxes.cons, InBoxes.cons]

theorem joinAlong_within (bs : List Box) (k : Coord) (v : Vec3) : InBoxes (joinAlong bs k) v ↔ InBoxes bs v := by
  unfold joinAlong
  rw [joinRun_within]
  unfold InBoxes
  simp only [List.mem_map, List.mem_mergeSort]
  constructor
  · rintro ⟨b, ⟨p, ⟨a, ha, rfl⟩, rfl⟩, hv⟩; exact ⟨a, ha, hv⟩
  · rintro ⟨b, hb, hv⟩; exact ⟨b, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, hv⟩

theorem joinAll_within (ks : List Coord) (bs : List Box) (v : Vec3) : InBoxes (ks.foldl joinAlong bs) v ↔ InBoxes bs v := by
  induction ks generalizing bs with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, ih, joinAlong_within]

/-- **The joined boxes hold exactly the points of the listed ones.** -/
theorem joinBoxes_within (bs : List Box) (v : Vec3) : InBoxes (joinBoxes bs) v ↔ InBoxes bs v := by
  unfold joinBoxes
  have key : ∀ (os : List (List Coord)) (best : List Box), (InBoxes best v ↔ InBoxes bs v) →
      (InBoxes (os.foldl (fun best o => let c := (o ++ o).foldl joinAlong bs; if c.length < best.length then c else best) best) v ↔
        InBoxes bs v) := by
    intro os
    induction os with
    | nil => exact fun _ h => h
    | cons o os ih =>
      intro best h
      rw [List.foldl_cons]
      refine ih _ ?_
      dsimp only
      split
      · exact joinAll_within _ _ _
      · exact h
  exact key _ _ Iff.rfl

/-! ## Largest boxes -/

theorem fillsBox_sound {bs : List Box} {c : Box} (h : fillsBox bs c = true) (q : Pt) (hq : InBoxP c q) : ∃ b ∈ bs, InBoxP b q := by
  unfold fillsBox at h
  rcases minusAll_sound q (bs.filter _) [c] ⟨c, List.mem_singleton.mpr rfl, hq⟩ with ⟨b, hb, hbq⟩ | ⟨b, hb, _⟩
  · exact ⟨b, (List.mem_filter.mp hb).1, hbq⟩
  · rw [List.isEmpty_iff.mp h] at hb
    exact absurd hb List.not_mem_nil

theorem dropCovered_same (q : Pt) (l kept : List Box) : (∃ b ∈ dropCovered kept l, InBoxP b q) ↔ ∃ b ∈ kept ++ l, InBoxP b q := by
  induction l generalizing kept with
  | nil => rw [dropCovered, List.append_nil]
  | cons a l ih =>
    rw [dropCovered]
    split
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨b, hb, hq⟩
        exact ⟨b, (List.mem_append.mp hb).elim (List.mem_append_left _) fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h), hq⟩
      · rintro ⟨b, hb, hq⟩
        rcases List.mem_append.mp hb with hb | hb
        · exact ⟨b, List.mem_append_left _ hb, hq⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact fillsBox_sound h q hq
          · exact ⟨b, List.mem_append_right _ hb, hq⟩
    · rw [ih]
      constructor
      · rintro ⟨b, hb, hq⟩
        refine ⟨b, ?_, hq⟩
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
        tauto
      · rintro ⟨b, hb, hq⟩
        refine ⟨b, ?_, hq⟩
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hb ⊢
        tauto

/-- **The large boxes hold exactly the points of the listed ones.** -/
theorem growBoxes_same (bs : List Box) (q : Pt) : (∃ b ∈ growBoxes bs, InBoxP b q) ↔ ∃ b ∈ bs, InBoxP b q := by
  unfold growBoxes
  split
  · exact Iff.rfl
  · dsimp only
    rw [dropCovered_same]
    constructor
    · rintro ⟨b, hb, hq⟩
      rw [List.nil_append, List.mem_mergeSort] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact fillsBox_sound (List.mem_filter.mp hb).2 q hq
      · exact ⟨b, hb, hq⟩
    · rintro ⟨b, hb, hq⟩
      exact ⟨b, by rw [List.nil_append, List.mem_mergeSort]; exact List.mem_append_right _ hb, hq⟩

/-! ## The index of cover boxes -/

/-- Looking a point up through the index gives what the search of the whole cover gives, whatever the index holds. -/
theorem inCover_eq (g : ℚ) (cover : List Box) (ix : CoverIndex) (v : Vec3) :
    inCover g cover cover.toArray ix v = cover.any (boxInside g (pointBox "" v)) := by
  have key : ∀ l : List ℕ, l.any (fun i => match cover.toArray[i]? with | some b => boxInside g (pointBox "" v) b | none => false) = true →
      cover.any (boxInside g (pointBox "" v)) = true := by
    intro l h
    obtain ⟨i, _, hi⟩ := List.any_eq_true.mp h
    split at hi
    · rename_i b hb
      rw [List.getElem?_toArray] at hb
      exact List.any_eq_true.mpr ⟨b, List.mem_of_getElem? hb, hi⟩
    · exact Bool.noConfusion hi
  unfold inCover
  dsimp only
  rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true]
  exact ⟨fun h => h.elim (fun h => h.elim (key _) (key _)) id, Or.inr⟩

end Fsae
