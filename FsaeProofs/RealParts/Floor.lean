import FsaeProofs.RealParts.Lines

/-! # Real parts: T.1.7.2, whose pass and fail are carried separately -/

namespace Fsae

variable {d₂ d₁ : Design}

def floorUse : Uses := [(.floorCloseout, .solid), (.firewall, .extent), (.seat, .extent), (.antiIntrusionPlate, .extent)]

/-- A pass on the filled boxes holds for the floor that contains them. The filled boxes are taken as pieces of the floor, since the rule asks
for floor that is itself below the seat. -/
theorem T_1_7_2.carry (h : Easier floorUse d₂ d₁) (hf : ∀ f ∈ floors d₁, f ∈ floors d₂) (H : T_1_7_2.Spec d₁) : T_1_7_2.Spec d₂ := by
  obtain ⟨seat, pedals, plate, h1, h2, h3, w, h4, h5, h6⟩ := H
  have e1 : ∀ a b, sideEdges d₂ a b = sideEdges d₁ a b := fun a b => by rw [h.rest]; rfl
  have e2 : floorArea d₂ plate w = floorArea d₁ plate w := by unfold floorArea; simp only [e1]
  refine ⟨seat, pedals, plate, by rw [h.part_kept .seat (kept_use (by decide))]; exact h1,
    by rw [h.part_kept .pedalBox (kept_pedal _)]; exact h2, by rw [h.part_kept .antiIntrusionPlate (kept_use (by decide))]; exact h3, w,
    closers_grow h (by decide) (h.with_kept .firewall (kept_use (by decide))) h4, by rw [e1]; exact h5, fun x y hxy => ?_⟩
  rw [e2] at hxy
  obtain ⟨f, hfm, hu⟩ := h6 x y hxy
  obtain ⟨a, b⟩ := List.mem_filter.mp hfm
  exact ⟨f, List.mem_filter.mpr ⟨hf f a, b⟩, hu⟩

/-- A hole in the cover boxes is a hole in the floor. -/
theorem T_1_7_2.carry_no (h : Easier floorUse d₂ d₁) (hno : T_1_7_2.decide d₂ = .no) : ¬ T_1_7_2.Spec d₁ := by
  rintro ⟨seat, pedals, plate, h1, h2, h3, w, h4, h5, h6⟩
  have k1 : d₂.part? .seat = some seat := by rw [h.part_kept .seat (kept_use (by decide))]; exact h1
  have k2 : d₂.part? .pedalBox = some pedals := by rw [h.part_kept .pedalBox (kept_pedal _)]; exact h2
  have k3 : d₂.part? .antiIntrusionPlate = some plate := by rw [h.part_kept .antiIntrusionPlate (kept_use (by decide))]; exact h3
  have hw := closers_grow h (by decide) (h.with_kept .firewall (kept_use (by decide))) h4
  have e1 : ∀ a b, sideEdges d₂ a b = sideEdges d₁ a b := fun a b => by rw [h.rest]; rfl
  have e2 : floorArea d₂ plate w = floorArea d₁ plate w := by unfold floorArea; simp only [e1]
  have hno' : floorExtentTri d₂ = .no := hno
  unfold floorExtentTri at hno'
  rw [k1, k2, k3] at hno'
  dsimp only at hno'
  split at hno'
  · exact nomatch hno'
  · have dec : Decides (Tri.any (closers d₂ seat) (extentTri d₂ seat pedals plate))
        (∃ v ∈ closers d₂ seat, extentTri d₂ seat pedals plate v ≠ .no) :=
      Decides.any fun v _ => ⟨fun e => by rw [e]; decide, fun e hne => hne e⟩
    have hext : extentTri d₂ seat pedals plate w = .no := by
      by_contra hne; exact dec.no hno' ⟨w, hw, hne⟩
    unfold extentTri at hext
    split_ifs at hext with a b c
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp c
    obtain ⟨hin, hout⟩ := holeIn_spec hp
    rw [e2] at hin
    obtain ⟨f, hfm, ⟨⟨u1, u2⟩, u3, u4⟩⟩ := h6 _ _ hin
    obtain ⟨g, hg, hi⟩ := h.grow (r := .floorCloseout) (by decide) (List.mem_filter.mp hfm).1
    have cc := fun {a b : ℚ} (h : a ≤ b) => (by exact_mod_cast h : (a : ℝ) ≤ b)
    exact hout g hg ⟨⟨(cc hi.x1).trans u1, u2.trans (cc hi.x2)⟩, (cc hi.y1).trans u3, u4.trans (cc hi.y2)⟩

end Fsae
