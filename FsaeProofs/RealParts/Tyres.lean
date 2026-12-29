import FsaeProofs.RealParts.Basic
import FsaeProofs.Rules.Ground
import FsaeProofs.Rules.Steering

/-! # Real parts: tyre zones, ground, steering and the cockpit templates -/

namespace Fsae

/-! ## Tyres, ground and envelope -/

variable {d₂ d₁ : Design} {us : Uses}

theorem Easier.box (h : Easier us d₂ d₁) (hs : ∀ r, useOf us r ≠ .solid) {b : Box} (hb : b ∈ d₂.boxes) :
    ∃ c ∈ d₁.boxes, ∀ x y z, InBoxR b x y z → InBoxR c x y z := by
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨q, hq, hw⟩ := h.down p hp (hs _)
    exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩), fun x y z => hw.inR⟩
  · rw [h.rest] at hb
    exact ⟨b, List.mem_append_right _ hb, fun _ _ _ => id⟩

theorem V_1_1_a.carry (h : Easier [] d₂ d₁) (H : V_1_1_a.Spec d₁) : V_1_1_a.Spec d₂ := by
  intro b hb w hw ⟨x, y, z, hin, hr⟩
  obtain ⟨c, hc, hbc⟩ := h.box useOf_nil hb
  rw [h.rest] at hw
  exact H c hc w hw ⟨x, y, z, hbc _ _ _ hin, hr⟩

theorem V_1_1_c.carry (h : Easier [] d₂ d₁) (H : V_1_1_c.Spec d₁) : V_1_1_c.Spec d₂ := by
  intro b hb w hw ⟨x, y, z, hin, hr⟩
  obtain ⟨c, hc, hbc⟩ := h.box useOf_nil hb
  rw [h.rest] at hw
  exact H c hc w hw ⟨x, y, z, hbc _ _ _ hin, hr⟩

theorem V_1_4_1.carry (h : Easier [] d₂ d₁) (H : V_1_4_1.Spec d₁) : V_1_4_1.Spec d₂ := by
  have e1 : ground? d₂ = ground? d₁ := by rw [h.rest]; rfl
  have e2 : travelCorners? d₂ = travelCorners? d₁ := by rw [h.rest]; rfl
  unfold V_1_4_1.Spec at H ⊢
  rw [e1, e2]
  split at H
  · intro a b c hf
    exact h.clear (fun _ _ _ => rfl) (fun p _ => useOf_nil _) (H a b c hf)
  · exact H.elim

theorem V_3_2_4_a.carry (h : Easier [] d₂ d₁) (H : V_3_2_4_a.Spec d₁) : V_3_2_4_a.Spec d₂ := by
  obtain ⟨h1, h2⟩ := H
  have e : d₂.wheels = d₁.wheels := by rw [h.rest]
  refine ⟨by rw [e]; exact h1, fun w hw => ?_⟩
  rw [e] at hw
  obtain ⟨sc, hsc, hc⟩ := h2 w hw
  exact ⟨sc, by rw [h.rest]; exact hsc, h.clear (fun _ _ _ => rfl) (fun p _ => useOf_nil _) hc⟩

theorem T_1_1.carry (h : Easier [] d₂ d₁) (H : T_1_1.Spec d₁) : T_1_1.Spec d₂ := by
  obtain ⟨x0, zf, h1, h2, h3⟩ := H
  refine ⟨x0, zf, by rw [h.rest]; exact h1, by rw [h.rest]; exact h2, fun a ha => ?_⟩
  exact h.clear (fun p q hw => by simp only [t11Keep, hw.role]) (fun p _ => useOf_nil _) (h3 a ha)

theorem T_1_2.carry (h : Easier [] d₂ d₁) (H : T_1_2.Spec d₁) : T_1_2.Spec d₂ := by
  have e1 : d₂.steeringWheel = d₁.steeringWheel := by rw [h.rest]
  have e2 := h.part_kept .pedalBox (kept_pedal _)
  have cl : ∀ {S}, Clear d₁ (fun _ => true) S → Clear d₂ (fun _ => true) S := fun H =>
    h.clear (fun _ _ _ => rfl) (fun p _ => useOf_nil _) H
  have steps : ∀ l, T12Steps d₁ l → T12Steps d₂ l := by
    intro l
    induction l with
    | nil => exact fun _ => trivial
    | cons p t ih =>
      cases t with
      | nil => exact fun _ => trivial
      | cons q r => exact fun ⟨a, b⟩ => ⟨fun s hs t h0 h1 => cl (a s hs t h0 h1), ih b⟩
  unfold T_1_2.Spec at H ⊢
  rw [e1, e2]
  split at H
  · obtain ⟨p0, rest, a, b, c, e, f⟩ := H
    refine ⟨p0, rest, a, fun s hs => ?_, c, fun s hs t ht => cl (e s hs t ht), steps _ f⟩
    obtain ⟨q, hq, hw⟩ := h.pick (f := (·.role == .steeringColumn)) (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) hs
    exact (b q hq).trans hw.x1
  · exact H.elim

end Fsae
