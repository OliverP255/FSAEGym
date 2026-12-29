import FsaeProofs.RealParts.Basic
import FsaeProofs.Rules.Envelope
import FsaeProofs.Rules.Brakes
import FsaeProofs.Rules.Packaging

/-! # Real parts: heights and distances -/

namespace Fsae

variable {d₂ d₁ : Design} {us : Uses}

/-! ## Heights and distances -/

theorem bottom_carry {b : ℝ} (p q : Part) (hw : InsideOf p q) (hq : b ≤ (q.min.z : ℝ)) : b ≤ (p.min.z : ℝ) :=
  hq.trans (by exact_mod_cast hw.z1)

theorem F_9_1_2.carry (h : Easier [] d₂ d₁) (H : F_9_1_2.Spec d₁) : F_9_1_2.Spec d₂ := by
  intro hne
  have e : structural d₂ = structural d₁ := by rw [h.rest]; rfl
  have e' : bottomR d₂ (structural d₂) = bottomR d₁ (structural d₁) := by rw [h.rest]; rfl
  rw [e']
  exact h.every (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) bottom_carry (H (e ▸ hne))

theorem T_3_1_9.carry (h : Easier [] d₂ d₁) (H : T_3_1_9.Spec d₁) : T_3_1_9.Spec d₂ := by
  intro hne
  have e : structural d₂ = structural d₁ := by rw [h.rest]; rfl
  have e' : bottomR d₂ (structural d₂) = bottomR d₁ (structural d₁) := by rw [h.rest]; rfl
  rw [e']
  exact h.every (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) bottom_carry (H (e ▸ hne))

theorem T_9_2_1.carry (h : Easier [] d₂ d₁) (H : T_9_2_1.Spec d₁) : T_9_2_1.Spec d₂ := by
  intro hne
  have e : d₂.withRole .shoulderHarnessBar = d₁.withRole .shoulderHarnessBar := by rw [h.rest]; rfl
  have e' : bottomR d₂ (d₂.withRole .shoulderHarnessBar) = bottomR d₁ (d₁.withRole .shoulderHarnessBar) := by rw [h.rest]; rfl
  rw [e']
  exact h.every (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _)
    (fun p q hw hq => lt_of_le_of_lt (by exact_mod_cast hw.z2) hq) (H (e ▸ hne))

theorem IC_2_2_2.carry (h : Easier [] d₂ d₁) (H : IC_2_2_2.Spec d₁) : IC_2_2_2.Spec d₂ :=
  h.every (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) (fun _ _ hw hq => ge_trans hw.z1 hq) H

theorem IC_1_2.carry (h : Easier [] d₂ d₁) (H : IC_1_2.Spec d₁) : IC_1_2.Spec d₂ := by
  intro h1 h2 p hp px py pz
  have e1 : mainHoops d₂ = mainHoops d₁ := by rw [h.rest]; rfl
  have e2 : wheelsAlongY d₂ = wheelsAlongY d₁ := by rw [h.rest]; rfl
  have e3 : SideEnv d₂ = SideEnv d₁ := by rw [h.rest]; rfl
  have e4 : FrontEnv d₂ = FrontEnv d₁ := by rw [h.rest]; rfl
  obtain ⟨q, hq, hw⟩ := h.pick (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) hp
  obtain ⟨a, b⟩ := H (e1 ▸ h1) (e2 ▸ h2) q hq (hw.x1.trans (px.trans hw.x2)) (hw.y1.trans (py.trans hw.y2)) (hw.z1.trans (pz.trans hw.z2))
  have c := fun {a b : ℚ} (h : a ≤ b) => (by exact_mod_cast h : (a : ℝ) ≤ b)
  rw [e3, e4]
  exact ⟨fun u v u1 u2 v1 v2 => a u v ((c hw.x1).trans u1) (u2.trans (c hw.x2)) ((c hw.z1).trans v1) (v2.trans (c hw.z2)),
    fun u v u1 u2 v1 v2 => b u v ((c hw.y1).trans u1) (u2.trans (c hw.y2)) ((c hw.z1).trans v1) (v2.trans (c hw.z2))⟩

theorem T_1_6_3.carry (h : Easier [] d₂ d₁) (H : T_1_6_3.Spec d₁) : T_1_6_3.Spec d₂ := by
  obtain ⟨h1, h2⟩ := H
  refine ⟨h.ne (fun _ _ _ => rfl) (fun p _ => useOf_nil _) h1, fun pr hpr => ?_⟩
  simp only [heatPairs, List.mem_flatMap, List.mem_map] at hpr
  obtain ⟨a, ha, b, hb, rfl⟩ := hpr
  obtain ⟨a', ha', hwa⟩ := h.pick (fun p q hw => by simp only [heatSource, hw.role, hw.catchSystem]) (fun p _ => useOf_nil _) ha
  obtain ⟨b', hb', hwb⟩ := h.pick (fun p q hw => by simp only [contactPlace, hw.role]) (fun p _ => useOf_nil _) hb
  refine (h2 (a', b') ?_).trans (hwa.gap2 hwb)
  simp only [heatPairs, List.mem_flatMap, List.mem_map]
  exact ⟨a', ha', b', hb', rfl⟩

theorem IC_7_1_1.carry (h : Easier [] d₂ d₁) (H : IC_7_1_1.Spec d₁) : IC_7_1_1.Spec d₂ := by
  obtain ⟨h1, h2⟩ := H
  refine ⟨h.ne (fun _ _ _ => rfl) (fun p _ => useOf_nil _) h1, fun a ha b hb => ?_⟩
  obtain ⟨a', ha', hwa⟩ := h.pick (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) ha
  obtain ⟨b', hb', hwb⟩ := h.down b hb (useOf_nil _)
  rcases h2 a' ha' b' hb' with g | ⟨g1, g2⟩
  · exact Or.inl (g.trans (hwa.gap2 hwb))
  · right
    constructor
    · rw [hwb.same]; exact g1
    · rw [hwb.same]; exact g2

theorem IC_7_2_3.carry (h : Easier [] d₂ d₁) (H : IC_7_2_3.Spec d₁) : IC_7_2_3.Spec d₂ := by
  obtain ⟨h1, h2, h3⟩ := H
  have e : mainHoopNodes d₂ = mainHoopNodes d₁ := by rw [h.rest]; rfl
  refine ⟨h.ne (fun _ _ _ => rfl) (fun p _ => useOf_nil _) h1, by rw [e]; exact h2, ?_⟩
  rw [e]
  exact h.every (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) (fun _ _ hw hq n hn => hw.x2.trans (hq n hn)) h3

theorem clearP_within {b : Box} {p q : Part} (hw : InsideOf p q) (H : ClearP b (pedalBoxOf q)) : ClearP b (pedalBoxOf p) :=
  fun x y z x' y' z' h1 h2 => H x y z x' y' z' h1 (hw.inR h2)

theorem F_8_6_3_c.carry (h : Easier [] d₂ d₁) (H : F_8_6_3_c.Spec d₁) : F_8_6_3_c.Spec d₂ := by
  unfold F_8_6_3_c.Spec at H ⊢
  rw [h.part_kept .pedalBox (kept_pedal _)]
  split at H
  · exact fun hc => h.every (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) (fun _ _ => clearP_within) (H hc)
  · trivial

theorem F_8_6_1.carry (h : Easier [(.antiIntrusionPlate, .extent)] d₂ d₁) (H : F_8_6_1.Spec d₁) : F_8_6_1.Spec d₂ := by
  have hs : ∀ r, useOf [(PartRole.antiIntrusionPlate, Use.extent)] r ≠ .solid := fun r => by cases r <;> decide
  unfold F_8_6_1.Spec at H ⊢
  rw [h.part_kept .antiIntrusionPlate (kept_use (by decide))]
  split at H
  · refine ⟨h.every (fun p q hw => by simp only [hw.role]) (fun p _ => hs _) (fun p q hw hq hp => ?_) H.1, by rw [h.rest]; exact H.2⟩
    exact hq ⟨hw.x1.trans (hp.1.trans hw.x2), lt_of_lt_of_le hp.2 hw.x2⟩
  · trivial

end Fsae
