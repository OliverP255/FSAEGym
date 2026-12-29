import FsaeProofs.RealParts.Basic
import FsaeProofs.Rules.Fluids
import FsaeProofs.Rules.Drivetrain
import FsaeProofs.Rules.Jacking
import FsaeProofs.Rules.Fuel

/-! # Real parts: fuel, fluids, chain guard, jacking bar, aerodynamic devices -/

namespace Fsae

variable {d₂ d₁ : Design} {us : Uses}

theorem bayP_inside {s : SIS} {p q : Part} (hne : p.min.x ≤ p.max.x) (hw : InsideOf p q) (H : BayP s q) : BayP s p := by
  rcases H with H | ⟨_, h1, h2, h3⟩
  · exact Or.inl (H.trans hw.z1)
  · refine Or.inr ⟨hne, h1.trans hw.x1, hw.x2.trans h2, fun x hx1 hx2 => ?_⟩
    obtain ⟨a, b, c, e⟩ := h3 x (hw.x1.trans hx1) (hx2.trans hw.x2)
    exact ⟨a.trans hw.y1, hw.y2.trans b, c.trans hw.z1, (min_le_min hw.z2 le_rfl).trans e⟩

theorem fuel_pick (h : Easier [] d₂ d₁) {c : FuelComponent} {p : Part} (hp : p ∈ fuelOf d₂ c) :
    ∃ q ∈ fuelOf d₁ c, InsideOf p q := by
  obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
  obtain ⟨q, hq, hw⟩ := h.pick (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) hp1
  exact ⟨q, List.mem_filter.mpr ⟨hq, by rw [← hw.fuel]; exact hp2⟩, hw⟩

theorem F_9_1_1_a.carry (h : Easier [] d₂ d₁) (H : F_9_1_1_a.Spec d₁) : F_9_1_1_a.Spec d₂ := by
  have e : sis? d₂ = sis? d₁ := by rw [h.rest]; rfl
  unfold F_9_1_1_a.Spec at H ⊢
  rw [e]
  split at H
  · intro p hp
    obtain ⟨q, hq, hw⟩ := h.pick (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) hp
    exact bayP_inside (h.full p (List.mem_filter.mp hp).1) hw (H q hq)
  · trivial

theorem F_9_1_1_b.carry (h : Easier [] d₂ d₁) (H : F_9_1_1_b.Spec d₁) : F_9_1_1_b.Spec d₂ := by
  have e : sis? d₂ = sis? d₁ := by rw [h.rest]; rfl
  unfold F_9_1_1_b.Spec at H ⊢
  rw [e]
  split at H
  · intro p hp
    obtain ⟨q, hq, hw⟩ := fuel_pick h hp
    exact hw.z2.trans (H q hq)
  · trivial

theorem T_5_2_2_d.carry (h : Easier [(.chainGuard, .extent)] d₂ d₁) (H : T_5_2_2_d.Spec d₁) : T_5_2_2_d.Spec d₂ := by
  have hs : ∀ r, useOf [(PartRole.chainGuard, Use.extent)] r ≠ .solid := fun r => by cases r <;> decide
  obtain ⟨c, h1, h2, h3⟩ := H
  have e : guards d₂ = guards d₁ := h.with_kept .chainGuard (kept_use (by decide))
  refine ⟨c, by rw [h.rest]; exact h1, by rw [e]; exact h2, fun g hg => ?_⟩
  rw [e] at hg
  refine ⟨fun p hp hr hu => ?_, by rw [h.rest]; exact (h3 g hg).2⟩
  obtain ⟨q, hq, hw⟩ := h.down p hp (hs _)
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := hu
  exact (h3 g hg).1 q hq (by rw [← hw.role]; exact hr)
    ⟨⟨hw.x1.trans a1, a2.trans hw.x2⟩, ⟨hw.y1.trans a3, a4.trans hw.y2⟩, lt_of_le_of_lt hw.z1 a5⟩

theorem T_5_6_2_b.carry (h : Easier [(.firewall, .extent)] d₂ d₁) (H : T_5_6_2_b.Spec d₁) : T_5_6_2_b.Spec d₂ := by
  have hs : ∀ r, useOf [(PartRole.firewall, Use.extent)] r ≠ .solid := fun r => by cases r <;> decide
  have e : firewalls d₂ = firewalls d₁ := h.with_kept .firewall (kept_use (by decide))
  have et : d₂.driverTemplate = d₁.driverTemplate := by rw [h.rest]
  have ep : ∀ p, PlaceP d₂ p ↔ PlaceP d₁ p := fun p => by unfold PlaceP; rw [e, et]
  intro p hp
  rw [ep]
  refine h.every (A := PlaceP d₁) (fun p q hw => by simp only [hw.role]) (fun p _ => hs _) (fun p q hw hq => ?_) H p hp
  obtain ⟨t, h1, h2, h3, h4⟩ := hq
  exact ⟨t, h1, h2, fun f hf => hw.x2.trans (h3 f hf), lt_of_le_of_lt hw.z2 h4⟩

theorem jack_eq (h : Easier [] d₂ d₁) : jack? d₂ = jack? d₁ := by
  have e : jackBox? d₂ = jackBox? d₁ := by
    unfold jackBox?
    rw [h.with_kept .jackingPoint (kept_jack _)]
  unfold jack?
  rw [e, h.rest]
  rfl

theorem RegionClear.carry (h : Easier [] d₂ d₁) {t : JackTube} {R : ORegion} (H : RegionClear d₁ t R) : RegionClear d₂ t R := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨fun p hp hr q hq => ?_, by rw [h.rest]; exact h2, by rw [h.rest]; exact h3⟩
  obtain ⟨p', hp', hw⟩ := h.down p hp (useOf_nil _)
  exact h1 p' hp' (by rw [← hw.role]; exact hr) q (hw.inV hq)

theorem VE_2_1_2_f.carry (h : Easier [] d₂ d₁) (H : VE_2_1_2_f.Spec d₁) : VE_2_1_2_f.Spec d₂ := by
  unfold VE_2_1_2_f.Spec at H ⊢
  rw [jack_eq h]
  split at H
  · obtain ⟨y, a, b, c⟩ := H; exact ⟨y, a, b, c.carry h⟩
  · trivial

theorem VE_2_1_2_g.carry (h : Easier [] d₂ d₁) (H : VE_2_1_2_g.Spec d₁) : VE_2_1_2_g.Spec d₂ := by
  unfold VE_2_1_2_g.Spec at H ⊢
  rw [jack_eq h]
  split at H
  · obtain ⟨y, a, b, c⟩ := H; exact ⟨y, a, b, c.carry h⟩
  · trivial

/-! ## T.7: the reference planes read the head restraint, which keeps its extent -/

def restraintUse : Uses := [(.headRestraint, .extent)]
theorem restraint_solid (r : PartRole) : useOf restraintUse r ≠ .solid := by cases r <;> decide

theorem withGeo_carry (h : Easier restraintUse d₂ d₁) {Q : Geo → ℚ → Prop} : WithGeoP d₂ Q ↔ WithGeoP d₁ Q := by
  have e1 : geo? d₂ = geo? d₁ := by rw [h.rest]; rfl
  have e2 : hrp? d₂ = hrp? d₁ := by
    have := h.with_kept .headRestraint (kept_use (by decide))
    unfold partsWith at this
    unfold hrp?
    simp only [this]
  unfold WithGeoP; rw [e1, e2]

theorem WithGeoP.mono {d : Design} {P Q : Geo → ℚ → Prop} (hpq : ∀ G h, P G h → Q G h) (H : WithGeoP d P) : WithGeoP d Q := by
  unfold WithGeoP at H ⊢
  split at H
  · exact hpq _ _ H
  · exact H.elim

theorem avoids_inside {p q : Part} (hw : InsideOf p q) {R : List HP} (H : AvoidsP q R) : AvoidsP p R :=
  fun x y hp => H x y (hw.inPlan hp)
theorem height_inside {p q : Part} (hw : InsideOf p q) {g L : ℚ} {R : List HP} (H : HeightP q g L R) : HeightP p g L R :=
  fun x y z hp h1 h2 => H x y z (hw.inPlan hp) (le_trans (by exact_mod_cast hw.z1) h1) (h2.trans (by exact_mod_cast hw.z2))

theorem T_7_5.carry (h : Easier restraintUse d₂ d₁) (H : T_7_5.Spec d₁) : T_7_5.Spec d₂ :=
  h.every (fun p q hw => by simp only [hw.role]) (fun p _ => restraint_solid _)
    (fun _ _ hw hq => (withGeo_carry h).mpr (((withGeo_carry h).mp hq).mono fun _ _ H => ⟨avoids_inside hw H.1, avoids_inside hw H.2⟩))
    (fun q hq => (withGeo_carry h).mpr (H q hq))

theorem T_7_6.carry (h : Easier restraintUse d₂ d₁) (H : T_7_6.Spec d₁) : T_7_6.Spec d₂ :=
  h.every (fun p q hw => by simp only [hw.role]) (fun p _ => restraint_solid _)
    (fun _ _ hw hq => (withGeo_carry h).mpr (((withGeo_carry h).mp hq).mono fun _ _ ⟨⟨a, b⟩, c, ⟨e, f⟩, g⟩ =>
      ⟨⟨avoids_inside hw a, avoids_inside hw b⟩, fun x y hp => c x y (hw.inPlan hp),
        ⟨avoids_inside hw e, avoids_inside hw f⟩, avoids_inside hw g⟩))
    (fun q hq => (withGeo_carry h).mpr (H q hq))

theorem T_7_7_1.carry (h : Easier restraintUse d₂ d₁) (H : T_7_7_1.Spec d₁) : T_7_7_1.Spec d₂ :=
  h.every (fun p q hw => by simp only [hw.role]) (fun p _ => restraint_solid _)
    (fun _ _ hw hq => (withGeo_carry h).mpr (((withGeo_carry h).mp hq).mono fun _ _ H l hl => height_inside hw (H l hl)))
    (fun q hq => (withGeo_carry h).mpr (H q hq))

theorem T_7_7_2.carry (h : Easier restraintUse d₂ d₁) (H : T_7_7_2.Spec d₁) : T_7_7_2.Spec d₂ :=
  h.every (fun p q hw => by simp only [hw.role]) (fun p _ => restraint_solid _)
    (fun _ _ hw hq => (withGeo_carry h).mpr (((withGeo_carry h).mp hq).mono fun _ _ H l hl => height_inside hw (H l hl)))
    (fun q hq => (withGeo_carry h).mpr (H q hq))

end Fsae
