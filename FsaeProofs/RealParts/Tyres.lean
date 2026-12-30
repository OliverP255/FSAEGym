import FsaeProofs.Rules.GroundContact
import FsaeProofs.RealParts.Basic
import FsaeProofs.Rules.Ground
import FsaeProofs.Rules.Steering
import FsaeProofs.Rules.Hollow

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

theorem L_V_1_4_3.carry (h : Easier [] d₂ d₁) (H : L_V_1_4_3.Spec d₁) : L_V_1_4_3.Spec d₂ := by
  have e1 : ground? d₂ = ground? d₁ := by rw [h.rest]; rfl
  have e2 : travelCorners? d₂ = travelCorners? d₁ := by rw [h.rest]; rfl
  have e3 : groundOf d₂ = groundOf d₁ := by rw [h.rest]; rfl
  obtain ⟨dev, g, hg, rest, cs, t, f, hc, ht, hf, H⟩ := H
  exact ⟨by rw [e3]; exact dev, g, by rw [e1]; exact hg, h.clear (fun _ _ _ => rfl) (fun p _ => useOf_nil _) rest, cs, t, f,
    by rw [e2]; exact hc, by rw [e3]; exact ht, by rw [e3]; exact hf,
    fun a b c k => h.clear (fun _ _ _ => rfl) (fun p _ => useOf_nil _) (H a b c k)⟩

theorem V_3_2_4_a.carry (h : Easier [] d₂ d₁) (H : V_3_2_4_a.Spec d₁) : V_3_2_4_a.Spec d₂ := by
  obtain ⟨h1, h2⟩ := H
  have e : d₂.wheels = d₁.wheels := by rw [h.rest]
  refine ⟨by rw [e]; exact h1, fun w hw => ?_⟩
  rw [e] at hw
  obtain ⟨sc, hsc, hc⟩ := h2 w hw
  exact ⟨sc, by rw [h.rest]; exact hsc, h.clear (fun _ _ _ => rfl) (fun p _ => useOf_nil _) hc⟩

/-- V.3.2.4.a, a yes for a part with one end on the car and one at the front wheel `own`: it has `moves`, and as it moves so, no point in its
cover meets a point of the rim's or tyre's covers, whatever the steer angle, the height, the turn of the wheel on its axle and the place of
the rack that keeps a tie rod's length. -/
theorem linkTri_yes {R : List RealPart} {d : Design} {r : RealPart} {own : WheelPosition} (h : linkTri R d r own = .yes) {w : Wheel}
    (hw : w ∈ d.wheels.filter isFront) (ho : w.position = own) :
    ∃ sc m, steerCorner? d w = some sc ∧ motionOf sc r = some m ∧ ∀ θ t s : ℝ, -((sc.aR : ℝ) * Real.pi / 180) ≤ θ →
      θ ≤ (sc.aL : ℝ) * Real.pi / 180 → (sc.hlo : ℝ) ≤ t → t ≤ sc.hhi → RackAt sc m θ t s → ∀ b ∈ r.cover, ∀ x y z : ℝ, InBoxR b x y z →
      ∀ p, OnWheel sc.c (rimOf R own ++ tyreOf R own) p →
        m.place sc θ t s ⟨x, y, z⟩ ≠ rotAbout sc.o.toR sc.k.toR θ p + ⟨0, 0, t⟩ := by
  unfold linkTri linkTriOf at h
  split_ifs at h with hc
  rw [Bool.and_eq_true] at hc
  have hw' := List.all_eq_true.mp hc.2 _ (List.mem_map_of_mem hw)
  unfold rimAt at hw'
  cases hsc : steerCorner? d w with
  | none => rw [hsc] at hw'; simp at hw'
  | some sc =>
    rw [hsc] at hw'
    simp only [Option.map_some] at hw'
    rw [if_pos (by simp [ho])] at hw'
    unfold linkOwnClear at hw'
    rw [Bool.and_eq_true] at hw'
    have h2 := hw'.2
    split at h2
    · rename_i m hm
      obtain ⟨hk, _, hL0, hL, hR0, hR9⟩ := steerCorner_ok hsc
      subst ho
      exact ⟨sc, m, rfl, hm, fun θ t s a1 a2 a3 a4 a5 b hb x y z hq p hp => linkClear_sound hk hL0 hL hR0 hR9 h2 a1 a2 a3 a4 a5 hb hq hp⟩
    · simp at h2

/-- At the other front wheel no point of its cover meets the solid cylinder. -/
theorem linkTri_other {R : List RealPart} {d : Design} {r : RealPart} {own : WheelPosition} (h : linkTri R d r own = .yes) {w : Wheel}
    (hw : w ∈ d.wheels.filter isFront) (ho : w.position ≠ own) :
    ∃ sc, steerCorner? d w = some sc ∧ stepsClear sc (r.cover.map fun b => Obs.box r.name b.lo b.hi) (steerUs sc) = true := by
  unfold linkTri linkTriOf at h
  split_ifs at h with hc
  rw [Bool.and_eq_true] at hc
  have hw' := List.all_eq_true.mp hc.2 _ (List.mem_map_of_mem hw)
  unfold rimAt at hw'
  cases hsc : steerCorner? d w with
  | none => rw [hsc] at hw'; simp at hw'
  | some sc =>
    rw [hsc] at hw'
    simp only [Option.map_some] at hw'
    rw [if_neg (by simpa using ho)] at hw'
    exact ⟨sc, rfl, hw'⟩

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
