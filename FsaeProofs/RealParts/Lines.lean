import FsaeProofs.RealParts.Basic
import FsaeProofs.Rules.Aero
import FsaeProofs.Rules.Floor
import FsaeProofs.Rules.IdentificationSystems
import FsaeProofs.Rules.Lines
import FsaeProofs.Rules.SightLines
import FsaeProofs.Rules.Stability
import FsaeProofs.Rules.DriverSystems
import FsaeProofs.Rules.Packaging

/-! # Real parts: lines, firewall, floor and the other systems rules -/

namespace Fsae

variable {d₂ d₁ : Design} {us : Uses}

theorem side_inside {p q : Part} (hw : InsideOf p q) {w : Wheel}
    (H : OutboardP (pedalBoxOf p) w ∧ SideDiscP (pedalBoxOf p) w) : OutboardP (pedalBoxOf q) w ∧ SideDiscP (pedalBoxOf q) w := by
  obtain ⟨h1, x, z, x1, x2, z1, z2, hr⟩ := H
  refine ⟨?_, x, z, le_trans (by exact_mod_cast hw.x1) x1, x2.trans (by exact_mod_cast hw.x2),
    le_trans (by exact_mod_cast hw.z1) z1, z2.trans (by exact_mod_cast hw.z2), hr⟩
  unfold OutboardP at h1 ⊢
  split at h1
  · rename_i h; rw [ite_eq_left h]; exact ⟨hw.y1.trans (h1.1.trans hw.y2), lt_of_lt_of_le h1.2 hw.y2⟩
  · rename_i h; rw [ite_eq_right h]; exact ⟨hw.y1.trans (h1.1.trans hw.y2), lt_of_le_of_lt hw.y1 h1.2⟩

theorem V_1_1_b.carry (h : Easier [] d₂ d₁) (H : V_1_1_b.Spec d₁) : V_1_1_b.Spec d₂ := by
  intro b hb w hw hbad
  rw [h.rest] at hw
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    obtain ⟨q, hq, hi⟩ := h.down p hp (useOf_nil _)
    exact H _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)) w hw (side_inside hi hbad)
  · rw [h.rest] at hb
    exact H b (List.mem_append_right _ hb) w hw hbad

theorem obs_inside {p q : Part} (hw : InsideOf p q) {v : RV} (H : ObsMem (partObs1 p) v) : ObsMem (partObs1 q) v := by
  have fl : ∀ {a b : ℚ}, a ≤ b → ((a.floor : ℚ) : ℝ) ≤ ((b.floor : ℚ) : ℝ) := fun {a b} h => by
    exact_mod_cast Rat.floor_monotone h
  have ce : ∀ {a b : ℚ}, a ≤ b → ((a.ceil : ℚ) : ℝ) ≤ ((b.ceil : ℚ) : ℝ) := fun {a b} h => by
    have := Rat.floor_monotone (neg_le_neg h)
    have : a.ceil ≤ b.ceil := by rw [Rat.ceil_eq_neg_floor_neg, Rat.ceil_eq_neg_floor_neg]; omega
    exact_mod_cast this
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := H
  exact ⟨(fl hw.x1).trans a1, a2.trans (ce hw.x2), (fl hw.y1).trans a3, a4.trans (ce hw.y2), (fl hw.z1).trans a5, a6.trans (ce hw.z2)⟩

theorem T_7_4.carry (h : Easier [] d₂ d₁) (H : T_7_4.Spec d₁) : T_7_4.Spec d₂ := by
  obtain ⟨h1, h2⟩ := H
  have e : d₂.wheels = d₁.wheels := by rw [h.rest]
  have one : ∀ p q, InsideOf p q → V11BoxP d₁ q ∧ GroundBoxP d₁ q → V11BoxP d₂ p ∧ GroundBoxP d₂ p := by
    intro p q hw ⟨a, b⟩
    refine ⟨fun w hm => ?_, ?_⟩
    · rw [e] at hm
      obtain ⟨a1, a2, a3⟩ := a w hm
      refine ⟨fun ⟨x, y, z, hi, hr⟩ => a1 ⟨x, y, z, hw.inR hi, hr⟩, fun hs => a2 (side_inside hw hs),
        fun ⟨x, y, z, hi, hr⟩ => a3 ⟨x, y, z, hw.inR hi, hr⟩⟩
    · have e1 : ground? d₂ = ground? d₁ := by rw [h.rest]; rfl
      have e2 : travelCorners? d₂ = travelCorners? d₁ := by rw [h.rest]; rfl
      unfold GroundBoxP at b ⊢
      rw [e1, e2]
      split at b
      · exact fun x y z hf v hv => b x y z hf v (obs_inside hw hv)
      · exact b.elim
  refine ⟨by rw [e]; exact h1, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨q, hq, hw⟩ := h.pick (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) hp
    exact one p q hw (h2 q (List.mem_append_left _ hq))
  · obtain ⟨q, hq, hw⟩ := h.pick (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) hp
    exact one p q hw (h2 q (List.mem_append_right _ hq))

theorem allClear_carry (h : Easier [] d₂ d₁) {f : Part → Bool} (hf : ∀ p q, InsideOf p q → f p = f q)
    (hf' : ∀ (q : Part) a b, f { q with min := a, max := b } = f q) {c : ℚ} {ls : List SystemLine}
    (H : AllClearP c ls (d₁.parts.filter f)) : AllClearP c ls (d₂.parts.filter f) := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨h.ne hf' (fun p _ => useOf_nil _) h1, h2, fun l hl p hp => ?_⟩
  obtain ⟨q, hq, hw⟩ := h.pick hf (fun p _ => useOf_nil _) hp
  exact fun s hs x y z t hb => h3 l hl q hq s hs x y z t (hw.inR hb)

theorem L_T_1_6_3.carry (h : Easier [] d₂ d₁) (H : L_T_1_6_3.Spec d₁) : L_T_1_6_3.Spec d₂ := by
  have e : linesOf d₂ coolantSystems = linesOf d₁ coolantSystems := by rw [h.rest]; rfl
  unfold L_T_1_6_3.Spec at H ⊢
  rw [e]
  exact allClear_carry h (fun p q hw => by simp only [contactPlace, hw.role]) (fun _ _ _ => rfl) H

theorem L_IC_7_1_1.carry (h : Easier [] d₂ d₁) (H : L_IC_7_1_1.Spec d₁) : L_IC_7_1_1.Spec d₂ := by
  have e : linesOf d₂ heatSensitive = linesOf d₁ heatSensitive := by rw [h.rest]; rfl
  unfold L_IC_7_1_1.Spec at H ⊢
  rw [e]
  exact allClear_carry h (fun p q hw => by simp only [hw.role]) (fun _ _ _ => rfl) H

theorem boxDist2_eq (a b : Part) : boxDist2 (pedalBoxOf a) (pedalBoxOf b) = boxGap2 a b := rfl

theorem L_T_2_8_4.carry (h : Easier [] d₂ d₁) (H : L_T_2_8_4.Spec d₁) : L_T_2_8_4.Spec d₂ := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨h.ne (fun _ _ _ => rfl) (fun p _ => useOf_nil _) h1, ?_, by rw [h.rest]; exact h3⟩
  refine List.filter_eq_nil_iff.mpr fun p hp hc => ?_
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hr, r, hrm, hd⟩ := hc
  obtain ⟨q, hq, hw⟩ := h.down p hp (useOf_nil _)
  obtain ⟨r', hr', hw'⟩ := h.pick (f := (·.role == .headRestraint)) (fun p q hw => by simp only [hw.role]) (fun p _ => useOf_nil _) hrm
  have := List.filter_eq_nil_iff.mp h2 q hq
  apply this
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
  rw [boxDist2_eq] at hd
  exact ⟨by rw [← hw.role]; exact hr, r', hr', by rw [boxDist2_eq]; exact (hw'.gap2 hw).trans hd⟩

theorem inBay_within {s : SIS} {p q : Part} (hne : p.min.x ≤ p.max.x) (hw : InsideOf p q) (H : inBay s q = true) : inBay s p = true := by
  rw [inBay_iff] at H ⊢
  rcases H with H | ⟨_, h1, h2, h3⟩
  · exact Or.inl (H.trans hw.z1)
  · refine Or.inr ⟨hne, h1.trans hw.x1, hw.x2.trans h2, fun x hx1 hx2 => ?_⟩
    obtain ⟨a, b, c, e⟩ := h3 x (hw.x1.trans hx1) (hx2.trans hw.x2)
    exact ⟨a.trans hw.y1, hw.y2.trans b, c.trans hw.z1, (min_le_min hw.z2 le_rfl).trans e⟩

theorem L_F_9_2.carry (h : Easier [] d₂ d₁) (H : L_F_9_2.Spec d₁) : L_F_9_2.Spec d₂ := by
  obtain ⟨h1, h2⟩ := H
  have ff : ∀ d : Design, fuelOf d .tank = d.parts.filter fun p => p.fuelComponent == some .tank && p.role == .fuelSystem := fun d => by
    simp only [fuelOf, fuelParts, partsWith, List.filter_filter]
  have pk : ∀ p ∈ fuelOf d₂ .tank, ∃ q ∈ fuelOf d₁ .tank, InsideOf p q := fun p hp => by
    rw [ff] at hp ⊢
    exact h.pick (fun p q hw => by simp only [hw.role, hw.fuel]) (fun p _ => useOf_nil _) hp
  refine ⟨by rw [ff] at h1 ⊢; exact h.ne (fun _ _ _ => rfl) (fun p _ => useOf_nil _) h1, fun p hp => ?_⟩
  obtain ⟨q, hq, hw⟩ := pk p hp
  obtain ⟨a, b, c⟩ := h2 q hq
  have e : sis? d₂ = sis? d₁ := by rw [h.rest]; rfl
  have e1 : d₂.withRole .mainHoop = d₁.withRole .mainHoop := by rw [h.rest]; rfl
  have e2 : ∀ m, tubeBoxes d₂ m = tubeBoxes d₁ m := fun m => by rw [h.rest]; rfl
  refine ⟨?_, by rw [e1]; exact b, fun m hm x hx => ?_⟩
  · have hx := h.full p (by rw [ff] at hp; exact (List.mem_filter.mp hp).1)
    obtain ⟨s, es, a1, a2⟩ := a
    exact ⟨s, e.trans es, inBay_within hx hw a1, hw.z2.trans a2⟩
  · rw [e1] at hm; rw [e2] at hx
    exact (c m hm x hx).trans hw.x1

theorem L_F_8_7_1.carry (h : Easier [(.antiIntrusionPlate, .extent)] d₂ d₁) (H : L_F_8_7_1.Spec d₁) : L_F_8_7_1.Spec d₂ := by
  have hs : ∀ r, useOf [(PartRole.antiIntrusionPlate, Use.extent)] r ≠ .solid := fun r => by cases r <;> decide
  have e := h.with_kept .antiIntrusionPlate (kept_use (by decide))
  obtain ⟨h1, h2, h3, h4⟩ := H
  refine ⟨by rw [e]; exact h1, by rw [h.rest]; exact h2, ?_, by rw [h.rest]; exact h4⟩
  refine List.filter_eq_nil_iff.mpr fun p hp hc => ?_
  obtain ⟨q, hq, hw⟩ := h.down p hp (hs _)
  apply List.filter_eq_nil_iff.mp h3 q hq
  rw [e] at hc
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc ⊢
  exact ⟨by rw [← hw.role]; exact hc.1, hc.2.imp fun a ha => ⟨ha.1, lt_of_lt_of_le ha.2 hw.x2⟩⟩

/-! ## The firewall and the floor -/

theorem Easier.grow (h : Easier us d₂ d₁) {r : PartRole} (hr : useOf us r = .solid) {q : Part} (hq : q ∈ partsWith d₁ r) :
    ∃ p ∈ partsWith d₂ r, InsideOf q p := by
  obtain ⟨hq, hrole⟩ := List.mem_filter.mp hq
  have hrole' : q.role = r := by simpa using hrole
  obtain ⟨p, hp, hw⟩ := h.up q hq (by rw [hrole']; exact hr)
  exact ⟨p, List.mem_filter.mpr ⟨hp, by simp [← hw.role, hrole']⟩, hw⟩

def firewallUse : Uses := [(.firewall, .solid), (.seat, .space), (.floorCloseout, .tops)]
/-- The driver region is the reading's own: it is taken as given. -/
theorem T_1_8.carry (h : Easier firewallUse d₂ d₁) (hd : driverRegion d₂ = driverRegion d₁) (H : T_1_8.Spec d₁) : T_1_8.Spec d₂ := by
  unfold T_1_8.Spec at H ⊢
  rw [hd]
  split at H
  · trivial
  · rename_i dr _
    intro p hp
    obtain ⟨q, hq, hw⟩ := h.pick (fun p q hw => by simp only [hw.role]) (fun p hp => by
      generalize p.role = r at hp ⊢; cases r <;> revert hp <;> decide) hp
    intro y z y1 y2 z1 z2 x1 x2 a b c e
    have cc := fun {a b : ℚ} (h : a ≤ b) => (by exact_mod_cast h : (a : ℝ) ≤ b)
    obtain ⟨w, hwm, x, hx1, hx2, hin⟩ := H q hq y z
      (lt_of_le_of_lt (cc (max_le_max le_rfl hw.y1)) y1) (lt_of_lt_of_le y2 (cc (min_le_min le_rfl hw.y2)))
      (lt_of_le_of_lt (cc (max_le_max le_rfl hw.z1)) z1) (lt_of_lt_of_le z2 (cc (min_le_min le_rfl hw.z2)))
      x1 x2 a b ((cc hw.x1).trans c) (e.trans (cc hw.x2))
    obtain ⟨w', hw', hi⟩ := h.grow (r := .firewall) (by decide) hwm
    exact ⟨w', hw', x, hx1, hx2, hi.inR hin⟩

def closeUse : Uses := [(.firewall, .extent), (.seat, .extent), (.floorCloseout, .solid)]

theorem meets_grow {w p q : Part} (hw : InsideOf q p) (H : bottomMeets w q = true) : bottomMeets w p = true := by
  simp only [bottomMeets, planMeet, Bool.and_eq_true, decide_eq_true_eq] at H ⊢
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := H
  exact ⟨⟨⟨⟨⟨a.trans hw.x2, hw.x1.trans b⟩, c.trans hw.y2⟩, hw.y1.trans d⟩, hw.z1.trans e⟩, f.trans hw.z2⟩

theorem closers_grow (h : Easier us d₂ d₁) (hf : useOf us .floorCloseout = .solid) (hw : partsWith d₂ .firewall = partsWith d₁ .firewall)
    {seat w : Part} (H : w ∈ closers d₁ seat) : w ∈ closers d₂ seat := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp H
  refine List.mem_filter.mpr ⟨by rw [hw]; exact h1, ?_⟩
  simp only [closesAtFloor, Bool.and_eq_true, List.any_eq_true] at h2 ⊢
  refine ⟨h2.1, ?_⟩
  obtain ⟨f, hfm, hm⟩ := h2.2
  obtain ⟨p, hp, hi⟩ := h.grow hf hfm
  exact ⟨p, hp, meets_grow hi hm⟩

theorem L_T_1_8_1_a.carry (h : Easier closeUse d₂ d₁) (H : L_T_1_8_1_a.Spec d₁) : L_T_1_8_1_a.Spec d₂ := by
  obtain ⟨seat, h1, h2, w, h3, h4, h5⟩ := H
  refine ⟨seat, by rw [h.part_kept .seat (kept_use (by decide))]; exact h1, by rw [h.rest]; exact h2, w,
    closers_grow h (by decide) (h.with_kept .firewall (kept_use (by decide))) h3, fun p hp hr => ?_, by rw [h.rest]; exact h5⟩
  obtain ⟨q, hq, hw⟩ := h.down p hp (by generalize p.role = r at hr ⊢; cases r <;> revert hr <;> decide)
  exact hw.x2.trans (h4 q hq (by rw [← hw.role]; exact hr))

def sightUse : Uses := [(.firewall, .solid), (.floorCloseout, .solid), (.steeringColumn, .extent)]

theorem inBoxP_inside {p q : Part} (hw : InsideOf p q) {v : Pt} (H : InBoxP (pedalBoxOf p) v) : InBoxP (pedalBoxOf q) v := by
  have c := fun {a b : ℚ} (h : a ≤ b) => (by exact_mod_cast h : (a : ℝ) ≤ b)
  intro k
  obtain ⟨a, b⟩ := H k
  cases k
  · exact ⟨(c hw.x1).trans a, b.trans (c hw.x2)⟩
  · exact ⟨(c hw.y1).trans a, b.trans (c hw.y2)⟩
  · exact ⟨(c hw.z1).trans a, b.trans (c hw.z2)⟩

/-- The driver's boxes are the reading's own: they are taken as given. -/
theorem L_T_1_8_2.carry (h : Easier sightUse d₂ d₁) (hd : ∀ t, driverBoxes d₂ t = driverBoxes d₁ t) (H : L_T_1_8_2.Spec d₁) :
    L_T_1_8_2.Spec d₂ := by
  obtain ⟨t, h1, h2, h3, h4⟩ := H
  have hsight : ∀ p : Part, sightRole d₁ p = true → useOf sightUse p.role ≠ .solid := fun p hp => by
    unfold sightRole at hp
    generalize p.role = r at hp ⊢
    cases r <;> first | decide | (exfalso; revert hp; simp [hazardousRoles])
  have er : ∀ p, sightRole d₂ p = sightRole d₁ p := fun p => by rw [h.rest]; rfl
  have el : linesOf d₂ firewallSystems = linesOf d₁ firewallSystems := by rw [h.rest]; rfl
  have hf : ∀ p q, InsideOf p q → sightRole d₁ p = sightRole d₁ q := fun p q hw => by
    simp only [sightRole, hw.role, hw.catchSystem]
  have ff : d₂.parts.filter (sightRole d₂) = d₂.parts.filter (sightRole d₁) := List.filter_congr fun p _ => er p
  refine ⟨t, by rw [h.rest]; exact h1, ?_, ?_, fun q hq A hA c hc a v ha hv => ?_⟩
  · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ h2
    obtain ⟨p, hp, _⟩ := h.grow (r := .firewall) (by decide) hw
    exact List.ne_nil_of_mem hp
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h3
    unfold sightParts
    rw [ff, el]
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨q, hq, _⟩ := List.mem_map.mp hx
      have := h.ne (f := sightRole d₁) (fun _ _ _ => rfl) hsight (List.ne_nil_of_mem hq)
      simp [this]
    · exact List.ne_nil_of_mem (List.mem_append_right _ hx)
  · have key : ∃ q' ∈ sightParts d₁, ∃ c' ∈ q'.2, c'.Has v := by
      unfold sightParts at hq
      rw [ff, el] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        obtain ⟨p', hp', hw⟩ := h.pick hf hsight hp
        simp only [List.mem_singleton] at hc
        subst hc
        exact ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨p', hp', rfl⟩), _, List.mem_singleton.mpr rfl, inBoxP_inside hw hv⟩
      · exact ⟨q, List.mem_append_right _ hq, c, hc, hv⟩
    obtain ⟨q', hq', c', hc', hv'⟩ := key
    obtain ⟨w, hw, s, s0, s1, hin⟩ := h4 q' hq' A (hd t ▸ hA) c' hc' a v ha hv'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨p', hp', hi⟩ := h.grow (r := .firewall) (by decide) hp
      exact ⟨_, List.mem_map.mpr ⟨p', List.mem_append_left _ hp', rfl⟩, s, s0, s1, inBoxP_inside hi hin⟩
    · obtain ⟨p', hp', hi⟩ := h.grow (r := .floorCloseout) (by decide) hp
      exact ⟨_, List.mem_map.mpr ⟨p', List.mem_append_right _ hp', rfl⟩, s, s0, s1, inBoxP_inside hi hin⟩

end Fsae
