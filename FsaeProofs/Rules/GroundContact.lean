import Fsae.Rules.GroundContact
import FsaeProofs.Rules.Ground
import FsaeProofs.Rules.DriverSystems

/-! # V.1.4.3 no device that touches the track: statement and proof -/

namespace Fsae

/-- V.1.4.3, its part about the design: no device that touches the track is declared; at rest nothing drawn touches the ground; and
nothing drawn does in any rigid body drop with each wheel within its travel, up to `t` lower for the tyres, with every part up to `f` lower. -/
def L_V_1_4_3.Spec (d : Design) : Prop :=
  (groundOf d).touchingDevices = some false ∧ ∃ g, ground? d = some g ∧ Clear d (fun _ => true) (Grounded g 0 0 0) ∧
    ∃ cs t f, travelCorners? d = some cs ∧ allowance? (groundOf d).tyreFlattenMm = some t ∧ allowance? (groundOf d).flexMm = some f ∧
      ∀ a b c : ℝ, Feasible (withTyre t cs) a b c → Clear d (fun _ => true) (Grounded ((g + f : ℚ) : ℝ) a b c)

theorem allowance_nonneg {x : Option ℚ} {r : ℚ} (h : allowance? x = some r) : 0 ≤ r := by
  unfold allowance? at h
  rw [Option.filter_eq_some_iff] at h
  simpa using h.2

theorem Drop.at_cast (p : Drop) (x y : ℚ) : ((p.at_ x y : ℚ) : ℝ) = p.a + p.b * x + p.c * y := by
  unfold Drop.at_; push_cast; ring

theorem inTravel_feasible {cs : List TravelCorner} {p : Drop} (h : inTravel cs p = true) : Feasible cs p.a p.b p.c := by
  intro k hk
  have := List.all_eq_true.mp h k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [← Drop.at_cast]
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- Each of the points tried is a point of the car. -/
theorem lowPoints_mem {d : Design} {v : String × Vec3} (h : v ∈ lowPoints d) {S : Set RV} (c : Clear d (fun _ => true) S) :
    v.2.toR ∉ S := by
  obtain ⟨c1, c2, c3⟩ := c
  simp only [lowPoints, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  rcases h with (⟨m, hm, s, hs, hv⟩ | ⟨p, ⟨hp, hw⟩, x, hx, y, hy, rfl⟩) | ⟨q, ⟨hq, hr⟩, rfl⟩
  · cases s with
    | arc _ _ _ => simp at hv
    | line i j =>
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      refine c1 m hm _ ⟨_, hs, p.toR, ?_, ?_⟩
      · rcases hp with rfl | rfl
        · exact ⟨0, le_rfl, zero_le_one, by ext <;> simp [Segment.a, Segment.start]⟩
        · exact ⟨1, zero_le_one, le_rfl, by ext <;> simp [Segment.b, Segment.stop]⟩
      · rw [RV.normSq_eq]
        simp only [RV.sub_x, RV.sub_y, RV.sub_z, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z]
        push_cast
        nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨w1, w2⟩, w3⟩ := hw
    refine c2 p hp rfl _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    unfold InBoxV
    simp only [Vec3.toR_x, Vec3.toR_y, Vec3.toR_z]
    refine ⟨?_, ?_, ?_, ?_, le_rfl, by exact_mod_cast w3⟩ <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact le_rfl | exact_mod_cast w1 | exact_mod_cast w2
  · exact c3 q hq (by simpa using hr)

theorem contact_refutes {d : Design} {g : ℚ} (hg : ground? d = some g) (h : (contact? d g).isSome) : ¬ L_V_1_4_3.Spec d := by
  rintro ⟨-, g', hg', rest, cs, t, f, hc, ht, hf, H⟩
  rw [hg] at hg'; cases hg'
  obtain ⟨⟨p, vs⟩, hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨p', hp', e⟩ := List.exists_of_findSome?_eq_some hx
  obtain ⟨v, hv⟩ : ∃ v, v ∈ touching d g p' := by
    cases ht : touching d g p' with
    | nil => rw [ht] at e; simp at e
    | cons v _ => exact ⟨v, List.mem_cons_self⟩
  simp only [touching, List.mem_filter, decide_eq_true_eq] at hv
  obtain ⟨hl, hz⟩ := hv
  have hz' : (v.2.z : ℝ) - (p'.a + p'.b * v.2.x + p'.c * v.2.y) ≤ g := by
    rw [← Drop.at_cast]; exact_mod_cast hz
  simp only [triedPoses, List.mem_cons] at hp'
  rcases hp' with rfl | hp'
  · refine lowPoints_mem hl rest ?_
    simp only [Grounded, Set.mem_ofPred_eq, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z]
    simpa using hz'
  · rw [hc, ht] at hp'
    simp only [Option.getD_some, endPoses, List.mem_filter] at hp'
    refine lowPoints_mem hl (H _ _ _ (inTravel_feasible hp'.2)) ?_
    have f0 : (0 : ℝ) ≤ (f : ℝ) := by exact_mod_cast allowance_nonneg hf
    simp only [Grounded, Set.mem_ofPred_eq, Vec3.toR_x, Vec3.toR_y, Vec3.toR_z]
    push_cast
    linarith

theorem L_V_1_4_3.decides (d : Design) : Decides (L_V_1_4_3.decide d) (L_V_1_4_3.Spec d) := by
  show Decides (groundContactTri d) _
  unfold groundContactTri
  split_ifs with hdev
  · exact ⟨(fun e => nomatch e), fun _ h => by have := h.1; rw [hdev] at this; simp at this⟩
  · cases hg : ground? d with
    | none => exact Decides.unknown _
    | some g =>
      dsimp only
      split_ifs with hct
      · exact ⟨(fun e => nomatch e), fun _ => contact_refutes hg hct⟩
      · split
        · rename_i cs t f hc ht hf
          split_ifs with hall
          · obtain ⟨h0, hrest, h1⟩ := hall
            refine ⟨fun _ => ⟨h0, g, hg, clear_of_obs fun o ho q hq => ?_, cs, t, f, hc, ht, hf, fun a b c hF =>
              clear_of_obs fun o ho q hq => obsAbove_spec (List.all_eq_true.mp h1 o ho) hF hq⟩, fun e => nomatch e⟩
            have hz := (obs_bounds hq).2.2.2.2.1
            have hr : g < o.bounds.1.z := by simpa using List.all_eq_true.mp hrest o ho
            have hr' : (g : ℝ) < o.bounds.1.z := by exact_mod_cast hr
            simp only [Grounded, Set.mem_ofPred_eq, not_le]
            linarith
          · exact Decides.unknown _
        · exact Decides.unknown _

end Fsae
