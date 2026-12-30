import FsaeProofs.RealParts.Tyres
import FsaeProofs.RealParts.Distances
import FsaeProofs.RealParts.Systems
import FsaeProofs.RealParts.Lines
import FsaeProofs.RealParts.Floor
import FsaeProofs.RealParts.Truth
import FsaeProofs.RealParts.Join

/-!
# Real parts: the verdict with `--parts` holds for the parts

`carried` lists the rules whose verdict on the bounds (`decideReal`) is proved to hold for every way the parts can be between those bounds
(`Real`). `T.1.7.2` has its own two theorems in `RealParts/Floor.lean`. For the other rules in `partReadings` that read only extents, the
verdict is the rule's own check on the extents. `docs/real-parts.md` lists what is not proved.
-/

namespace Fsae

structure CarriedRule where
  entry : CheckEntry
  Spec : Design → Prop
  decides : ∀ d, Decides (entry.decide d) (Spec d)
  us : Uses
  /-- How the parts are read, from the checker's table. -/
  reads : partReadings.lookup entry.id = some us
  plain : specials.lookup entry.id = none
  /-- What the reading itself draws from the boxes, and is the same in both designs. -/
  drawn : Design → Design → Prop := fun _ _ => True
  carry : ∀ {d₂ d₁ : Design}, Easier us d₂ d₁ → drawn d₂ d₁ → Spec d₁ → Spec d₂

theorem firstYes_yes {f : Design → Tri} {ds : List Design} {x : Design} (h : firstYes f ds x = .yes) : ∃ d ∈ ds, f d = .yes := by
  unfold firstYes at h
  split_ifs at h with h1 h2
  obtain ⟨d, hd, e⟩ := List.any_eq_true.mp h1
  exact ⟨d, hd, by simpa using e⟩

theorem firstYes_no {f : Design → Tri} {ds : List Design} {x : Design} (h : firstYes f ds x = .no) : f x = .no := by
  unfold firstYes at h
  split_ifs at h with h1 h2
  simpa using h2

theorem passDesigns_mem {e : CheckEntry} {R : List RealPart} {us : Uses} {d x : Design} (h : x ∈ passDesigns e R us d) :
    ∃ s, (∀ k, s ≠ Side2.fail k) ∧ x = reshape R (extrasFor e.id R) us s d := by
  unfold passDesigns at h
  split at h
  · exact absurd h (by simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> exact ⟨_, by simp, h⟩

/-- A pass holds for the parts. -/
theorem CarriedRule.sound (c : CarriedRule) {R : List RealPart} {d T : Design} (hT : Real R (extrasFor c.entry.id R) c.us d T)
    (hg : ∀ s, c.drawn T (reshape R (extrasFor c.entry.id R) c.us s d)) (h : decideReal R c.entry d = .yes) : c.Spec T := by
  unfold decideReal at h
  rw [c.plain, c.reads] at h
  obtain ⟨x, hx, e⟩ := firstYes_yes (Tri.and_eq_yes.mp h).1
  obtain ⟨s, hs, rfl⟩ := passDesigns_mem hx
  exact c.carry (hT.pass hs) (hg s) ((c.decides _).yes e)

/-- A fail holds for the parts, or is that of a part at a wheel. -/
theorem CarriedRule.refute (c : CarriedRule) {R : List RealPart} {d T : Design} (hT : Real R (extrasFor c.entry.id R) c.us d T)
    (hg : ∀ k, c.drawn (reshape R (extrasFor c.entry.id R) c.us (.fail k) d) T) (h : decideReal R c.entry d = .no) :
    ¬ c.Spec T ∨ Tri.all (wheelReading c.entry.id R d) (·.verdict) = .no := by
  unfold decideReal at h
  rw [c.plain, c.reads] at h
  rcases Tri.and_eq_no.mp h with h | h
  · exact Or.inl fun hs => (c.decides _).no (firstYes_no h) (c.carry (hT.fail _) (hg _) hs)
  · exact Or.inr h

/-- The search of `firstLook`, with the designs and the explanations given. -/
theorem stops_same {f : Design → Tri} {d0 d1 d2 x : Design} {bare : Bool} {g0 g1 g2 g3 : List Finding} {g4 : List Finding}
    (h1 : d1.parts = d0.parts → d1 = d0) (h2 : d2.parts = d1.parts → d2 = d1) :
    (if (!bare && f d0 == .yes) = true then ((.yes, g0) : Tri × List Finding)
      else if (!bare && decide (d1.parts ≠ d0.parts) && f d1 == .yes) = true then (.yes, g1)
      else if (!bare && decide (d2.parts ≠ d1.parts) && f d2 == .yes) = true then (.yes, g2)
      else if (f x == Tri.no) = true then (Tri.no, g3) else if bare = true then (.unknown, g4) else (.unknown, g4)).1 =
    firstYes f (if bare = true then [] else [d0, d1, d2]) x := by
  unfold firstYes
  cases bare with
  | true => simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.any_nil]; split <;> rfl
  | false =>
    simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]
    by_cases y0 : (f d0 == .yes) = true
    · simp [y0]
    · by_cases y1 : (f d1 == .yes) = true
      · by_cases q1 : d1.parts = d0.parts
        · rw [h1 q1] at y1; exact absurd y1 y0
        · simp [y0, y1, q1]
      · by_cases y2 : (f d2 == .yes) = true
        · by_cases q2 : d2.parts = d1.parts
          · rw [h2 q2] at y2; exact absurd y2 y1
          · simp [y0, y1, y2, q2]
        · simp only [y0, y1, y2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
          split <;> rfl

/-- The verdict in the report is the proved one. -/
theorem lookReal_eq (R : List RealPart) (e : CheckEntry) (d : Design) : (lookReal R e d).1 = decideReal R e d := by
  have same : ∀ (ex : List RealPart) (us : Uses) (s t : Side2), (reshape R ex us s d).parts = (reshape R ex us t d).parts →
      reshape R ex us s d = reshape R ex us t d := fun ex us s t h => by
    unfold reshape at h ⊢; dsimp only at h; rw [h]
  unfold lookReal decideReal
  split
  · rfl
  · rename_i us _ _
    unfold andWheels
    dsimp only
    congr 1
    have key := stops_same (f := e.decide) (bare := e.id = "T.1.8.2" && (partsWith d .floorCloseout).any (fun p => (filledParts R p).isEmpty))
      (x := failDesign e R us d) (g0 := []) (g1 := []) (g2 := []) (g3 := []) (g4 := [])
      (same (extrasFor e.id R) us (.passFine (some (pick1 e R us d))) .pass)
      (same (extrasFor e.id R) us (.passFine (pick2 e R us d)) (.passFine (some (pick1 e R us d))))
    unfold passDesigns
    dsimp only
    rw [← key]
    have reuse : ∀ ds : List String, (if (reshape R (extrasFor e.id R) us (.passFine (some ds)) d).parts = (reshape R (extrasFor e.id R) us .pass d).parts
        then e.explain (reshape R (extrasFor e.id R) us .pass d) else e.explain (reshape R (extrasFor e.id R) us (.passFine (some ds)) d)) =
        e.explain (reshape R (extrasFor e.id R) us (.passFine (some ds)) d) := fun ds => by
      split
      · rename_i h; rw [same _ _ _ _ h]
      · rfl
    unfold firstLook failDesign pick2 pick1
    dsimp only
    simp only [reuse]
    split_ifs <;> rfl
  · rfl

def carried : List CarriedRule := [
  { entry := V_1_1_a, Spec := _, decides := V_1_1_a.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => V_1_1_a.carry h },
  { entry := V_1_1_b, Spec := _, decides := V_1_1_b.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => V_1_1_b.carry h },
  { entry := V_1_1_c, Spec := _, decides := V_1_1_c.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => V_1_1_c.carry h },
  { entry := V_1_4_1, Spec := _, decides := V_1_4_1.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => V_1_4_1.carry h },
  { entry := L_V_1_4_3, Spec := _, decides := L_V_1_4_3.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => L_V_1_4_3.carry h },
  { entry := V_3_2_4_a, Spec := _, decides := V_3_2_4_a.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => V_3_2_4_a.carry h },
  { entry := F_8_6_1, Spec := _, decides := F_8_6_1.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => F_8_6_1.carry h },
  { entry := L_F_8_7_1, Spec := _, decides := L_F_8_7_1.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => L_F_8_7_1.carry h },
  { entry := F_8_6_3_c, Spec := _, decides := F_8_6_3_c.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => F_8_6_3_c.carry h },
  { entry := F_9_1_1_a, Spec := _, decides := F_9_1_1_a.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => F_9_1_1_a.carry h },
  { entry := F_9_1_1_b, Spec := _, decides := F_9_1_1_b.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => F_9_1_1_b.carry h },
  { entry := F_9_1_2, Spec := _, decides := F_9_1_2.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => F_9_1_2.carry h },
  { entry := L_F_9_2, Spec := _, decides := L_F_9_2.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => L_F_9_2.carry h },
  { entry := T_1_1, Spec := _, decides := T_1_1.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_1_1.carry h },
  { entry := T_1_2, Spec := _, decides := T_1_2.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_1_2.carry h },
  { entry := T_1_6_3, Spec := _, decides := T_1_6_3.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_1_6_3.carry h },
  { entry := L_T_1_6_3, Spec := _, decides := L_T_1_6_3.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => L_T_1_6_3.carry h },
  { entry := L_T_1_8_1_a, Spec := _, decides := L_T_1_8_1_a.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => L_T_1_8_1_a.carry h },
  { entry := L_T_2_8_4, Spec := _, decides := L_T_2_8_4.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => L_T_2_8_4.carry h },
  { entry := T_3_1_9, Spec := _, decides := T_3_1_9.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_3_1_9.carry h },
  { entry := T_5_2_2_d, Spec := _, decides := T_5_2_2_d.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_5_2_2_d.carry h },
  { entry := T_5_6_2_b, Spec := _, decides := T_5_6_2_b.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_5_6_2_b.carry h },
  { entry := T_7_4, Spec := _, decides := T_7_4.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_7_4.carry h },
  { entry := T_7_5, Spec := _, decides := T_7_5.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_7_5.carry h },
  { entry := T_7_6, Spec := _, decides := T_7_6.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_7_6.carry h },
  { entry := T_7_7_1, Spec := _, decides := T_7_7_1.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_7_7_1.carry h },
  { entry := T_7_7_2, Spec := _, decides := T_7_7_2.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_7_7_2.carry h },
  { entry := T_9_2_1, Spec := _, decides := T_9_2_1.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => T_9_2_1.carry h },
  { entry := IC_1_2, Spec := _, decides := IC_1_2.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => IC_1_2.carry h },
  { entry := IC_2_2_2, Spec := _, decides := IC_2_2_2.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => IC_2_2_2.carry h },
  { entry := IC_7_1_1, Spec := _, decides := IC_7_1_1.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => IC_7_1_1.carry h },
  { entry := L_IC_7_1_1, Spec := _, decides := L_IC_7_1_1.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => L_IC_7_1_1.carry h },
  { entry := IC_7_2_3, Spec := _, decides := IC_7_2_3.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => IC_7_2_3.carry h },
  { entry := VE_2_1_2_f, Spec := _, decides := VE_2_1_2_f.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => VE_2_1_2_f.carry h },
  { entry := VE_2_1_2_g, Spec := _, decides := VE_2_1_2_g.decides, us := _, reads := rfl, plain := rfl, carry := fun h _ => VE_2_1_2_g.carry h },
  { entry := T_1_8, Spec := _, decides := T_1_8.decides, us := _, reads := rfl, plain := rfl,
    drawn := fun a b => driverRegion a = driverRegion b, carry := T_1_8.carry },
  { entry := L_T_1_8_2, Spec := _, decides := L_T_1_8_2.decides, us := _, reads := rfl, plain := rfl,
    drawn := fun a b => ∀ t, driverBoxes a t = driverBoxes b t, carry := L_T_1_8_2.carry }]

/-! ## Parts at a wheel -/

theorem inTyreDisc_within {w : Wheel} {b c : Box} (hb : BoxIn b c) (hx : b.lo.x ≤ b.hi.x) (hz : b.lo.z ≤ b.hi.z)
    (h : inTyreDisc w c = true) : inTyreDisc w b = true := by
  obtain ⟨⟨x1, x2⟩, _, z1, z2⟩ := hb
  simp only [inTyreDisc, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have sq : ∀ {a b m x : ℚ}, a ≤ x → x ≤ b → (x - m) ^ 2 ≤ (a - m) ^ 2 ∨ (x - m) ^ 2 ≤ (b - m) ^ 2 := by
    intro a b m x h1 h2
    rcases le_total m x with h | h
    · exact Or.inr (by nlinarith)
    · exact Or.inl (by nlinarith)
  have key : ∀ x z, c.lo.x ≤ x → x ≤ c.hi.x → c.lo.z ≤ z → z ≤ c.hi.z → (x - w.center.x) ^ 2 + (z - w.center.z) ^ 2 ≤ w.radius ^ 2 := by
    intro x z a1 a2 a3 a4
    rcases sq (m := w.center.x) a1 a2 with e | e <;> rcases sq (m := w.center.z) a3 a4 with f | f <;> linarith
  exact ⟨⟨key _ _ x1 (hx.trans x2) z1 (hz.trans z2), key _ _ x1 (hx.trans x2) (z1.trans hz) z2⟩,
    key _ _ (x1.trans hx) x2 z1 (hz.trans z2), key _ _ (x1.trans hx) x2 (z1.trans hz) z2⟩

/-- A pass for a part at wheel `own`: whatever box of it is in a cover box is outside the region of every tyre, or at its own wheel and
within the tyre's outer diameter. -/
theorem regionTri_yes {region : Box → Wheel → Bool} (hm : ∀ b c w, BoxIn b c → region b w = true → region c w = true)
    {d : Design} {r : RealPart} {own : WheelPosition} (h : regionTri region d r own = .yes) {b c : Box} (hc : c ∈ r.cover) (hb : BoxIn b c)
    (hx : b.lo.x ≤ b.hi.x) (hz : b.lo.z ≤ b.hi.z) : ∀ w ∈ d.wheels, region b w = true → w.position = own ∧ inTyreDisc w b = true := by
  intro w hw hr
  unfold regionTri at h
  split_ifs at h with h1
  have := List.all_eq_true.mp (List.all_eq_true.mp h1 w hw) c hc
  simp only [wheelClear, hm b c w hb hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨this.1, inTyreDisc_within hb hx hz this.2⟩

/-- A fail: a point of the part is in a tyre's region, and not within its own tyre's outer diameter. -/
theorem regionTri_no {region : Box → Wheel → Bool} {d : Design} {r : RealPart} {own : WheelPosition} (h : regionTri region d r own = .no) :
    ∃ w ∈ d.wheels, ∃ v ∈ r.points, region (pointBox r.name v) w = true ∧ ¬(w.position = own ∧ inTyreDisc w (pointBox r.name v) = true) := by
  unfold regionTri at h
  split_ifs at h with h1 h2
  obtain ⟨w, hw, hv⟩ := List.any_eq_true.mp h2
  obtain ⟨v, hvm, hc⟩ := List.any_eq_true.mp hv
  simp only [wheelClear, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_false_iff] at hc
  refine ⟨w, hw, v, hvm, hc.1, fun ⟨a, b⟩ => ?_⟩
  rcases hc.2 with e | e
  · simp [a] at e
  · rw [b] at e; exact Bool.noConfusion e

theorem boxIn_region {b c : Box} (h : BoxIn b c) {x y z : ℝ} (hb : InBoxR b x y z) : InBoxR c x y z :=
  (h.part (default : Part)).inR hb

theorem overTyre_mono (b c : Box) (w : Wheel) (h : BoxIn b c) (hb : overTyre b w = true) : overTyre c w = true := by
  rw [overTyre_iff] at hb ⊢
  obtain ⟨x, y, z, hi, hr⟩ := hb
  exact ⟨x, y, z, boxIn_region h hi, hr⟩

theorem enters_mono (b c : Box) (w : Wheel) (h : BoxIn b c) (hb : enters b (tyreZone w) = true) : enters c (tyreZone w) = true := by
  rw [enters_iff] at hb ⊢
  obtain ⟨x, y, z, hi, hr⟩ := hb
  exact ⟨x, y, z, boxIn_region h hi, hr⟩

end Fsae
