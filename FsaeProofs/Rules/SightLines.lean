import Fsae.Rules.SightLines
import FsaeProofs.Rules.PowertrainSystems

/-!
# T.1.8.2 lines of sight: statement and proof

Points are real. A segment is blocked if one of its points is in a panel's closed box. `hidden_sound` is the room argument: the
segment from the driver enters the part's room at a last point on a face; that point lies in `entryBox`, so it is in a
panel or in a leak, and in the second case the shorter segment to the leak is blocked already.
-/

namespace Fsae

abbrev Pt := Coord → ℝ

def InBoxP (b : Box) (p : Pt) : Prop := ∀ k, (b.lo.on k : ℝ) ≤ p k ∧ p k ≤ (b.hi.on k : ℝ)

/-- The point a fraction `t` of the way from `p` to `q`. -/
def sightPoint (p q : Pt) (t : ℝ) : Pt := fun k => p k + t * (q k - p k)

def SightBlockedP (ws : List Box) (p q : Pt) : Prop := ∃ w ∈ ws, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ InBoxP w (sightPoint p q t)

def Vec3.pt (v : Vec3) : Pt := fun k => (v.on k : ℝ)

/-- A box's points, or the points within `r` of a run's centreline. -/
def SightCell.Has : SightCell → Pt → Prop
  | .box b, q => InBoxP b q
  | .run a b r, q => ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (q .x - sightPoint a.pt b.pt t .x) ^ 2 + (q .y - sightPoint a.pt b.pt t .y) ^ 2 + (q .z - sightPoint a.pt b.pt t .z) ^ 2 ≤ (r : ℝ) ^ 2

theorem on_put (p : Vec3) (k j : Coord) (v : ℚ) : (p.put k v).on j = if j = k then v else p.on j := by
  cases k <;> cases j <;> simp [Vec3.put, Vec3.on]

theorem inBox_put_hi {r : Box} {q : Pt} {k : Coord} {v : ℚ} (h : InBoxP r q) (hv : q k ≤ (v : ℝ)) :
    InBoxP { r with hi := r.hi.put k v } q := by
  intro j
  refine ⟨(h j).1, ?_⟩
  simp only [on_put]
  split
  · rename_i e; subst e; exact hv
  · exact (h j).2

theorem inBox_put_lo {r : Box} {q : Pt} {k : Coord} {v : ℚ} (h : InBoxP r q) (hv : (v : ℝ) ≤ q k) :
    InBoxP { r with lo := r.lo.put k v } q := by
  intro j
  refine ⟨?_, (h j).2⟩
  simp only [on_put]
  split
  · rename_i e; subst e; exact hv
  · exact (h j).1

/-! ## What panels leave open -/

theorem peel_sound (w : Box) (q : Pt) : ∀ (ks : List Coord) (r : Box), InBoxP r q →
    (∀ k ∈ ks, (w.lo.on k : ℝ) ≤ q k ∧ q k ≤ (w.hi.on k : ℝ)) ∨ ∃ b ∈ peel w ks r, InBoxP b q
  | [], _, _ => .inl (by simp)
  | k :: ks, r, h => by
    rcases lt_or_ge (q k) (w.lo.on k : ℝ) with h1 | h1
    · right
      have hc : r.lo.on k < w.lo.on k := by exact_mod_cast lt_of_le_of_lt (h k).1 h1
      refine ⟨{ r with hi := r.hi.put k (min (r.hi.on k) (w.lo.on k)) }, by simp [peel, hc], inBox_put_hi h ?_⟩
      rw [Rat.cast_min]; exact le_min (h k).2 h1.le
    rcases lt_or_ge (w.hi.on k : ℝ) (q k) with h2 | h2
    · right
      have hc : w.hi.on k < r.hi.on k := by exact_mod_cast lt_of_lt_of_le h2 (h k).2
      refine ⟨{ r with lo := r.lo.put k (max (r.lo.on k) (w.hi.on k)) }, by simp [peel, hc], inBox_put_lo h ?_⟩
      rw [Rat.cast_max]; exact max_le (h k).1 h2.le
    have hm : InBoxP { r with lo := r.lo.put k (max (r.lo.on k) (w.lo.on k)), hi := r.hi.put k (min (r.hi.on k) (w.hi.on k)) } q := by
      have a := inBox_put_lo (v := max (r.lo.on k) (w.lo.on k)) h (by rw [Rat.cast_max]; exact max_le (h k).1 h1)
      exact inBox_put_hi (v := min (r.hi.on k) (w.hi.on k)) a (by rw [Rat.cast_min]; exact le_min (h k).2 h2)
    rcases peel_sound w q ks _ hm with a | ⟨b, hb, hq⟩
    · left
      intro j hj
      rcases List.mem_cons.mp hj with e | e
      · subst e; exact ⟨h1, h2⟩
      · exact a j e
    · right
      exact ⟨b, by simp only [peel, List.mem_append]; exact .inr hb, hq⟩

theorem mem_coords (k : Coord) : k ∈ Coord.all := by cases k <;> simp [Coord.all]

theorem minusBox_sound (w r : Box) (q : Pt) (h : InBoxP r q) : InBoxP w q ∨ ∃ b ∈ minusBox w r, InBoxP b q := by
  unfold minusBox
  split
  · exact .inr ⟨r, by simp, h⟩
  · rcases peel_sound w q Coord.all r h with a | a
    · exact .inl fun k => a k (mem_coords k)
    · exact .inr a

theorem minusAll_sound (q : Pt) : ∀ (ws rs : List Box), (∃ r ∈ rs, InBoxP r q) →
    (∃ w ∈ ws, InBoxP w q) ∨ ∃ b ∈ minusAll ws rs, InBoxP b q
  | [], rs, h => .inr h
  | w :: ws, rs, ⟨r, hr, hq⟩ => by
    rcases minusBox_sound w r q hq with a | ⟨b, hb, hbq⟩
    · exact .inl ⟨w, by simp, a⟩
    · rcases minusAll_sound q ws (rs.flatMap (minusBox w)) ⟨b, List.mem_flatMap.mpr ⟨r, hr, hb⟩, hbq⟩ with ⟨v, hv, hvq⟩ | a
      · exact .inl ⟨v, List.mem_cons_of_mem _ hv, hvq⟩
      · exact .inr a

/-! ## Faces -/

/-- How far inside the face the point is. -/
def Face.depth (h : Face) (p : Pt) : ℝ := if h.up then (h.c : ℝ) - p h.axis else p h.axis - (h.c : ℝ)

theorem Face.depth_le (h : Face) {b : Box} {p : Pt} (hp : InBoxP b p) : h.depth p ≤ (h.most b : ℝ) := by
  have := hp h.axis
  unfold Face.depth Face.most
  split <;> push_cast <;> linarith

theorem Face.le_depth (h : Face) {b : Box} {p : Pt} (hp : InBoxP b p) : (h.least b : ℝ) ≤ h.depth p := by
  have := hp h.axis
  unfold Face.depth Face.least
  split <;> push_cast <;> linarith

theorem Face.depth_sightPoint (h : Face) (b a : Pt) (w : ℝ) :
    h.depth (sightPoint b a w) = h.depth b + w * (h.depth a - h.depth b) := by
  unfold Face.depth sightPoint
  split <;> ring

theorem lin_nonneg {f d w v : ℝ} (h0 : 0 ≤ f) (hw : 0 ≤ f + w * d) (v0 : 0 ≤ v) (hv : v ≤ w) : 0 ≤ f + v * d := by
  rcases le_total 0 d with h | h
  · have := mul_nonneg v0 h; linarith
  · have := mul_le_mul_of_nonpos_right hv h; linarith

/-- A segment from inside every face either stays inside or stops on a face it goes on to leave. -/
theorem entry_point (b a : Pt) : ∀ hs : List Face, (∀ h ∈ hs, 0 ≤ h.depth b) →
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ (∀ h ∈ hs, 0 ≤ h.depth (sightPoint b a w)) ∧
      (w = 1 ∨ ∃ h ∈ hs, h.depth (sightPoint b a w) = 0 ∧ h.depth a < 0)
  | [], _ => ⟨1, zero_le_one, le_refl _, by simp, .inl rfl⟩
  | h :: hs, hb => by
    obtain ⟨w, w0, w1, hin, hend⟩ := entry_point b a hs fun g hg => hb g (List.mem_cons_of_mem _ hg)
    have h0 := hb h (by simp)
    rcases le_or_gt 0 (h.depth (sightPoint b a w)) with hw | hw
    · refine ⟨w, w0, w1, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with e | e
        · subst e; exact hw
        · exact hin g e
      · rcases hend with e | ⟨g, hg, hz⟩
        · exact .inl e
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, hz⟩
    · rw [Face.depth_sightPoint] at hw
      have hd : h.depth a - h.depth b < 0 := by
        by_contra hc
        have := mul_nonneg w0 (not_lt.mp hc); linarith
      have hw1 : w * (h.depth a - h.depth b) ≥ 1 * (h.depth a - h.depth b) := mul_le_mul_of_nonpos_right w1 hd.le
      have ha : h.depth a < 0 := by linarith
      have hpos : 0 < h.depth b - h.depth a := by linarith
      set v := h.depth b / (h.depth b - h.depth a) with hv
      have v0 : 0 ≤ v := div_nonneg h0 hpos.le
      have hve : v * (h.depth b - h.depth a) = h.depth b := div_mul_cancel₀ _ hpos.ne'
      have hvw : v ≤ w := by
        rw [hv, div_le_iff₀ hpos]; nlinarith
      have hz : h.depth (sightPoint b a v) = 0 := by rw [Face.depth_sightPoint]; linarith
      refine ⟨v, v0, hvw.trans w1, ?_, .inr ⟨h, by simp, hz, ha⟩⟩
      intro g hg
      rcases List.mem_cons.mp hg with e | e
      · subst e; exact hz.ge
      · have h1 := hin g e
        rw [Face.depth_sightPoint] at h1 ⊢
        exact lin_nonneg (hb g hg) h1 v0 hvw

/-! ## Bounds at the entry point -/

section Entry
variable {A B : Box} {a b : Pt} (hA : InBoxP A a) (hB : InBoxP B b) {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1)
include hA hB w0 w1

theorem le_reach : ∀ (hs : List Face) (m : ℚ), w ≤ (m : ℝ) → (∀ h ∈ hs, 0 ≤ h.depth b) → (∀ h ∈ hs, 0 ≤ h.depth (sightPoint b a w)) →
    w ≤ ((hs.foldl (fun w g => if g.most A < 0 then min w (g.most B / (g.most B - g.most A)) else w) m : ℚ) : ℝ)
  | [], m, hm, _, _ => hm
  | g :: hs, m, hm, hb, hx => by
    refine le_reach hs _ ?_ (fun h hh => hb h (List.mem_cons_of_mem _ hh)) fun h hh => hx h (List.mem_cons_of_mem _ hh)
    dsimp only
    split
    · rename_i hn
      rw [Rat.cast_min]
      refine le_min hm ?_
      have hn' : (g.most A : ℝ) < 0 := by exact_mod_cast hn
      have h1 := g.depth_le hA
      have h2 := g.depth_le hB
      have h3 := hb g (by simp)
      have h4 := hx g (by simp)
      rw [Face.depth_sightPoint] at h4
      push_cast
      rw [le_div_iff₀ (by linarith)]
      have e1 := mul_le_mul_of_nonneg_left h1 w0
      have e2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr w1)
      nlinarith
    · exact hm

theorem least_reach (h : Face) (hl : 0 ≤ h.least B) (hz : h.depth (sightPoint b a w) = 0) (ha : h.depth a ≤ 0) :
    ((h.least B / (h.least B - h.least A) : ℚ) : ℝ) ≤ w := by
  have hl' : (0 : ℝ) ≤ (h.least B : ℝ) := by exact_mod_cast hl
  have h1 := h.le_depth hA
  have h2 := h.le_depth hB
  rw [Face.depth_sightPoint] at hz
  push_cast
  rcases (show (0 : ℝ) ≤ (h.least B : ℝ) - h.least A by linarith).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact w0
  rw [div_le_iff₀ h0]
  have e1 := mul_le_mul_of_nonneg_left h1 w0
  have e2 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr w1)
  nlinarith

theorem mix_lo {u v : ℚ} (hu : (u : ℝ) ≤ w) (hv : w ≤ (v : ℝ)) (k : Coord) :
    (((mixV min A.lo B.lo u v).on k : ℚ) : ℝ) ≤ sightPoint b a w k := by
  have key : ∀ p q : ℚ, (q : ℝ) ≤ a k → (p : ℝ) ≤ b k →
      ((min (p + u * (q - p)) (p + v * (q - p)) : ℚ) : ℝ) ≤ sightPoint b a w k := by
    intro p q hq hp
    have e1 := mul_le_mul_of_nonneg_left hq w0
    have e2 := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr w1)
    have e3 : (p : ℝ) + w * (q - p) ≤ sightPoint b a w k := by unfold sightPoint; nlinarith
    refine le_trans ?_ e3
    push_cast
    rcases le_total (0 : ℝ) ((q : ℝ) - p) with h | h
    · exact (min_le_left _ _).trans (by have := mul_le_mul_of_nonneg_right hu h; linarith)
    · exact (min_le_right _ _).trans (by have := mul_le_mul_of_nonpos_right hv h; linarith)
  cases k
  · exact key _ _ (hA .x).1 (hB .x).1
  · exact key _ _ (hA .y).1 (hB .y).1
  · exact key _ _ (hA .z).1 (hB .z).1

theorem mix_hi {u v : ℚ} (hu : (u : ℝ) ≤ w) (hv : w ≤ (v : ℝ)) (k : Coord) :
    sightPoint b a w k ≤ (((mixV max A.hi B.hi u v).on k : ℚ) : ℝ) := by
  have key : ∀ p q : ℚ, a k ≤ (q : ℝ) → b k ≤ (p : ℝ) →
      sightPoint b a w k ≤ ((max (p + u * (q - p)) (p + v * (q - p)) : ℚ) : ℝ) := by
    intro p q hq hp
    have e1 := mul_le_mul_of_nonneg_left hq w0
    have e2 := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr w1)
    have e3 : sightPoint b a w k ≤ (p : ℝ) + w * (q - p) := by unfold sightPoint; nlinarith
    refine e3.trans ?_
    push_cast
    rcases le_total (0 : ℝ) ((q : ℝ) - p) with h | h
    · exact le_trans (by have := mul_le_mul_of_nonneg_right hv h; linarith) (le_max_right _ _)
    · exact le_trans (by have := mul_le_mul_of_nonpos_right hu h; linarith) (le_max_left _ _)
  cases k
  · exact key _ _ (hA .x).2 (hB .x).2
  · exact key _ _ (hA .y).2 (hB .y).2
  · exact key _ _ (hA .z).2 (hB .z).2

end Entry

theorem clip_sound (q : Pt) : ∀ (hs : List Face) (b : Box), InBoxP b q → (∀ h ∈ hs, 0 ≤ h.depth q) → InBoxP (hs.foldl clipFace b) q
  | [], _, h, _ => h
  | g :: hs, b, h, hq => by
    refine clip_sound q hs _ ?_ fun f hf => hq f (List.mem_cons_of_mem _ hf)
    have hg := hq g (by simp)
    unfold Face.depth at hg
    unfold clipFace
    split
    · rename_i e
      rw [if_pos e] at hg
      exact inBox_put_hi h (by rw [Rat.cast_min]; exact le_min (h _).2 (by linarith))
    · rename_i e
      rw [if_neg e] at hg
      exact inBox_put_lo h (by rw [Rat.cast_max]; exact max_le (h _).1 (by linarith))

theorem leaks_sound (ws : List Box) {A B : Box} {a b : Pt} (hA : InBoxP A a) (hB : InBoxP B b) {hs : List Face} {h : Face}
    {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (hl : 0 ≤ h.least B) {v : ℚ} (hv : w ≤ (v : ℝ)) (hin : ∀ g ∈ hs, 0 ≤ g.depth (sightPoint b a w))
    (hz : h.depth (sightPoint b a w) = 0) (ha : h.depth a ≤ 0) :
    (∃ p ∈ ws, InBoxP p (sightPoint b a w)) ∨ ∃ l ∈ leaks ws A B hs v h, InBoxP l (sightPoint b a w) := by
  have hu := least_reach hA hB w0 w1 h hl hz ha
  have n1 : ¬0 < h.least A := fun hc => by
    have : (0 : ℝ) < (h.least A : ℝ) := by exact_mod_cast hc
    linarith [h.le_depth hA]
  have n2 : ¬v < h.least B / (h.least B - h.least A) := fun hc => by
    have : (v : ℝ) < ((h.least B / (h.least B - h.least A) : ℚ) : ℝ) := by exact_mod_cast hc
    linarith
  unfold leaks
  rw [if_neg n1]
  simp only [if_neg n2]
  refine minusAll_sound _ ws _ ⟨_, List.mem_singleton.mpr rfl, ?_⟩
  have hc : sightPoint b a w h.axis = (h.c : ℝ) := by
    unfold Face.depth at hz
    split at hz <;> linarith
  have h1 := clip_sound (sightPoint b a w) hs ⟨"", mixV min A.lo B.lo _ v, mixV max A.hi B.hi _ v⟩
    (fun k => ⟨mix_lo hA hB w0 w1 hu hv k, mix_hi hA hB w0 w1 hu hv k⟩) hin
  exact inBox_put_hi (inBox_put_lo h1 hc.ge) hc.le

theorem fewLeaks_mem (ws : List Box) (A B : Box) (hs : List Face) (v : ℚ) : ∀ (gs : List Face) (k : ℕ) (ls : List Box),
    fewLeaks ws A B hs v k gs = some ls → ∀ h ∈ gs, ∀ l ∈ leaks ws A B hs v h, l ∈ ls
  | [], _, _, _, _, hh, _, _ => by simp at hh
  | g :: gs, k, ls, he, h, hh, l, hl => by
    simp only [fewLeaks] at he
    split at he
    · obtain ⟨rest, hr, e⟩ := Option.map_eq_some_iff.mp he
      subst e
      rcases List.mem_cons.mp hh with e | e
      · subst e; exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (fewLeaks_mem ws A B hs v gs _ rest hr h e l hl)
    · simp at he

/-- The room argument. -/
theorem hidden_sound (ws : List Box) (ps : List Planes) : ∀ (n : ℕ) (A B : Box), hidden ws ps n A B = true →
    ∀ a b, InBoxP A a → InBoxP B b → SightBlockedP ws a b
  | 0, _, _, h => by simp [hidden] at h
  | n + 1, A, B, h => by
    intro a b hA hB
    simp only [hidden, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨hs, -, ⟨⟨g, hg, hgA⟩, hins⟩, hl⟩ := h
    have hb0 : ∀ f ∈ hs, 0 ≤ f.depth b := fun f hf =>
      le_trans (by exact_mod_cast hins f hf) (f.le_depth hB)
    obtain ⟨w, w0, w1, hin, hend⟩ := entry_point b a hs hb0
    have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ p : Box, InBoxP p (sightPoint a (sightPoint b a w) s) → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ InBoxP p (sightPoint a b t) := by
      intro s s0 s1 p hp
      refine ⟨s * (1 - w), mul_nonneg s0 (by linarith), by nlinarith, fun k => ?_⟩
      have e : sightPoint a b (s * (1 - w)) k = sightPoint a (sightPoint b a w) s k := by unfold sightPoint; ring
      rw [e]; exact hp k
    have hex : ∃ f ∈ hs, f.depth (sightPoint b a w) = 0 ∧ f.depth a ≤ 0 := by
      rcases hend with e | ⟨f, hf, hz, hfa⟩
      · have h1 := hin g hg
        have h2 := g.depth_le hA
        have h3 : (g.most A : ℝ) ≤ 0 := by exact_mod_cast hgA
        rw [Face.depth_sightPoint, e] at h1
        exact ⟨g, hg, by rw [Face.depth_sightPoint, e]; linarith, by linarith⟩
      · exact ⟨f, hf, hz, hfa.le⟩
    obtain ⟨f, hf, hz, hfa⟩ := hex
    · have hv : w ≤ ((roomReach A B hs : ℚ) : ℝ) := le_reach hA hB w0 w1 hs 1 (by simpa using w1) hb0 hin
      split at hl
      · rename_i ls hls
        simp only [Bool.and_eq_true, List.all_eq_true] at hl
        rcases leaks_sound ws hA hB w0 w1 (hins f hf) hv hin hz hfa with ⟨p, hp, hpx⟩ | ⟨l, hlm, hlx⟩
        · obtain ⟨t, t0, t1, ht⟩ := key 1 zero_le_one le_rfl p (by
            intro k
            have e : sightPoint a (sightPoint b a w) 1 k = sightPoint b a w k := by unfold sightPoint; ring
            rw [e]; exact hpx k)
          exact ⟨p, hp, t, t0, t1, ht⟩
        · have hm := fewLeaks_mem ws A B hs _ hs _ ls hls f hf l hlm
          obtain ⟨p, hp, s, s0, s1, hs'⟩ := hidden_sound ws ps n A l (hl.2 l hm) a _ hA hlx
          obtain ⟨t, t0, t1, ht⟩ := key s s0 s1 p hs'
          exact ⟨p, hp, t, t0, t1, ht⟩
      · simp at hl

/-! ## Halving -/

theorem run_shell {a b : Vec3} {r : ℚ} (hr : 0 ≤ r) {q : Pt} (h : (SightCell.run a b r).Has q) : InBoxP (SightCell.run a b r).shell q := by
  obtain ⟨t, t0, t1, hd⟩ := h
  have hr' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have near : ∀ {u : ℝ}, u ^ 2 ≤ (r : ℝ) ^ 2 → -(r : ℝ) ≤ u ∧ u ≤ r := fun h => abs_le.mp (abs_le_of_sq_le_sq h hr')
  have sx := sq_nonneg (q .x - sightPoint a.pt b.pt t .x)
  have sy := sq_nonneg (q .y - sightPoint a.pt b.pt t .y)
  have sz := sq_nonneg (q .z - sightPoint a.pt b.pt t .z)
  have line : ∀ m n : ℚ, ((min m n : ℚ) : ℝ) ≤ m + t * (n - m) ∧ (m : ℝ) + t * (n - m) ≤ ((max m n : ℚ) : ℝ) := by
    intro m n
    push_cast
    rcases le_total (m : ℝ) n with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨by nlinarith, by nlinarith⟩
  intro k
  cases k
  · have h1 := near (by linarith : (q .x - sightPoint a.pt b.pt t .x) ^ 2 ≤ (r : ℝ) ^ 2)
    have h2 := line a.x b.x
    simp only [sightPoint, Vec3.pt, Vec3.on, SightCell.shell, segBox] at h1 ⊢
    push_cast at h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := near (by linarith : (q .y - sightPoint a.pt b.pt t .y) ^ 2 ≤ (r : ℝ) ^ 2)
    have h2 := line a.y b.y
    simp only [sightPoint, Vec3.pt, Vec3.on, SightCell.shell, segBox] at h1 ⊢
    push_cast at h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := near (by linarith : (q .z - sightPoint a.pt b.pt t .z) ^ 2 ≤ (r : ℝ) ^ 2)
    have h2 := line a.z b.z
    simp only [sightPoint, Vec3.pt, Vec3.on, SightCell.shell, segBox] at h1 ⊢
    push_cast at h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem shell_sound {c : SightCell} (hc : c.ok = true) {q : Pt} (h : c.Has q) : InBoxP c.shell q := by
  cases c with
  | box b => exact h
  | run a b r => exact run_shell (by simpa [SightCell.ok] using hc) h

theorem halves_box (b : Box) (k : Coord) (c : ℚ) {q : Pt} (h : InBoxP b q) : InBoxP (below b k c) q ∨ InBoxP (above b k c) q := by
  rcases le_total (q k) (c : ℝ) with h1 | h1
  · exact .inl (inBox_put_hi h h1)
  · exact .inr (inBox_put_lo h h1)

theorem sightPoint_lerp_left (a b : Vec3) (s : ℚ) (t : ℝ) (k : Coord) :
    sightPoint a.pt (lerp a b s).pt t k = sightPoint a.pt b.pt (t * s) k := by
  cases k <;> simp only [sightPoint, Vec3.pt, Vec3.on, lerp] <;> push_cast <;> ring

theorem sightPoint_lerp_right (a b : Vec3) (s : ℚ) (t : ℝ) (k : Coord) :
    sightPoint (lerp a b s).pt b.pt t k = sightPoint a.pt b.pt (s + t * (1 - s)) k := by
  cases k <;> simp only [sightPoint, Vec3.pt, Vec3.on, lerp] <;> push_cast <;> ring

theorem halves_sound {c c1 c2 : SightCell} {s : SightCut} (h : c.halves s = some (c1, c2)) (hc : c.ok = true) :
    c1.ok = true ∧ c2.ok = true ∧ ∀ q, c.Has q → c1.Has q ∨ c2.Has q := by
  cases c with
  | box b =>
    cases s with
    | across k m =>
      simp only [SightCell.halves, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, fun q hq => halves_box b k m hq⟩
    | along t => simp [SightCell.halves] at h
  | run a b r =>
    cases s with
    | across k m => simp [SightCell.halves] at h
    | along s =>
      simp only [SightCell.halves] at h
      split at h
      · rename_i hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have s0 : (0 : ℝ) < s := by exact_mod_cast hs.1
        have s1 : (s : ℝ) < 1 := by exact_mod_cast hs.2
        refine ⟨hc, hc, fun q ⟨t, t0, t1, hd⟩ => ?_⟩
        rcases le_total t (s : ℝ) with ht | ht
        · refine .inl ⟨t / s, div_nonneg t0 s0.le, (div_le_one s0).mpr ht, ?_⟩
          simp only [sightPoint_lerp_left, div_mul_cancel₀ t s0.ne']
          exact hd
        · refine .inr ⟨(t - s) / (1 - s), div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith), ?_⟩
          have e : (s : ℝ) + (t - s) / (1 - s) * (1 - s) = t := by
            rw [div_mul_cancel₀ _ (by linarith : (1 : ℝ) - s ≠ 0)]; ring
          simp only [sightPoint_lerp_right, e]
          exact hd
      · simp at h

theorem hiddenAny_sound {ws : List Box} {ps : List Planes} {A B : Box} (h : hiddenAny ws ps A B = true) :
    ∀ a b, InBoxP A a → InBoxP B b → SightBlockedP ws a b := by
  simp only [hiddenAny, Bool.or_eq_true] at h
  rcases h with h | h
  · exact hidden_sound ws ps 1 A B h
  · exact hidden_sound ws ps 2 A B h

theorem cellHidden_sound {ws : List Box} {ps : List Planes} {n : ℕ} {A : Box} {c : SightCell} (h : cellHidden ws ps n A c = true)
    (hc : c.ok = true) : ∀ a q, InBoxP A a → c.Has q → SightBlockedP ws a q := by
  intro a q ha hq
  have hs := shell_sound hc hq
  cases c with
  | box b => exact hiddenAny_sound h a q ha hs
  | run u v r =>
    simp only [cellHidden] at h
    split at h
    · exact hidden_sound ws ps 1 A _ h a q ha hs
    · exact hiddenAny_sound h a q ha hs

theorem cover_sound (ws : List Box) (ps : List Planes) : ∀ (n : ℕ) (A : Box) (c : SightCell), cover ws ps n A c = true → c.ok = true →
    ∀ a q, InBoxP A a → c.Has q → SightBlockedP ws a q
  | 0, A, c, h, hc => cellHidden_sound (by simpa [cover] using h) hc
  | n + 1, A, c, h, hc => by
    intro a q ha hq
    simp only [cover, Bool.and_eq_true, Bool.or_eq_true] at h
    replace h := h.2
    rcases h with h | h
    · exact cellHidden_sound h hc a q ha hq
    · split at h
      · simp only [Bool.and_eq_true] at h
        rcases halves_box A (widest A).1 ((A.lo.on (widest A).1 + A.hi.on (widest A).1) / 2) ha with h1 | h1
        · exact cover_sound ws ps n _ c h.1 hc a q h1 hq
        · exact cover_sound ws ps n _ c h.2 hc a q h1 hq
      · split at h
        · rename_i c1 c2 he
          simp only [Bool.and_eq_true] at h
          obtain ⟨o1, o2, hs⟩ := halves_sound he hc
          rcases hs q hq with h1 | h1
          · exact cover_sound ws ps n A c1 h.1 o1 a q ha h1
          · exact cover_sound ws ps n A c2 h.2 o2 a q ha h1
        · simp at h

/-! ## A segment that misses every panel -/

theorem stretch_sound (w : Box) (p q : Vec3) (T : ℚ × ℚ) (k : Coord) {t : ℝ} (h1 : (T.1 : ℝ) ≤ t) (h2 : t ≤ (T.2 : ℝ))
    (hw : (w.lo.on k : ℝ) ≤ sightPoint p.pt q.pt t k ∧ sightPoint p.pt q.pt t k ≤ (w.hi.on k : ℝ)) :
    (((stretch w p q T k).1 : ℚ) : ℝ) ≤ t ∧ t ≤ (((stretch w p q T k).2 : ℚ) : ℝ) := by
  simp only [sightPoint, Vec3.pt] at hw
  unfold stretch
  by_cases hd : q.on k - p.on k = 0
  · have hd' : (q.on k : ℝ) - (p.on k : ℝ) = 0 := by exact_mod_cast hd
    rw [hd', mul_zero, add_zero] at hw
    have : w.lo.on k ≤ p.on k ∧ p.on k ≤ w.hi.on k := ⟨by exact_mod_cast hw.1, by exact_mod_cast hw.2⟩
    simp only [hd, if_true, this, and_self]
    exact ⟨h1, h2⟩
  · simp only [if_neg hd]
    push_cast
    rcases lt_or_gt_of_ne hd with h | h
    · have h' : (q.on k : ℝ) - (p.on k : ℝ) < 0 := by exact_mod_cast h
      have e1 : t ≤ ((w.lo.on k : ℝ) - p.on k) / (q.on k - p.on k) := by rw [le_div_iff_of_neg h']; linarith
      have e2 : ((w.hi.on k : ℝ) - p.on k) / (q.on k - p.on k) ≤ t := by rw [div_le_iff_of_neg h']; linarith
      exact ⟨max_le h1 ((min_le_right _ _).trans e2), le_min h2 (e1.trans (le_max_left _ _))⟩
    · have h' : 0 < (q.on k : ℝ) - (p.on k : ℝ) := by exact_mod_cast h
      have e1 : ((w.lo.on k : ℝ) - p.on k) / (q.on k - p.on k) ≤ t := by rw [div_le_iff₀ h']; linarith
      have e2 : t ≤ ((w.hi.on k : ℝ) - p.on k) / (q.on k - p.on k) := by rw [le_div_iff₀ h']; linarith
      exact ⟨max_le h1 ((min_le_left _ _).trans e1), le_min h2 (e2.trans (le_max_right _ _))⟩

theorem missesBox_sound {w : Box} {p q : Vec3} (h : missesBox w p q = true) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ¬InBoxP w (sightPoint p.pt q.pt t) := by
  intro hw
  simp only [missesBox, Coord.all, List.foldl, decide_eq_true_eq] at h
  have a := stretch_sound w p q (0, 1) .x (by simpa using t0) (by simpa using t1) (hw .x)
  have b := stretch_sound w p q _ .y a.1 a.2 (hw .y)
  have c := stretch_sound w p q _ .z b.1 b.2 (hw .z)
  have h' : (((stretch w p q (stretch w p q (stretch w p q (0, 1) .x) .y) .z).2 : ℚ) : ℝ) <
      (((stretch w p q (stretch w p q (stretch w p q (0, 1) .x) .y) .z).1 : ℚ) : ℝ) := by exact_mod_cast h
  linarith [c.1, c.2]

theorem boxPoints_sound {b : Box} {p : Vec3} (h : p ∈ boxPoints b) : InBoxP b p.pt := by
  simp only [boxPoints, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at h
  intro k
  have := h.2 k (mem_coords k)
  exact ⟨by simpa [Vec3.pt] using this.1, by simpa [Vec3.pt] using this.2⟩

theorem points_sound {c : SightCell} {q : Vec3} (h : q ∈ c.points) : c.Has q.pt := by
  cases c with
  | box b => exact boxPoints_sound h
  | run a b r =>
    simp only [SightCell.points, List.mem_map] at h
    obtain ⟨s, hs, rfl⟩ := h
    have hr : (0 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := by
      simp only [runFractions, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num
    refine ⟨s, hr.1, hr.2, ?_⟩
    have e : ∀ k, (lerp a b s).pt k - sightPoint a.pt b.pt s k = 0 := by
      intro k
      cases k <;> simp only [sightPoint, Vec3.pt, Vec3.on, lerp] <;> push_cast <;> ring
    simp only [e]
    nlinarith [sq_nonneg (r : ℝ)]

/-! ## The entry -/

def HiddenP (ws : List Box) (A : Box) (c : SightCell) : Prop := ∀ a q, InBoxP A a → c.Has q → SightBlockedP ws a q

theorem SightBlockedP.mono {ws vs : List Box} {a q : Pt} (h : ∀ w ∈ ws, w ∈ vs) (H : SightBlockedP ws a q) : SightBlockedP vs a q := by
  obtain ⟨w, hw, rest⟩ := H
  exact ⟨w, h w hw, rest⟩

theorem witness_no {ws : List Box} {A : Box} {c : SightCell} (h : (sightWitness ws A c).isSome = true) : ¬ HiddenP ws A c := by
  intro hp
  obtain ⟨⟨p, q⟩, hs⟩ := Option.isSome_iff_exists.mp h
  have h1 := List.mem_of_find?_eq_some hs
  have h2 := List.find?_some hs
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h1
  obtain ⟨p', hp', q', hq', rfl, rfl⟩ := h1
  simp only [List.all_eq_true] at h2
  obtain ⟨w, hw, t, t0, t1, ht⟩ := hp _ _ (boxPoints_sound hp') (points_sound hq')
  exact missesBox_sound (h2 w hw) t0 t1 ht

theorem sight_decides (ws : List Box) (A : Box) (c : SightCell) : Decides (sightTri ws A c) (HiddenP ws A c) := by
  unfold sightTri
  dsimp only
  generalize planesOf _ = ps          -- any planes will do
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact ⟨(fun e => nomatch e), fun _ => witness_no h.2⟩
  · split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact ⟨fun _ a q ha hq => (cover_sound _ _ _ A c h.2 h.1 a q ha hq).mono fun w hw => List.mem_of_mem_filter hw, fun e => nomatch e⟩
    · split
      · rename_i h
        exact ⟨(fun e => nomatch e), fun _ => witness_no h⟩
      · exact Decides.unknown _

/-- Every segment from a driver box to a listed part meets a firewall or Floor Closeout box. -/
def L_T_1_8_2.Spec (d : Design) : Prop := ∃ t, d.driverTemplate = some t ∧ partsWith d .firewall ≠ [] ∧ sightParts d ≠ [] ∧
  ∀ q ∈ sightParts d, ∀ A ∈ driverBoxes d t, ∀ c ∈ q.2, HiddenP (sightPanels d) A c

theorem allStop_eq (l : List α) (f : α → Tri) : allStop l f = Tri.all l f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have e : Tri.all (x :: xs) f = (f x).and (Tri.all xs f) := rfl
    rw [e, allStop, ih]
    cases f x <;> cases Tri.all xs f <;> rfl

theorem L_T_1_8_2.decides (d : Design) : Decides (L_T_1_8_2.decide d) (L_T_1_8_2.Spec d) := by
  unfold L_T_1_8_2.Spec
  simp only [L_T_1_8_2, seenTri, allStop_eq]
  split
  · exact Decides.unknown _
  · rename_i t ht
    split
    · exact Decides.unknown _
    · rename_i he
      simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at he
      refine (Decides.all fun q _ => Decides.all fun A _ => Decides.all fun c _ => sight_decides (sightPanels d) A c).congr ?_
      exact ⟨fun h => ⟨t, ht, he.1, he.2, h⟩, fun ⟨t', ht', _, _, h⟩ => by
        rw [ht] at ht'; cases ht'; exact h⟩

end Fsae
