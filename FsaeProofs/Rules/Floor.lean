import FsaeProofs.Rules.Drivetrain

/-!
# Floor Closeout (T.1.7) and firewall sealing (T.1.8.6.a): statements and proofs

T.1.7.2 is stated over ℝ: every point of the floor area, in plan, is under some floor panel. A pass
comes from `planCover_sound`; a fail from a rational point that no panel is over.
-/

namespace Fsae

/-- `(x, y)` is under the box, in plan. -/
def UnderPlan (f : Part) (x y : ℝ) : Prop :=
  ((f.min.x : ℝ) ≤ x ∧ x ≤ f.max.x) ∧ (f.min.y : ℝ) ≤ y ∧ y ≤ f.max.y

/-- `(x, y)` is in the closed plan rectangle. -/
def InRectR (r : PlanRect) (x y : ℝ) : Prop :=
  ((r.xlo : ℝ) ≤ x ∧ x ≤ r.xhi) ∧ (r.ylo : ℝ) ≤ y ∧ y ≤ r.yhi

theorem empty_rect {r : PlanRect} (h : (decide (r.xhi < r.xlo) || decide (r.yhi < r.ylo)) = true) (x y : ℝ) :
    ¬InRectR r x y := by
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rintro ⟨⟨a, b⟩, c, e⟩
  rcases h with h | h
  · have : (r.xhi : ℝ) < r.xlo := by exact_mod_cast h
    linarith
  · have : (r.yhi : ℝ) < r.ylo := by exact_mod_cast h
    linarith

/-- `planCover` is sound: every real point of the rectangle is under one of the boxes. -/
theorem planCover_sound : ∀ (fs : List Part) (r : PlanRect), planCover fs r = true →
    ∀ x y : ℝ, InRectR r x y → ∃ f ∈ fs, UnderPlan f x y
  | [], r, h, x, y, hp => absurd hp (empty_rect (by simpa only [planCover] using h) x y)
  | f :: fs, r, h, x, y, hp => by
    rw [planCover, Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd hp (empty_rect h x y)
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 h2 h3 h4
    have rest : ∀ r' : PlanRect, planCover fs r' = true → InRectR r' x y → ∃ g ∈ f :: fs, UnderPlan g x y := by
      intro r' hr hi
      obtain ⟨g, hg, hu⟩ := planCover_sound fs r' hr x y hi
      exact ⟨g, List.mem_cons_of_mem _ hg, hu⟩
    obtain ⟨⟨a, b⟩, c, e⟩ := hp
    by_cases x1 : x < f.min.x
    · rcases h1 with h1 | h1
      · have : (f.min.x : ℝ) ≤ r.xlo := by exact_mod_cast h1
        linarith
      · exact rest _ h1 ⟨⟨a, by push_cast; exact le_min b x1.le⟩, c, e⟩
    by_cases x2 : (f.max.x : ℝ) < x
    · rcases h2 with h2 | h2
      · have : (r.xhi : ℝ) ≤ f.max.x := by exact_mod_cast h2
        linarith
      · exact rest _ h2 ⟨⟨by push_cast; exact max_le a x2.le, b⟩, c, e⟩
    have x1' := not_lt.mp x1
    have x2' := not_lt.mp x2
    by_cases y1 : y < f.min.y
    · rcases h3 with h3 | h3
      · have : (f.min.y : ℝ) ≤ r.ylo := by exact_mod_cast h3
        linarith
      · exact rest _ h3 ⟨⟨by push_cast; exact max_le a x1', by push_cast; exact le_min b x2'⟩, c,
          by push_cast; exact le_min e y1.le⟩
    by_cases y2 : (f.max.y : ℝ) < y
    · rcases h4 with h4 | h4
      · have : (r.yhi : ℝ) ≤ f.max.y := by exact_mod_cast h4
        linarith
      · exact rest _ h4 ⟨⟨by push_cast; exact max_le a x1', by push_cast; exact le_min b x2'⟩,
          by push_cast; exact max_le c y2.le, e⟩
    exact ⟨f, List.mem_cons_self, ⟨x1', x2'⟩, not_lt.mp y1, not_lt.mp y2⟩

/-- A point `holeIn` returns is one where `ok` holds, and is under none of the boxes. -/
theorem holeIn_spec {fs : List Part} {ok : ℚ → ℚ → Bool} {core : PlanRect} {p : ℚ × ℚ} (h : holeIn fs ok core = some p) :
    ok p.1 p.2 = true ∧ ∀ f ∈ fs, ¬UnderPlan f p.1 p.2 := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨⟨hr, _⟩, hf⟩ := hp
  refine ⟨hr, ?_⟩
  rintro f hm ⟨⟨a, b⟩, c, e⟩
  have a' : f.min.x ≤ p.1 := by exact_mod_cast a
  have b' : p.1 ≤ f.max.x := by exact_mod_cast b
  have c' : f.min.y ≤ p.2 := by exact_mod_cast c
  have e' : p.2 ≤ f.max.y := by exact_mod_cast e
  have hn := hf f hm
  have : underGrown (3 / 2) f p.1 p.2 = true := by
    simp only [underGrown, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  rw [this] at hn
  exact Bool.noConfusion hn

/-! ## T.1.7.2 -/

/-- The x on the segment nearest to `x`. -/
noncomputable def nearXR (a b : Vec3) (x : ℝ) : ℝ := max (min (a.x : ℝ) b.x) (min (max (a.x : ℝ) b.x) x)

/-- `e` is the y of a side of a chassis tube at `x`: its centreline at the nearest x it reaches, which is at most half its diameter away,
and half its diameter to either side. -/
def EdgeAt (d : Design) (x e : ℝ) : Prop :=
  ∃ m ∈ d.members, ∃ s ∈ m.segments, |x - nearXR (d.pos s.start) (d.pos s.stop) x| ≤ (m.profile.od : ℝ) / 2 ∧ ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧
    nearXR (d.pos s.start) (d.pos s.stop) x = (d.pos s.start).x + t * ((d.pos s.stop).x - (d.pos s.start).x) ∧
    (e = (d.pos s.start).y + t * ((d.pos s.stop).y - (d.pos s.start).y) - m.profile.od / 2 ∨
     e = (d.pos s.start).y + t * ((d.pos s.stop).y - (d.pos s.start).y) + m.profile.od / 2)

/-- `(x, y)` is where the floor must be: `x` from `lo` to `hi`, and `y` between two tubes' sides at `x`, 3 mm in from each. -/
def FloorAt (d : Design) (lo hi : ℚ) (x y : ℝ) : Prop :=
  ((lo : ℝ) ≤ x ∧ x ≤ hi) ∧ ∃ a b, EdgeAt d x a ∧ EdgeAt d x b ∧ a + edgeGap ≤ y ∧ y ≤ b - edgeGap

theorem floorMin_le (l : List ℚ) (a : ℚ) : l.foldl min a ≤ a ∧ ∀ x ∈ l, l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => exact ⟨le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (min a b)
    refine ⟨h1.trans (min_le_left _ _), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.trans (min_le_right _ _)
    · exact h2 x hx

theorem le_floorMax (l : List ℚ) (a : ℚ) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact ⟨le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (max a b)
    refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right _ _).trans h1
    · exact h2 x hx

theorem floorPick (f : ℚ → ℚ → ℚ) (hf : ∀ a b, f a b = a ∨ f a b = b) (l : List ℚ) (a : ℚ) : l.foldl f a = a ∨ l.foldl f a ∈ l := by
  induction l generalizing a with
  | nil => exact .inl rfl
  | cons b l ih =>
    rcases ih (f a b) with h | h
    · rcases hf a b with e | e
      · exact .inl (by rw [List.foldl_cons, h, e])
      · exact .inr (by rw [List.foldl_cons, h, e]; exact List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem floorPick_mem (f : ℚ → ℚ → ℚ) (hf : ∀ a b, f a b = a ∨ f a b = b) {l : List ℚ} (hl : l ≠ []) : l.foldl f (l.headD 0) ∈ l := by
  rcases floorPick f hf l (l.headD 0) with h | h
  · rw [h]
    cases l with
    | nil => exact absurd rfl hl
    | cons a l => exact List.mem_cons_self
  · exact h

theorem nearX_cast (a b : Vec3) (x : ℚ) : ((nearX a b x : ℚ) : ℝ) = nearXR a b x := by unfold nearX nearXR; push_cast; rfl

theorem nearXR_mono (a b : Vec3) {x y : ℝ} (h : x ≤ y) : nearXR a b x ≤ nearXR a b y := max_le_max le_rfl (min_le_min le_rfl h)

theorem nearXR_mem (a b : Vec3) (x : ℝ) : min (a.x : ℝ) b.x ≤ nearXR a b x ∧ nearXR a b x ≤ max (a.x : ℝ) b.x :=
  ⟨le_max_left _ _, max_le (min_le_max) (min_le_left _ _)⟩

/-- Every tube side at a point of `[lo, hi]` lies between two of the listed ones. -/
theorem edgesOver_span {d : Design} {lo hi : ℚ} {x e : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) (h : EdgeAt d x e) :
    ∃ p ∈ edgesOver d lo hi, ∃ q ∈ edgesOver d lo hi, (p : ℝ) ≤ e ∧ e ≤ q := by
  obtain ⟨m, hm, s, hs, hr, t, ⟨t0, t1⟩, hx, he⟩ := h
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have c0 : 0 ≤ m.profile.od := by
    have : (0 : ℝ) ≤ m.profile.od := by linarith
    exact_mod_cast this
  obtain ⟨hlo', hhi'⟩ := nearXR_mem (d.pos s.start) (d.pos s.stop) x
  have hL' := nearXR_mono (d.pos s.start) (d.pos s.stop) h1
  have hH' := nearXR_mono (d.pos s.start) (d.pos s.stop) h2
  have c1 : min (d.pos s.start).x (d.pos s.stop).x - m.profile.od / 2 ≤ hi := by
    have : ((min (d.pos s.start).x (d.pos s.stop).x - m.profile.od / 2 : ℚ) : ℝ) ≤ hi := by push_cast; linarith
    exact_mod_cast this
  have c2 : lo ≤ max (d.pos s.start).x (d.pos s.stop).x + m.profile.od / 2 := by
    have : (lo : ℝ) ≤ ((max (d.pos s.start).x (d.pos s.stop).x + m.profile.od / 2 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set x' := nearXR (d.pos s.start) (d.pos s.stop) x
  have key : ∃ u v : ℚ, (∀ w, w = u ∨ w = v → w - m.profile.od / 2 ∈ edgesOver d lo hi ∧ w + m.profile.od / 2 ∈ edgesOver d lo hi) ∧
      (min u v : ℝ) ≤ (d.pos s.start).y + t * ((d.pos s.stop).y - (d.pos s.start).y) ∧
      (d.pos s.start).y + t * ((d.pos s.stop).y - (d.pos s.start).y) ≤ (max u v : ℝ) := by
    by_cases hv : (d.pos s.start).x = (d.pos s.stop).x
    · refine ⟨(d.pos s.start).y, (d.pos s.stop).y, fun w hw => ?_, ?_, ?_⟩
      · have : ∀ z, z = w - m.profile.od / 2 ∨ z = w + m.profile.od / 2 → z ∈ edgesOver d lo hi := fun z hz => by
          refine List.mem_flatMap.mpr ⟨m, hm, List.mem_flatMap.mpr ⟨s, hs, ?_⟩⟩
          simp only [c0, c1, c2, decide_true, Bool.and_self, if_true, if_pos hv]
          refine List.mem_flatMap.mpr ⟨w, by simpa using hw, by simpa using hz⟩
        exact ⟨this _ (.inl rfl), this _ (.inr rfl)⟩
      · rcases le_total ((d.pos s.start).y : ℝ) (d.pos s.stop).y with c | c
        · rw [min_eq_left c]; nlinarith
        · rw [min_eq_right c]; nlinarith
      · rcases le_total ((d.pos s.start).y : ℝ) (d.pos s.stop).y with c | c
        · rw [max_eq_right c]; nlinarith
        · rw [max_eq_left c]; nlinarith
    · let L := nearX (d.pos s.start) (d.pos s.stop) lo
      let H := nearX (d.pos s.start) (d.pos s.stop) hi
      have hL : (L : ℝ) ≤ x' := by simp only [L]; rw [nearX_cast]; exact hL'
      have hH : x' ≤ (H : ℝ) := by simp only [H]; rw [nearX_cast]; exact hH'
      have hne : ((d.pos s.stop).x : ℝ) - (d.pos s.start).x ≠ 0 := by
        intro h0; exact hv (by exact_mod_cast (sub_eq_zero.mp h0).symm)
      have ht : t = (x' - (d.pos s.start).x) / ((d.pos s.stop).x - (d.pos s.start).x) := by
        rw [hx]; field_simp; ring
      let k : ℝ := ((d.pos s.stop).y - (d.pos s.start).y) / ((d.pos s.stop).x - (d.pos s.start).x)
      have hy : (d.pos s.start).y + t * ((d.pos s.stop).y - (d.pos s.start).y) = (d.pos s.start).y + k * (x' - (d.pos s.start).x) := by
        rw [ht]; simp only [k]; ring
      have hc : ∀ c : ℚ, ((segY (d.pos s.start) (d.pos s.stop) c : ℚ) : ℝ) = (d.pos s.start).y + k * (c - (d.pos s.start).x) := by
        intro c; simp only [segY, k]; push_cast; ring
      refine ⟨segY (d.pos s.start) (d.pos s.stop) L, segY (d.pos s.start) (d.pos s.stop) H, fun w hw => ?_, ?_, ?_⟩
      · have : ∀ z, z = w - m.profile.od / 2 ∨ z = w + m.profile.od / 2 → z ∈ edgesOver d lo hi := fun z hz => by
          refine List.mem_flatMap.mpr ⟨m, hm, List.mem_flatMap.mpr ⟨s, hs, ?_⟩⟩
          simp only [c0, c1, c2, decide_true, Bool.and_self, if_true, if_neg hv]
          refine List.mem_flatMap.mpr ⟨w, by simpa using hw, by simpa using hz⟩
        exact ⟨this _ (.inl rfl), this _ (.inr rfl)⟩
      · rw [hy, hc, hc]
        rcases le_total 0 k with c | c
        · exact (min_le_left _ _).trans (by nlinarith)
        · exact (min_le_right _ _).trans (by nlinarith)
      · rw [hy, hc, hc]
        rcases le_total 0 k with c | c
        · exact le_trans (by nlinarith) (le_max_right _ _)
        · exact le_trans (by nlinarith) (le_max_left _ _)
  obtain ⟨u, v, hw, l1, l2⟩ := key
  have pick : ∀ g : ℚ, g = - (m.profile.od / 2) ∨ g = m.profile.od / 2 →
      e = (d.pos s.start).y + t * ((d.pos s.stop).y - (d.pos s.start).y) + g →
      ∃ p ∈ edgesOver d lo hi, ∃ q ∈ edgesOver d lo hi, (p : ℝ) ≤ e ∧ e ≤ q := by
    intro g hg heg
    have mem : ∀ w, w = u ∨ w = v → w + g ∈ edgesOver d lo hi := fun w h => by
      rcases hg with rfl | rfl
      · rw [← sub_eq_add_neg]; exact (hw w h).1
      · exact (hw w h).2
    refine ⟨min u v + g, mem _ (min_choice u v), max u v + g, mem _ (max_choice u v), ?_, ?_⟩ <;> push_cast <;> linarith
  rcases he with he | he
  · exact pick _ (.inl rfl) (by rw [he]; push_cast; ring)
  · exact pick _ (.inr rfl) (by rw [he]; push_cast; ring)

/-- Every side listed for the single value `x` is a tube's side there. -/
theorem edgesOver_at {d : Design} {x e : ℚ} (h : e ∈ edgesOver d x x) : EdgeAt d x e := by
  obtain ⟨m, hm, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split at h
  swap
  · exact absurd h List.not_mem_nil
  rename_i c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨c0, c1⟩, c2⟩ := c
  have c0R : (0 : ℝ) ≤ m.profile.od := by exact_mod_cast c0
  have c1R : min ((d.pos s.start).x : ℝ) (d.pos s.stop).x - (m.profile.od : ℝ) / 2 ≤ x := by exact_mod_cast c1
  have c2R : (x : ℝ) ≤ max ((d.pos s.start).x : ℝ) (d.pos s.stop).x + (m.profile.od : ℝ) / 2 := by exact_mod_cast c2
  have near : |(x : ℝ) - nearXR (d.pos s.start) (d.pos s.stop) x| ≤ (m.profile.od : ℝ) / 2 := by
    unfold nearXR
    set A := min ((d.pos s.start).x : ℝ) (d.pos s.stop).x
    set B := max ((d.pos s.start).x : ℝ) (d.pos s.stop).x
    have hAB : A ≤ B := min_le_max
    rw [abs_le]
    rcases le_total B x with g | g
    · rw [min_eq_left g, max_eq_right hAB]; constructor <;> linarith
    · rw [min_eq_right g]
      rcases le_total A x with g' | g'
      · rw [max_eq_right g']; constructor <;> linarith
      · rw [max_eq_left g']; constructor <;> linarith
  refine ⟨m, hm, s, hs, near, ?_⟩
  obtain ⟨w, hw, hz⟩ := List.mem_flatMap.mp h
  have fin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nearXR (d.pos s.start) (d.pos s.stop) x = (d.pos s.start).x + t * ((d.pos s.stop).x - (d.pos s.start).x) →
      (w : ℝ) = (d.pos s.start).y + t * ((d.pos s.stop).y - (d.pos s.start).y) → _ := fun t t0 t1 e1 e2 =>
    (⟨t, ⟨t0, t1⟩, e1, by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .inl (by push_cast; rw [e2])
      · rw [List.mem_singleton.mp hz]; exact .inr (by push_cast; rw [e2])⟩ : ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧
    nearXR (d.pos s.start) (d.pos s.stop) x = (d.pos s.start).x + t * ((d.pos s.stop).x - (d.pos s.start).x) ∧
    ((e : ℝ) = (d.pos s.start).y + t * ((d.pos s.stop).y - (d.pos s.start).y) - m.profile.od / 2 ∨
     (e : ℝ) = (d.pos s.start).y + t * ((d.pos s.stop).y - (d.pos s.start).y) + m.profile.od / 2))
  by_cases hv : (d.pos s.start).x = (d.pos s.stop).x
  · rw [if_pos hv] at hw
    have hx : nearXR (d.pos s.start) (d.pos s.stop) x = (d.pos s.start).x := by
      unfold nearXR; rw [← hv, min_self, max_self]; exact max_eq_left (min_le_left _ _)
    have hv' : ((d.pos s.stop).x : ℝ) = (d.pos s.start).x := by exact_mod_cast hv.symm
    rcases List.mem_cons.mp hw with rfl | hw
    · exact fin 0 (le_refl _) zero_le_one (by rw [hx]; ring) (by ring)
    · rw [List.mem_singleton] at hw
      subst hw
      exact fin 1 zero_le_one (le_refl _) (by rw [hx, hv']; ring) (by ring)
  · rw [if_neg hv] at hw
    have hw : w = segY (d.pos s.start) (d.pos s.stop) (nearX (d.pos s.start) (d.pos s.stop) x) := by simpa using hw
    have hne : ((d.pos s.stop).x : ℝ) - (d.pos s.start).x ≠ 0 := by
      intro h0; exact hv (by exact_mod_cast (sub_eq_zero.mp h0).symm)
    obtain ⟨c1', c2'⟩ := nearXR_mem (d.pos s.start) (d.pos s.stop) x
    have ht : 0 ≤ (nearXR (d.pos s.start) (d.pos s.stop) x - (d.pos s.start).x) / ((d.pos s.stop).x - (d.pos s.start).x) ∧
        (nearXR (d.pos s.start) (d.pos s.stop) x - (d.pos s.start).x) / ((d.pos s.stop).x - (d.pos s.start).x) ≤ 1 := by
      rcases lt_or_gt_of_ne hne with c | c
      · have c' : ((d.pos s.stop).x : ℝ) ≤ (d.pos s.start).x := by linarith
        rw [min_eq_right c'] at c1'; rw [max_eq_left c'] at c2'
        exact ⟨div_nonneg_of_nonpos (by linarith) c.le, by rw [div_le_one_of_neg c]; linarith⟩
      · have c' : ((d.pos s.start).x : ℝ) ≤ (d.pos s.stop).x := by linarith
        rw [min_eq_left c'] at c1'; rw [max_eq_right c'] at c2'
        exact ⟨div_nonneg (by linarith) c.le, by rw [div_le_one c]; linarith⟩
    exact fin _ ht.1 ht.2 (by field_simp; ring) (by rw [hw]; simp only [segY]; push_cast; rw [nearX_cast]; ring)

theorem inFloor_spec {d : Design} {lo hi x y : ℚ} (h : inFloor d lo hi x y = true) : FloorAt d lo hi x y := by
  simp only [inFloor, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨hne, h1, h2, h3, h4⟩ := h
  have hne : edgesOver d x x ≠ [] := by intro e; rw [e] at hne; exact absurd hne (by decide)
  have cc := fun {a b : ℚ} (h : a ≤ b) => (by exact_mod_cast h : (a : ℝ) ≤ b)
  exact ⟨⟨cc h1, cc h2⟩, _, _, edgesOver_at (floorPick_mem min min_choice hne), edgesOver_at (floorPick_mem max max_choice hne),
    by have := cc h3; push_cast at this; exact this, by have := cc h4; push_cast at this; exact this⟩

theorem stripOk_sound {d : Design} {fs : List Part} {lo hi : ℚ} (h : stripOk d fs lo hi = true) {x y : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi)
    {a b : ℝ} (ha : EdgeAt d x a) (hb : EdgeAt d x b) (h3 : a + edgeGap ≤ y) (h4 : y ≤ b - edgeGap) : ∃ f ∈ fs, UnderPlan f x y := by
  obtain ⟨p, hp, _, _, hpa, _⟩ := edgesOver_span h1 h2 ha
  obtain ⟨_, _, q, hq, _, hqb⟩ := edgesOver_span h1 h2 hb
  have e1 : (leastOf (edgesOver d lo hi) : ℝ) ≤ p := by exact_mod_cast (floorMin_le _ _).2 p hp
  have e2 : (q : ℝ) ≤ greatestOf (edgesOver d lo hi) := by exact_mod_cast (le_floorMax _ _).2 q hq
  obtain ⟨f, hf, hu⟩ := planCover_sound _ _ h x y ⟨⟨h1, h2⟩, by push_cast; linarith, by push_cast; linarith⟩
  exact ⟨f, (List.mem_filter.mp hf).1, hu⟩

theorem stripsOk_sound {d : Design} {fs : List Part} {hi : ℚ} : ∀ (n : ℕ) (lo : ℚ), stripsOk d fs hi n lo = true →
    ∀ x y : ℝ, FloorAt d lo hi x y → ∃ f ∈ fs, UnderPlan f x y
  | 0, lo, h, x, y, ⟨⟨h1, h2⟩, _⟩ => by
    have : (hi : ℝ) < lo := by exact_mod_cast of_decide_eq_true h
    linarith
  | n + 1, lo, h, x, y, ⟨⟨h1, h2⟩, a, b, ha, hb, h3, h4⟩ => by
    rw [stripsOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h, hr⟩
    · have : (hi : ℝ) < lo := by exact_mod_cast h
      linarith
    · by_cases c : x ≤ (lo : ℝ) + 5
      · exact stripOk_sound h h1 (by push_cast; exact le_min h2 c) ha hb h3 h4
      · exact stripsOk_sound n (lo + 5) hr x y ⟨⟨by push_cast; linarith, h2⟩, a, b, ha, hb, h3, h4⟩

/-- The floor runs from the firewall `w` to the plate, over the chassis's width, below the seat and pedals, but for the drain holes. -/
def ExtendsP (d : Design) (seat pedals plate w : Part) : Prop :=
  sideEdges d w.min.x plate.min.x ≠ [] ∧
    ∀ x y : ℝ, FloorAt d w.min.x plate.min.x x y → ∃ f ∈ lowFloors d seat pedals ++ drainBoxes d, UnderPlan f x y

theorem extent_decides (d : Design) (seat pedals plate w : Part) :
    Decides (extentTri d seat pedals plate w) (ExtendsP d seat pedals plate w) := by
  unfold extentTri
  split
  · exact Decides.unknown _
  · rename_i he
    split
    · rename_i hc
      exact ⟨fun _ => ⟨by simpa using he, stripsOk_sound _ _ hc⟩, fun e => nomatch e⟩
    · split
      · rename_i hh
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hh
        obtain ⟨hr, hn⟩ := holeIn_spec hp
        refine ⟨(fun e => nomatch e), fun _ ⟨_, hall⟩ => ?_⟩
        obtain ⟨f, hf, hu⟩ := hall _ _ (inFloor_spec hr)
        refine hn f (List.mem_append.mpr ?_) hu
        exact (List.mem_append.mp hf).imp (fun h => (List.mem_filter.mp h).1) id
      · exact Decides.unknown _

def T_1_7_2.Spec (d : Design) : Prop :=
  ∃ seat pedals plate, d.part? .seat = some seat ∧ d.part? .pedalBox = some pedals ∧
    d.part? .antiIntrusionPlate = some plate ∧ ∃ w ∈ closers d seat, ExtendsP d seat pedals plate w

theorem T_1_7_2.decides (d : Design) : Decides (T_1_7_2.decide d) (T_1_7_2.Spec d) := by
  show Decides (floorExtentTri d) _
  unfold floorExtentTri
  split
  · rename_i seat pedals plate h1 h2 h3
    split
    · exact Decides.unknown _
    · exact (Decides.any fun w _ => extent_decides d seat pedals plate w).congr
        ⟨fun h => ⟨seat, pedals, plate, h1, h2, h3, h⟩, fun ⟨s, q, l, e1, e2, e3, h⟩ => by
          rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
          cases e1; cases e2; cases e3; exact h⟩
  · exact Decides.unknown _

/-! ## T.1.7.3 -/

theorem onFloor_decides {d : Design} {f : List Part → Tri} {P : List Part → Prop}
    (h : Decides (f (floors d)) (P (floors d))) : Decides (onFloor d f) (floors d ≠ [] ∧ P (floors d)) := by
  unfold onFloor
  split
  · exact Decides.unknown _
  · rename_i he
    have hne : floors d ≠ [] := by simpa using he
    exact h.congr ⟨fun p => ⟨hne, p⟩, fun p => p.2⟩

/-- Solid, and a metal that is not brittle. -/
def SolidDuctile (f : Part) : Prop :=
  f.construction = some .solid ∧ (f.material = some .steel ∨ f.material = some .aluminum)

theorem solidDuctile_decides (f : Part) : Decides ((solidTri f).and (ductileTri f)) (SolidDuctile f) := by
  refine Decides.and ?_ ?_
  · unfold solidTri
    rcases f.construction with _ | (_ | _)
    · exact Decides.unknown _
    · exact ⟨fun _ => rfl, fun h => nomatch h⟩
    · exact ⟨(fun h => nomatch h), fun _ h => nomatch h⟩
  · unfold ductileTri
    rcases f.material with _ | (_ | _ | _ | _)
    · exact Decides.unknown _
    · exact ⟨fun _ => Or.inl rfl, fun h => nomatch h⟩
    · exact ⟨fun _ => Or.inr rfl, fun h => nomatch h⟩
    all_goals exact Decides.unknown _

def T_1_7_3.Spec (d : Design) : Prop := floors d ≠ [] ∧ ∀ f ∈ floors d, SolidDuctile f

theorem T_1_7_3.decides (d : Design) : Decides (T_1_7_3.decide d) (T_1_7_3.Spec d) :=
  onFloor_decides (P := fun fs => ∀ f ∈ fs, SolidDuctile f) (Decides.all fun f _ => solidDuctile_decides f)

/-! ## T.1.7.4 -/

def T_1_7_4.Spec (d : Design) : Prop :=
  floors d ≠ [] ∧ ((floors d).length ≤ 1 ∨ ∀ f ∈ floors d, ∃ q ∈ floors d, q ≠ f ∧ boxGap2 f q ≤ 3 ^ 2)

theorem T_1_7_4.decides (d : Design) : Decides (T_1_7_4.decide d) (T_1_7_4.Spec d) := by
  refine onFloor_decides (P := fun fs => fs.length ≤ 1 ∨ ∀ f ∈ fs, ∃ q ∈ fs, q ≠ f ∧ boxGap2 f q ≤ 3 ^ 2) ?_
  unfold floorGapsTri
  split
  · rename_i h
    exact ⟨fun _ => Or.inl h, fun e => nomatch e⟩
  · rename_i h
    refine Decides.ofBool ?_
    simp only [List.all_eq_true, hasNeighbour, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    have e : (3 : ℚ) ^ 2 = 9 := by norm_num
    simp only [e]
    exact ⟨Or.inr, fun p => p.resolve_left h⟩

/-! ## T.1.8.6.a -/

/-- The bottom edge of `w` is at a height `q` occupies, and their plan rectangles meet. -/
def BottomOn (w q : Part) : Prop :=
  ((w.min.x ≤ q.max.x ∧ q.min.x ≤ w.max.x) ∧ w.min.y ≤ q.max.y ∧ q.min.y ≤ w.max.y) ∧ q.min.z ≤ w.min.z ∧ w.min.z ≤ q.max.z

theorem bottomMeets_iff (w q : Part) : bottomMeets w q = true ↔ BottomOn w q := by
  simp only [bottomMeets, planMeet, BottomOn, Bool.and_eq_true, decide_eq_true_eq]
  tauto

def T_1_8_6_a.Spec (d : Design) : Prop := partsWith d .firewall ≠ [] ∧
  ∀ w ∈ partsWith d .firewall, ∃ q ∈ floors d ++ partsWith d .firewall, q ≠ w ∧ BottomOn w q

theorem T_1_8_6_a.decides (d : Design) : Decides (T_1_8_6_a.decide d) (T_1_8_6_a.Spec d) := by
  show Decides (if (partsWith d .firewall).isEmpty then .unknown
    else if (partsWith d .firewall).all (sealsBelow d) then .yes else .unknown) _
  split
  · exact Decides.unknown _
  · rename_i he
    split
    · rename_i h
      refine ⟨fun _ => ⟨by simpa using he, fun w hw => ?_⟩, fun e => nomatch e⟩
      obtain ⟨q, hq, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w hw)
      simp only [Bool.and_eq_true, decide_eq_true_eq, bottomMeets_iff] at hb
      exact ⟨q, hq, hb⟩
    · exact Decides.unknown _

/-! ## Evidence -/

def T_1_7_1.Spec (_ : Design) : Prop := True
theorem T_1_7_1.decides (d : Design) : Decides (T_1_7_1.decide d) (T_1_7_1.Spec d) := Decides.unknown _
def T_1_8_1.Spec (_ : Design) : Prop := True
theorem T_1_8_1.decides (d : Design) : Decides (T_1_8_1.decide d) (T_1_8_1.Spec d) := Decides.unknown _
def T_1_8_3_a.Spec (_ : Design) : Prop := True
theorem T_1_8_3_a.decides (d : Design) : Decides (T_1_8_3_a.decide d) (T_1_8_3_a.Spec d) := Decides.unknown _
def T_1_8_3_b.Spec (_ : Design) : Prop := True
theorem T_1_8_3_b.decides (d : Design) : Decides (T_1_8_3_b.decide d) (T_1_8_3_b.Spec d) := Decides.unknown _
def T_1_8_4_a.Spec (_ : Design) : Prop := True
theorem T_1_8_4_a.decides (d : Design) : Decides (T_1_8_4_a.decide d) (T_1_8_4_a.Spec d) := Decides.unknown _
def T_1_8_4_b.Spec (_ : Design) : Prop := True
theorem T_1_8_4_b.decides (d : Design) : Decides (T_1_8_4_b.decide d) (T_1_8_4_b.Spec d) := Decides.unknown _
def T_1_8_6_b.Spec (_ : Design) : Prop := True
theorem T_1_8_6_b.decides (d : Design) : Decides (T_1_8_6_b.decide d) (T_1_8_6_b.Spec d) := Decides.unknown _
def T_1_8_6_c.Spec (_ : Design) : Prop := True
theorem T_1_8_6_c.decides (d : Design) : Decides (T_1_8_6_c.decide d) (T_1_8_6_c.Spec d) := Decides.unknown _
def T_1_8_6_d.Spec (_ : Design) : Prop := True
theorem T_1_8_6_d.decides (d : Design) : Decides (T_1_8_6_d.decide d) (T_1_8_6_d.Spec d) := Decides.unknown _
def T_1_8_6_e.Spec (_ : Design) : Prop := True
theorem T_1_8_6_e.decides (d : Design) : Decides (T_1_8_6_e.decide d) (T_1_8_6_e.Spec d) := Decides.unknown _

end Fsae
