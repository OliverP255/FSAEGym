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

/-- A point `holeIn` returns is in the rectangle and under none of the boxes. -/
theorem holeIn_spec {fs : List Part} {r core : PlanRect} {p : ℚ × ℚ} (h : holeIn fs r core = some p) :
    InRectR r p.1 p.2 ∧ ∀ f ∈ fs, ¬UnderPlan f p.1 p.2 := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hp
  obtain ⟨⟨hr, _⟩, hf⟩ := hp
  simp only [inPlanRect, Bool.and_eq_true, decide_eq_true_eq] at hr
  refine ⟨⟨⟨by exact_mod_cast hr.1.1.1, by exact_mod_cast hr.1.1.2⟩, by exact_mod_cast hr.1.2, by exact_mod_cast hr.2⟩, ?_⟩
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

/-- The floor runs from the firewall `w` to the plate, over the chassis's width, below the seat and pedals. -/
def ExtendsP (d : Design) (seat pedals plate w : Part) : Prop :=
  sideEdges d w.min.x plate.min.x ≠ [] ∧
    ∀ x y : ℝ, InRectR (floorArea d plate w) x y → ∃ f ∈ lowFloors d seat pedals, UnderPlan f x y

theorem extent_decides (d : Design) (seat pedals plate w : Part) :
    Decides (extentTri d seat pedals plate w) (ExtendsP d seat pedals plate w) := by
  unfold extentTri
  split
  · exact Decides.unknown _
  · rename_i he
    split
    · rename_i hc
      exact ⟨fun _ => ⟨by simpa using he, planCover_sound _ _ hc⟩, fun e => nomatch e⟩
    · split
      · rename_i hh
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hh
        obtain ⟨hr, hn⟩ := holeIn_spec hp
        refine ⟨(fun e => nomatch e), fun _ ⟨_, hall⟩ => ?_⟩
        obtain ⟨f, hf, hu⟩ := hall _ _ hr
        exact hn f (List.mem_filter.mp hf).1 hu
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
