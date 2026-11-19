import ChassisProofs.Rules.Common

/-!
# Batches B, C and V.1: statements over ℝ and proofs
-/

namespace Chassis

open Interval

/-! ## F.5.2.1 bend radius -/

/-- Centreline radius of an arc (for a line: unused). -/
noncomputable def arcRadiusR (d : Design) (s : Segment) : ℝ :=
  Real.sqrt (RV.normSq ((s.a d).toR - (s.center d).toR))

def F_5_2_1.Spec (d : Design) : Prop :=
  ∀ m ∈ d.members.filter (·.isStructural), ∀ s ∈ m.segments, s.isArc = true →
    (3 * m.profile.od : ℝ) ≤ arcRadiusR d s

theorem decides_bend (d : Design) (m : Member) (s : Segment) :
    Decides (bendTri d m s) (s.isArc = true → (3 * m.profile.od : ℝ) ≤ arcRadiusR d s) := by
  cases s with
  | line i j => exact ⟨(fun _ h => nomatch h), (fun h => nomatch h)⟩
  | arc i v j =>
    unfold bendTri
    apply Decides.ofBool
    simp only [decide_eq_true_eq, Segment.isArc, true_implies]
    have hR : RV.normSq (((Segment.arc i v j).a d).toR - ((Segment.arc i v j).center d).toR) =
        ((Segment.radius2 d (.arc i v j) : ℚ) : ℝ) := by
      unfold Segment.radius2; rw [Vec3.cast_normSq, Vec3.toR_sub]
    unfold arcRadiusR
    rw [hR]
    have h0 : (0 : ℝ) ≤ ((Segment.radius2 d (.arc i v j) : ℚ) : ℝ) := by
      rw [← hR]; exact RV.normSq_nonneg _
    constructor
    · rintro (h | h)
      · have : (3 * m.profile.od : ℝ) ≤ 0 := by exact_mod_cast h
        exact le_trans this (Real.sqrt_nonneg _)
      · apply Real.le_sqrt_of_sq_le
        have : ((3 * m.profile.od) ^ 2 : ℚ) ≤ Segment.radius2 d (.arc i v j) := h
        exact_mod_cast this
    · intro h
      by_cases h3 : 3 * m.profile.od ≤ 0
      · exact Or.inl h3
      · right
        have hpos : (0 : ℝ) ≤ 3 * m.profile.od := by
          have : (0 : ℚ) ≤ 3 * m.profile.od := le_of_lt (not_le.mp h3)
          exact_mod_cast this
        have := (Real.le_sqrt hpos h0).mp h
        exact_mod_cast this

theorem F_5_2_1.decides (d : Design) : Decides (F_5_2_1.decide d) (F_5_2_1.Spec d) :=
  Decides.all fun m _ => Decides.all fun s _ => decides_bend d m s

/-! ## F.5.8.4 Main Hoop base width -/

def F_5_8_4.Spec (d : Design) : Prop :=
  ∀ m ∈ d.withRole .mainHoop, PairP (m.ends d) (fun p q => 380 ≤ rabs (p.y - q.y) - m.profile.od) False

theorem F_5_8_4.decides (d : Design) : Decides (F_5_8_4.decide d) (F_5_8_4.Spec d) :=
  Decides.all fun m _ => by
    unfold baseWidthTri
    exact Decides.pair (fun p q => Decides.ofBoolDecide) Decides.no_false

/-! ## F.5.9.4 and F.6.3.4 brace attachment -/

/-- Some end of every brace lies on the hoop, at most `limit` below the hoop's top surface. -/
def BraceAttach (d : Design) (hoop brace : Role) (limit : ℚ) : Prop :=
  ∀ b ∈ d.withRole brace, ∃ e ∈ b.ends d,
    OnRole d e.toR hoop ∧ topR d (d.withRole hoop) - (e.z : ℝ) ≤ limit

theorem decides_braceAttach (d : Design) (hoop brace : Role) (limit : ℚ) :
    Decides (Tri.all (d.withRole brace) (braceAttachTri d hoop limit)) (BraceAttach d hoop brace limit) :=
  Decides.all fun b _ => Decides.any fun e _ =>
    (decides_onRole d e hoop).and
      (decides_le (holds_sub (holds_topI d (d.withRole hoop)) (holds_exact e.z)) limit)

def F_5_9_4.Spec (d : Design) : Prop := BraceAttach d .mainHoop .mainHoopBrace 160
theorem F_5_9_4.decides (d : Design) : Decides (F_5_9_4.decide d) (F_5_9_4.Spec d) :=
  decides_braceAttach d _ _ _

def F_6_3_4.Spec (d : Design) : Prop := BraceAttach d .frontHoop .frontHoopBrace 50
theorem F_6_3_4.decides (d : Design) : Decides (F_6_3_4.decide d) (F_6_3_4.Spec d) :=
  decides_braceAttach d _ _ _

/-! ## F.5.7.4 Front Hoop above the steering wheel -/

def F_5_7_4.Spec (d : Design) : Prop :=
  ∀ sw, d.steeringWheel = some sw → sw.topR ≤ topR d (d.withRole .frontHoop)

theorem F_5_7_4.decides (d : Design) : Decides (F_5_7_4.decide d) (F_5_7_4.Spec d) := by
  unfold F_5_7_4.Spec
  show Decides (match d.steeringWheel with
    | none => .unknown
    | some sw => Interval.leI sw.topI (roleTopI d .frontHoop)) _
  cases h : d.steeringWheel with
  | none => exact Decides.unknown _
  | some sw =>
    exact (decides_leI (holds_swTop sw) (holds_topI d _)).congr
      ⟨fun hle sw' hsw => by cases hsw; exact hle, fun hall => hall sw rfl⟩

/-! ## F.5.7.5 Front Hoop at most 250 mm ahead of the steering wheel -/

/-- Rear surface at centreline point `p` of a piece of a tube with radius `r`. -/
noncomputable def rearR (d : Design) (r : ℚ) (s : Segment) (p : RV) : ℝ :=
  p.x - r * kR .fwd (tangentR d s p)

def CrossesP (d : Design) (s : Segment) : Prop := ∃ p ∈ pieceSet d s, p.y = 0

def RearOKP (d : Design) (front : ℝ) (r : ℚ) (s : Segment) : Prop :=
  ∀ p ∈ pieceSet d s, p.y = 0 → rearR d r s p - front ≤ 250

def F_5_7_5.Spec (d : Design) : Prop :=
  ∀ sw, d.steeringWheel = some sw →
    (∃ m ∈ d.withRole .frontHoop, ∃ s ∈ m.segments, CrossesP d s) ∧
    (∀ m ∈ d.withRole .frontHoop, ∀ s ∈ m.segments, RearOKP d sw.frontR m.r s)

theorem convex_le_max {x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : x + t * (y - x) ≤ max x y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem min_le_convex {x y t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : min x y ≤ x + t * (y - x) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- Where a + t(b − a) has zero y, and it lies in [0, 1], when a.y·b.y ≤ 0 and a.y ≠ b.y. -/
theorem t0_mem {ay by' : ℝ} (hp : ay * by' ≤ 0) (hne : ay - by' ≠ 0) :
    0 ≤ ay / (ay - by') ∧ ay / (ay - by') ≤ 1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hay : ay ≤ 0 := by
      by_contra h; push Not at h
      have : by' ≤ 0 := by nlinarith
      linarith
    have hby : 0 ≤ by' := by
      by_contra h; push Not at h
      have : 0 ≤ ay := by nlinarith
      linarith
    exact ⟨div_nonneg_of_nonpos hay hlt.le, by rw [div_le_one_of_neg hlt]; linarith⟩
  · have hay : 0 ≤ ay := by
      by_contra h; push Not at h
      have : 0 ≤ by' := by nlinarith
      linarith
    have hby : by' ≤ 0 := by
      by_contra h; push Not at h
      have : ay ≤ 0 := by nlinarith
      linarith
    exact ⟨div_nonneg hay hgt.le, by rw [div_le_one hgt]; linarith⟩

theorem line_point_y (a b : Vec3) (t : ℝ) : (a.toR + RV.smul t (b.toR - a.toR)).y = a.y + t * (b.y - a.y) := by
  simp [RV.smul]

/-- On an arc, |p.y − c.y| ≤ R. -/
theorem arc_y_bound (d : Design) (i j : ℕ) (v : Vec3) (p : RV)
    (hcirc : RV.normSq (p - (circumcentre (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).toR) =
      RV.normSq ((Segment.a d (.arc i v j)).toR -
        (circumcentre (Segment.a d (.arc i v j)) v (Segment.b d (.arc i v j))).toR)) :
    |p.y - ((Segment.center d (.arc i v j)).y : ℝ)| ≤ ((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) := by
  have hR := (holds_sqrt (Segment.radius2 d (.arc i v j))).2
  have hr2 : ((Segment.radius2 d (.arc i v j) : ℚ) : ℝ) = RV.normSq (p - (Segment.center d (.arc i v j)).toR) := by
    unfold Segment.radius2; rw [Vec3.cast_normSq, Vec3.toR_sub]; exact hcirc.symm
  rw [hr2] at hR
  have hy : |p.y - ((Segment.center d (.arc i v j)).y : ℝ)| ≤ Real.sqrt (RV.normSq (p - (Segment.center d (.arc i v j)).toR)) := by
    rw [RV.normSq_eq]
    apply Real.abs_le_sqrt
    simp
    nlinarith [sq_nonneg (p.x - ((Segment.center d (.arc i v j)).x : ℝ)), sq_nonneg (p.z - ((Segment.center d (.arc i v j)).z : ℝ))]
  linarith

theorem decides_crosses (d : Design) (s : Segment) : Decides (crossesTri d s) (CrossesP d s) := by
  cases s with
  | line i j =>
    unfold crossesTri CrossesP pieceSet
    apply Decides.ofBool
    simp only [decide_eq_true_eq]
    set a := Segment.a d (.line i j)
    set b := Segment.b d (.line i j)
    constructor
    · intro h
      by_cases hab : a.y = b.y
      · have : a.y = 0 := by nlinarith [sq_nonneg a.y]
        exact ⟨a.toR, ⟨0, le_refl 0, zero_le_one, by ext <;> simp [RV.smul]⟩, by simp [this]⟩
      · have hne : (a.y : ℝ) - b.y ≠ 0 := by
          intro h0; apply hab; exact_mod_cast (sub_eq_zero.mp h0)
        set t : ℝ := a.y / (a.y - b.y)
        have hab' : ((a.y * b.y : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h
        push_cast at hab'
        have ht0 : 0 ≤ t ∧ t ≤ 1 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · constructor
            · apply div_nonneg_of_nonpos _ hlt.le; nlinarith
            · rw [div_le_one_of_neg hlt]; nlinarith
          · constructor
            · apply div_nonneg _ hgt.le; nlinarith
            · rw [div_le_one hgt]; nlinarith
        refine ⟨_, ⟨t, ht0.1, ht0.2, rfl⟩, ?_⟩
        rw [line_point_y]
        simp only [t]; field_simp; ring
    · rintro ⟨p, ⟨t, ht0, ht1, rfl⟩, hy⟩
      rw [line_point_y] at hy
      have : ((a.y * b.y : ℚ) : ℝ) ≤ 0 := by
        push_cast
        by_contra hpos; push Not at hpos
        have e : (a.y : ℝ) * (a.y + t * (b.y - a.y)) = (1 - t) * (a.y : ℝ) ^ 2 + t * ((a.y : ℝ) * b.y) := by ring
        rw [hy, mul_zero] at e
        have h1 : 0 ≤ (1 - t) * (a.y : ℝ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have h2 : 0 ≤ t * ((a.y : ℝ) * b.y) := mul_nonneg ht0 hpos.le
        have h4 : t * ((a.y : ℝ) * b.y) = 0 := by linarith
        rcases mul_eq_zero.mp h4 with ht | hab
        · subst ht
          have : (a.y : ℝ) ^ 2 = 0 := by linarith
          have : (a.y : ℝ) = 0 := by nlinarith
          rw [this, zero_mul] at hpos; exact lt_irrefl 0 hpos
        · linarith
      exact_mod_cast this
  | arc i v j =>
    unfold crossesTri
    dsimp only
    split_ifs with h1 h2
    · refine ⟨fun _ => ?_, (fun h => nomatch h)⟩
      rcases h1 with h | h
      · exact ⟨_, a_mem_pieceSet d (.arc i v j), by simp [h]⟩
      · exact ⟨_, b_mem_pieceSet d (.arc i v j), by simp [h]⟩
    · refine ⟨(fun h => nomatch h), fun _ => ?_⟩
      push Not at h1
      rintro ⟨p, hp, hy⟩
      rcases hp with rfl | rfl | ⟨hcirc, _, _⟩
      · exact h1.1 (by simpa using hy)
      · exact h1.2 (by simpa using hy)
      · have hb := arc_y_bound d i j v p hcirc
        rw [hy] at hb
        rcases h2 with h | h
        · have : ((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) < (Segment.center d (.arc i v j)).y := by
            exact_mod_cast h
          rw [abs_le] at hb; linarith [hb.1]
        · have : ((Segment.center d (.arc i v j)).y : ℝ) < -((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) := by
            exact_mod_cast h
          rw [abs_le] at hb; linarith [hb.2]
    · exact Decides.unknown _

theorem holds_rearI (r : ℚ) (p t : Vec3) : Holds (rearI r p t) (p.toR.x - r * kR .fwd t.toR) := by
  have := holds_add (holds_exact p.x) (holds_scale (-r) (holds_crossK .fwd t))
  unfold rearI; push_cast at this ⊢; convert this using 1; simp; ring

theorem crossY0_on (a b : Vec3) (h : a.y ≠ b.y) :
    (crossY0 a b).toR = a.toR + RV.smul ((a.y / (a.y - b.y) : ℚ) : ℝ) (b.toR - a.toR) := by
  unfold crossY0
  rw [Vec3.toR_add, Vec3.toR_smul, Vec3.toR_sub]

theorem decides_rearOK (d : Design) (front : Interval) (fr : ℝ) (hf : Holds front fr) (r : ℚ) (s : Segment) :
    Decides (rearOKTri d front r s) (RearOKP d fr r s) := by
  cases s with
  | line i j =>
    unfold rearOKTri RearOKP pieceSet
    dsimp only
    set a := Segment.a d (.line i j)
    set b := Segment.b d (.line i j)
    have htan : ∀ p, tangentR d (.line i j) p = (b - a).toR := fun _ => rfl
    have hxline : ∀ t : ℝ, (a.toR + RV.smul t (b.toR - a.toR)).x = a.x + t * (b.x - a.x) := by
      intro t; simp [RV.smul]
    split_ifs with h0 h1
    · -- the whole line is on the centre plane: the rear surface is largest at an end
      have hk := holds_add (holds_exact (max a.x b.x)) (holds_scale (-r) (holds_crossK .fwd (b - a)))
      have hI := decides_le (holds_sub hk hf) 250
      have hmax : ((max a.x b.x : ℚ) : ℝ) = max (a.x : ℝ) (b.x : ℝ) := by push_cast; rfl
      rw [hmax] at hI
      refine hI.congr ⟨fun hle p hp hy => ?_, fun hall => ?_⟩
      · obtain ⟨t, ht0, ht1, rfl⟩ := hp
        unfold rearR; rw [htan, hxline]
        have := convex_le_max (x := (a.x : ℝ)) (y := (b.x : ℝ)) ht0 ht1
        push_cast at hle ⊢; linarith
      · rcases le_total (a.x : ℝ) (b.x : ℝ) with h | h
        · have := hall b.toR ⟨1, zero_le_one, le_refl 1, by ext <;> simp [RV.smul] <;> rfl⟩ (by simp [h0.2])
          unfold rearR at this; rw [htan] at this
          rw [max_eq_right h]; push_cast at this ⊢; simpa using this
        · have := hall a.toR ⟨0, le_refl 0, zero_le_one, by ext <;> simp [RV.smul] <;> rfl⟩ (by simp [h0.1])
          unfold rearR at this; rw [htan] at this
          rw [max_eq_left h]; push_cast at this ⊢; simpa using this
    · -- both ends strictly on the same side: no point on the centre plane
      refine ⟨fun _ p hp hy => ?_, (fun h => nomatch h)⟩
      exfalso
      obtain ⟨t, ht0, ht1, rfl⟩ := hp
      rw [line_point_y] at hy
      have e : (1 - t) * (a.y : ℝ) + t * (b.y : ℝ) = 0 := by linear_combination hy
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha' : (a.y : ℝ) < 0 := by exact_mod_cast ha
        have hb' : (b.y : ℝ) < 0 := by exact_mod_cast hb
        have h1 : (1 - t) * (a.y : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ha'.le
        have h2 : t * (b.y : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hb'.le
        have h3 : (1 - t) * (a.y : ℝ) = 0 := by linarith
        have h4 : t * (b.y : ℝ) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · have : t = 1 := by linarith
          rw [this, one_mul] at h4; linarith
        · linarith
      · have ha' : (0 : ℝ) < a.y := by exact_mod_cast ha
        have hb' : (0 : ℝ) < b.y := by exact_mod_cast hb
        have h1 : 0 ≤ (1 - t) * (a.y : ℝ) := mul_nonneg (by linarith) ha'.le
        have h2 : 0 ≤ t * (b.y : ℝ) := mul_nonneg ht0 hb'.le
        have h3 : (1 - t) * (a.y : ℝ) = 0 := by linarith
        have h4 : t * (b.y : ℝ) = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · have : t = 1 := by linarith
          rw [this, one_mul] at h4; linarith
        · linarith
    · -- one crossing point
      have hprod : a.y * b.y ≤ 0 := by
        by_contra hpos; push Not at hpos
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact h1 (Or.inr ⟨ha, hb⟩)
        · exact h1 (Or.inl ⟨ha, hb⟩)
      have hne : a.y ≠ b.y := by
        intro h
        rw [← h] at hprod
        have : a.y = 0 := by nlinarith [mul_self_nonneg a.y]
        exact h0 ⟨this, by rw [← h]; exact this⟩
      have hprodR : (a.y : ℝ) * b.y ≤ 0 := by exact_mod_cast hprod
      have hneR : (a.y : ℝ) - b.y ≠ 0 := by
        intro h0'; apply hne; exact_mod_cast (sub_eq_zero.mp h0')
      have hI := decides_le (holds_sub (holds_rearI r (crossY0 a b) (b - a)) hf) 250
      have hcross : (crossY0 a b).toR = a.toR + RV.smul ((a.y : ℝ) / ((a.y : ℝ) - b.y)) (b.toR - a.toR) := by
        rw [crossY0_on a b hne]; push_cast; rfl
      have huniq : ∀ t : ℝ, (a.toR + RV.smul t (b.toR - a.toR)).y = 0 →
          a.toR + RV.smul t (b.toR - a.toR) = (crossY0 a b).toR := by
        intro t hy
        rw [line_point_y] at hy
        have ht : t = (a.y : ℝ) / ((a.y : ℝ) - b.y) := by field_simp; linarith
        rw [hcross, ht]
      have hrear : ∀ p : RV, rearR d r (.line i j) p = p.x - r * kR .fwd (b - a).toR := by
        intro p; unfold rearR; rw [htan]
      obtain ⟨ht0, ht1⟩ := t0_mem hprodR hneR
      refine hI.congr ⟨fun hle p hp hy => ?_, fun hall => ?_⟩
      · obtain ⟨t, _, _, rfl⟩ := hp
        rw [hrear, huniq t hy]; exact hle
      · have hy : (crossY0 a b).toR.y = 0 := by
          rw [hcross, line_point_y]; field_simp; ring
        have := hall _ ⟨_, ht0, ht1, hcross⟩ hy
        rw [hrear] at this; exact this
  | arc i v j =>
    unfold rearOKTri
    dsimp only
    split_ifs with h
    · refine ⟨fun _ p hp hy => ?_, (fun h => nomatch h)⟩
      exfalso
      obtain ⟨ha, hb, hfar⟩ := h
      rcases hp with rfl | rfl | ⟨hcirc, _, _⟩
      · exact ha (by simpa using hy)
      · exact hb (by simpa using hy)
      · have hb' := arc_y_bound d i j v p hcirc
        rw [hy, abs_le] at hb'
        rcases hfar with h | h
        · have : ((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) < (Segment.center d (.arc i v j)).y := by
            exact_mod_cast h
          linarith [hb'.1]
        · have : ((Segment.center d (.arc i v j)).y : ℝ) < -((Interval.sqrt (Segment.radius2 d (.arc i v j))).hi : ℝ) := by
            exact_mod_cast h
          linarith [hb'.2]
    · exact Decides.unknown _

theorem F_5_7_5.decides (d : Design) : Decides (F_5_7_5.decide d) (F_5_7_5.Spec d) := by
  unfold F_5_7_5.Spec
  show Decides (match d.steeringWheel with
    | none => .unknown
    | some sw => (Tri.any (d.withRole .frontHoop) fun m => Tri.any m.segments (crossesTri d)).and
        (Tri.all (d.withRole .frontHoop) fun m => Tri.all m.segments (rearOKTri d sw.frontI m.r))) _
  cases h : d.steeringWheel with
  | none => exact Decides.unknown _
  | some sw =>
    have hc := Decides.any fun m (_ : m ∈ d.withRole .frontHoop) =>
      Decides.any fun s (_ : s ∈ m.segments) => decides_crosses d s
    have hr := Decides.all fun m (_ : m ∈ d.withRole .frontHoop) =>
      Decides.all fun s (_ : s ∈ m.segments) => decides_rearOK d sw.frontI sw.frontR (holds_swFront sw) m.r s
    exact (hc.and hr).congr ⟨fun hp sw' hsw => by cases hsw; exact hp, fun hall => hall sw rfl⟩

/-! ## F.6.4.4.b upper side impact height zone -/

def F_6_4_4_b.Spec (d : Design) : Prop :=
  ∀ sd ∈ Side.all, d.withRoleOn .sideImpactLower sd ≠ [] →
    ∀ u ∈ d.withRoleOn .sideImpactUpper sd,
      290 ≤ topEdgeMinR d [u] - bottomR d (d.withRoleOn .sideImpactLower sd) ∧
      topR d [u] - bottomR d (d.withRoleOn .sideImpactLower sd) ≤ 345

theorem F_6_4_4_b.decides (d : Design) : Decides (F_6_4_4_b.decide d) (F_6_4_4_b.Spec d) := by
  refine Decides.all fun sd _ => ?_
  unfold zoneTri
  by_cases h : d.withRoleOn .sideImpactLower sd = []
  · simp only [h, ite_true]; exact Decides.unknown _
  · simp only [h, ite_false]
    have hall := Decides.all fun u (_ : u ∈ d.withRoleOn .sideImpactUpper sd) =>
      (decides_ge (holds_sub (holds_topEdgeMinI d [u]) (holds_bottomI d (d.withRoleOn .sideImpactLower sd))) 290).and
        (decides_le (holds_sub (holds_topI d [u]) (holds_bottomI d (d.withRoleOn .sideImpactLower sd))) 345)
    refine hall.congr ⟨fun hp _ => ?_, fun hp => hp h⟩
    intro u hu; have := hp u hu; push_cast at this ⊢; exact this

/-! ## Hoop angles (F.5.8.3.a/b, F.5.7.6) -/

theorem Dir.dotR_up (p : RV) : Dir.up.dotR p = p.z := rfl
theorem Dir.dotR_down (p : RV) : Dir.down.dotR p = -p.z := rfl

/-- The side view of `t` is a point, or inclined less than `θ` from vertical. -/
def SideWithin (θ : ℝ) (t : RV) : Prop := (t.x = 0 ∧ t.z = 0) ∨ inclR t.x t.z < θ

/-- Every point of piece `s` higher than `z0` has a tangent satisfying `SideWithin θ`. -/
def AboveP (d : Design) (θ : ℝ) (z0 : ℚ) (s : Segment) : Prop :=
  ∀ p ∈ pieceSet d s, (z0 : ℝ) < p.z → SideWithin θ (tangentR d s p)

/-- Leaning rearward more than 10°: pointing up (z ≠ 0), the top is further back. -/
def RearwardOver10 (t : RV) : Prop := t.z ≠ 0 ∧ t.x * t.z < 0 ∧ Real.pi / 18 < inclR t.x t.z

def BelowP (d : Design) (z0 : ℚ) (s : Segment) : Prop :=
  ∀ p ∈ pieceSet d s, p.z < (z0 : ℝ) → ¬ RearwardOver10 (tangentR d s p)

/-- For every end of an `attach` member lying on hoop `h`, every piece of `h` satisfies `P e.z`. -/
def HoopAttachP (d : Design) (attach : Role) (P : ℚ → Segment → Prop) (h : Member) : Prop :=
  ∀ u ∈ d.withRole attach, ∀ e ∈ u.ends d, OnMember d e.toR h → ∀ s ∈ h.segments, P e.z s

theorem decides_hoopAttach (d : Design) (attach : Role) (piece : ℚ → Segment → Tri)
    (P : ℚ → Segment → Prop) (hp : ∀ z s, Decides (piece z s) (P z s)) (h : Member) :
    Decides (hoopAboveAttachTri d attach piece h) (HoopAttachP d attach P h) :=
  Decides.all fun u _ => Decides.all fun e _ =>
    Decides.imp (decides_onMember d e h) (Decides.all fun s _ => hp e.z s)

/-- In a front-view plane (axis along x) every tangent has no x component. -/
theorem frontPlane_tangent_x (d : Design) (i j : ℕ) (v : Vec3) (h : Segment.inFrontPlane d (.arc i v j) = true)
    (p : RV) : (tangentR d (.arc i v j) p).x = 0 := by
  unfold Segment.inFrontPlane at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp [tangentR, h.1, h.2]

/-- In a plane containing the lateral (y) direction, every tangent's side view is a
multiple of `(-n.z, n.x)`. -/
theorem tilt_tangent (d : Design) (i j : ℕ) (v : Vec3) (hy : (Segment.axisN d (.arc i v j)).y = 0) (p : RV) :
    ∃ k : ℝ, (tangentR d (.arc i v j) p).x = k * (-((Segment.axisN d (.arc i v j)).z : ℝ)) ∧
      (tangentR d (.arc i v j) p).z = k * ((Segment.axisN d (.arc i v j)).x : ℝ) := by
  refine ⟨(p - (Segment.center d (.arc i v j)).toR).y, ?_, ?_⟩ <;>
    simp [tangentR, RV.cross, hy] <;> ring

theorem inclR_smul (k a b : ℝ) (hk : k ≠ 0) : inclR (k * a) (k * b) = inclR a b := by
  unfold inclR
  congr 1
  rw [show (k * a) ^ 2 + (k * b) ^ 2 = k ^ 2 * (a ^ 2 + b ^ 2) by ring, Real.sqrt_mul (sq_nonneg k),
    Real.sqrt_sq_eq_abs, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.mpr hk)]

theorem inclR_zero_x (dz : ℝ) (h : dz ≠ 0) : inclR 0 dz = 0 := by
  unfold inclR
  rw [show (0 : ℝ) ^ 2 + dz ^ 2 = dz ^ 2 by ring, Real.sqrt_sq_eq_abs, div_self (abs_ne_zero.mpr h)]
  exact Real.arccos_one

theorem decides_above (d : Design) (test : ℚ → ℚ → Bool) (θ : ℝ) (hθ : 0 < θ)
    (htest : ∀ dx dz : ℚ, (dx : ℝ) ^ 2 + (dz : ℝ) ^ 2 ≠ 0 → (test dx dz = true ↔ inclR dx dz < θ))
    (z0 : ℚ) (s : Segment) : Decides (aboveTri d test z0 s) (AboveP d θ z0 s) := by
  cases s with
  | line i j =>
    unfold aboveTri AboveP pieceSet
    dsimp only
    set a := Segment.a d (.line i j)
    set b := Segment.b d (.line i j)
    have htan : ∀ p, tangentR d (.line i j) p = (b - a).toR := fun _ => rfl
    apply Decides.ofBool
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, beq_iff_eq]
    rw [or_assoc]
    have hside : ((b - a).x = 0 ∧ (b - a).z = 0 ∨ test (b - a).x (b - a).z = true) ↔ SideWithin θ (b - a).toR := by
      unfold SideWithin
      by_cases hz : (b - a).x = 0 ∧ (b - a).z = 0
      · simp only [hz, true_or, Vec3.toR_x, Vec3.toR_z, Rat.cast_zero, and_self]
      · have hnz : (((b - a).x : ℚ) : ℝ) ^ 2 + (((b - a).z : ℚ) : ℝ) ^ 2 ≠ 0 := by
          intro h0
          apply hz
          have hx : (((b - a).x : ℚ) : ℝ) = 0 := by nlinarith [sq_nonneg (((b - a).x : ℚ) : ℝ), sq_nonneg (((b - a).z : ℚ) : ℝ)]
          have hz' : (((b - a).z : ℚ) : ℝ) = 0 := by nlinarith [sq_nonneg (((b - a).x : ℚ) : ℝ), sq_nonneg (((b - a).z : ℚ) : ℝ)]
          exact ⟨by exact_mod_cast hx, by exact_mod_cast hz'⟩
        have hz2 : ¬ ((((b - a).x : ℚ) : ℝ) = 0 ∧ (((b - a).z : ℚ) : ℝ) = 0) := by
          rintro ⟨h1, h2⟩; exact hz ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        simp only [hz, false_or, Vec3.toR_x, Vec3.toR_z, hz2]
        exact htest _ _ hnz
    constructor
    · rintro (hno | hok) p ⟨t, ht0, ht1, rfl⟩ hz
      · exfalso; apply hno
        have : (z0 : ℝ) < max (a.z : ℝ) (b.z : ℝ) := by
          simp [RV.smul] at hz
          rcases le_total (a.z : ℝ) (b.z : ℝ) with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]; nlinarith
        have : ((z0 : ℚ) : ℝ) < ((max a.z b.z : ℚ) : ℝ) := by push_cast; exact this
        exact_mod_cast this
      · rw [htan]; exact hside.mp hok
    · intro hall
      by_cases hz : z0 < max a.z b.z
      · right
        apply hside.mpr
        rcases le_total a.z b.z with h | h
        · have := hall b.toR ⟨1, zero_le_one, le_refl 1, by ext <;> simp [RV.smul] <;> rfl⟩
            (by rw [max_eq_right h] at hz; simp; exact_mod_cast hz)
          rwa [htan] at this
        · have := hall a.toR ⟨0, le_refl 0, zero_le_one, by ext <;> simp [RV.smul] <;> rfl⟩
            (by rw [max_eq_left h] at hz; simp; exact_mod_cast hz)
          rwa [htan] at this
      · left; exact hz
  | arc i v j =>
    unfold aboveTri
    dsimp only
    split_ifs with hf htilt hlow
    · refine ⟨fun _ p _ _ => ?_, (fun h => nomatch h)⟩
      unfold SideWithin
      rw [frontPlane_tangent_x d i j v hf]
      by_cases hz : (tangentR d (.arc i v j) p).z = 0
      · left; exact ⟨rfl, hz⟩
      · right; rw [inclR_zero_x _ hz]; exact hθ
    · refine ⟨fun _ p _ _ => ?_, (fun h => nomatch h)⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at htilt
      obtain ⟨hy, ht⟩ := htilt
      obtain ⟨k, hx, hz⟩ := tilt_tangent d i j v hy p
      unfold SideWithin
      rw [hx, hz]
      by_cases hk : k = 0
      · left; simp [hk]
      by_cases h0 : (Segment.axisN d (.arc i v j)).x = 0 ∧ (Segment.axisN d (.arc i v j)).z = 0
      · left; simp [h0.1, h0.2]
      right
      rw [inclR_smul _ _ _ hk]
      have hnz : (((-(Segment.axisN d (.arc i v j)).z : ℚ)) : ℝ) ^ 2 +
          (((Segment.axisN d (.arc i v j)).x : ℚ) : ℝ) ^ 2 ≠ 0 := by
        intro he; apply h0
        have h1 : (((Segment.axisN d (.arc i v j)).x : ℚ) : ℝ) = 0 := by
          nlinarith [sq_nonneg (((-(Segment.axisN d (.arc i v j)).z : ℚ)) : ℝ),
            sq_nonneg (((Segment.axisN d (.arc i v j)).x : ℚ) : ℝ)]
        have h2 : (((-(Segment.axisN d (.arc i v j)).z : ℚ)) : ℝ) = 0 := by
          nlinarith [sq_nonneg (((-(Segment.axisN d (.arc i v j)).z : ℚ)) : ℝ),
            sq_nonneg (((Segment.axisN d (.arc i v j)).x : ℚ) : ℝ)]
        exact ⟨by exact_mod_cast h1, by push_cast at h2; exact_mod_cast neg_eq_zero.mp h2⟩
      have := (htest _ _ hnz).mp ht
      push_cast at this
      exact this
    · refine ⟨fun _ p hp hz => ?_, (fun h => nomatch h)⟩
      exfalso
      have hb := (pieceBound d .up 0 (.arc i v j)).1 _ ⟨p, hp, rfl⟩
      have : (p.z : ℝ) ≤ z0 := by
        have hle : (((pieceSupI d .up 0 (.arc i v j)).hi : ℚ) : ℝ) ≤ z0 := by exact_mod_cast hlow
        unfold edgeR at hb
        rw [Dir.dotR_up, Rat.cast_zero, zero_mul, add_zero] at hb
        linarith
      linarith
    · exact Decides.unknown _

theorem decides_below (d : Design) (z0 : ℚ) (s : Segment) : Decides (belowTri d z0 s) (BelowP d z0 s) := by
  cases s with
  | line i j =>
    unfold belowTri BelowP pieceSet
    dsimp only
    set a := Segment.a d (.line i j)
    set b := Segment.b d (.line i j)
    set t := b - a
    have htan : ∀ p, tangentR d (.line i j) p = t.toR := fun _ => rfl
    have hrw : rearwardOver10 t.x t.z = true ↔ RearwardOver10 t.toR := by
      unfold rearwardOver10 RearwardOver10
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Vec3.toR_x, Vec3.toR_z]
      constructor
      · rintro ⟨⟨hz, hneg⟩, hnot⟩
        have hnz : ((t.x : ℚ) : ℝ) ^ 2 + ((t.z : ℚ) : ℝ) ^ 2 ≠ 0 := by
          have : ((t.z : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hz
          positivity
        refine ⟨by exact_mod_cast hz, by exact_mod_cast hneg, ?_⟩
        have := (atMost10_iff hnz).not.mp (by simp [hnot])
        exact not_le.mp this
      · rintro ⟨hz, hneg, hgt⟩
        have hnz : ((t.x : ℚ) : ℝ) ^ 2 + ((t.z : ℚ) : ℝ) ^ 2 ≠ 0 := by positivity
        refine ⟨⟨by exact_mod_cast hz, by exact_mod_cast hneg⟩, ?_⟩
        by_contra hc
        simp at hc
        exact absurd ((atMost10_iff hnz).mp hc) (not_le.mpr hgt)
    apply Decides.ofBool
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro (hno | hok) p ⟨u, hu0, hu1, rfl⟩ hz
      · exfalso; apply hno
        have : min (a.z : ℝ) (b.z : ℝ) < z0 := by
          simp [RV.smul] at hz
          rcases le_total (a.z : ℝ) (b.z : ℝ) with h | h
          · rw [min_eq_left h]; nlinarith
          · rw [min_eq_right h]; nlinarith
        have : ((min a.z b.z : ℚ) : ℝ) < ((z0 : ℚ) : ℝ) := by push_cast; exact this
        exact_mod_cast this
      · rw [htan]; intro hr; exact absurd (hrw.mpr hr) (by simp [hok])
    · intro hall
      by_cases hz : min a.z b.z < z0
      · right
        have hpt : ∃ p ∈ lineSet a.toR b.toR, p.z < (z0 : ℝ) := by
          rcases le_total a.z b.z with h | h
          · exact ⟨a.toR, ⟨0, le_refl 0, zero_le_one, by ext <;> simp [RV.smul] <;> rfl⟩,
              by rw [min_eq_left h] at hz; simp; exact_mod_cast hz⟩
          · exact ⟨b.toR, ⟨1, zero_le_one, le_refl 1, by ext <;> simp [RV.smul] <;> rfl⟩,
              by rw [min_eq_right h] at hz; simp; exact_mod_cast hz⟩
        obtain ⟨p, hp, hpz⟩ := hpt
        have := hall p hp hpz
        rw [htan] at this
        cases hb : rearwardOver10 t.x t.z
        · rfl
        · exact absurd (hrw.mp hb) this
      · left; exact hz
  | arc i v j =>
    unfold belowTri
    dsimp only
    split_ifs with hf htilt hhigh
    · refine ⟨fun _ p _ _ hr => ?_, (fun h => nomatch h)⟩
      have hx := frontPlane_tangent_x d i j v hf p
      unfold RearwardOver10 at hr
      rw [hx, zero_mul] at hr
      exact lt_irrefl 0 hr.2.1
    · refine ⟨fun _ p _ _ hr => ?_, (fun h => nomatch h)⟩
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at htilt
      obtain ⟨hy, ht⟩ := htilt
      obtain ⟨k, hx, hz⟩ := tilt_tangent d i j v hy p
      unfold RearwardOver10 at hr
      rw [hx, hz] at hr
      obtain ⟨hz0, hneg, hgt⟩ := hr
      have hk : k ≠ 0 := by rintro rfl; simp at hz0
      have hnx : ((Segment.axisN d (.arc i v j)).x : ℝ) ≠ 0 := by intro h; simp [h] at hz0
      rw [inclR_smul _ _ _ hk] at hgt
      have hnz : (((-(Segment.axisN d (.arc i v j)).z : ℚ)) : ℝ) ^ 2 +
          (((Segment.axisN d (.arc i v j)).x : ℚ) : ℝ) ^ 2 ≠ 0 := by positivity
      have hback : rearwardOver10 (-(Segment.axisN d (.arc i v j)).z) (Segment.axisN d (.arc i v j)).x = true := by
        unfold rearwardOver10
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        refine ⟨⟨by exact_mod_cast hnx, ?_⟩, ?_⟩
        · have h3 : (0 : ℝ) < k ^ 2 := by positivity
          have : (((-(Segment.axisN d (.arc i v j)).z : ℚ) * (Segment.axisN d (.arc i v j)).x : ℚ) : ℝ) < 0 := by
            push_cast
            nlinarith [hneg]
          exact_mod_cast this
        · cases hc : atMost10 (-(Segment.axisN d (.arc i v j)).z) (Segment.axisN d (.arc i v j)).x
          · rfl
          · have := (atMost10_iff hnz).mp hc
            push_cast at this
            exact absurd this (not_le.mpr hgt)
      rw [hback] at ht
      exact Bool.noConfusion ht
    · refine ⟨fun _ p hp hz _ => ?_, (fun h => nomatch h)⟩
      have hb := (pieceBound d .down 0 (.arc i v j)).1 _ ⟨p, hp, rfl⟩
      have hle : ((z0 : ℚ) : ℝ) ≤ -(((pieceSupI d .down 0 (.arc i v j)).hi : ℚ) : ℝ) := by
        have : (z0 : ℚ) ≤ -((pieceSupI d .down 0 (.arc i v j)).hi) := hhigh
        exact_mod_cast this
      unfold edgeR at hb
      rw [Dir.dotR_down, Rat.cast_zero, zero_mul, add_zero] at hb
      linarith
    · exact Decides.unknown _

def F_5_8_3_a.Spec (d : Design) : Prop :=
  ∀ h ∈ d.withRole .mainHoop, HoopAttachP d .sideImpactUpper (AboveP d (Real.pi / 18)) h

theorem F_5_8_3_a.decides (d : Design) : Decides (F_5_8_3_a.decide d) (F_5_8_3_a.Spec d) :=
  Decides.all fun h _ => decides_hoopAttach d _ _ _
    (decides_above d within10 (Real.pi / 18) (by positivity) (fun _ _ hn => within10_iff hn)) h

def F_5_8_3_b.Spec (d : Design) : Prop :=
  ∀ h ∈ d.withRole .mainHoop, HoopAttachP d .sideImpactUpper (BelowP d) h

theorem F_5_8_3_b.decides (d : Design) : Decides (F_5_8_3_b.decide d) (F_5_8_3_b.Spec d) :=
  Decides.all fun h _ => decides_hoopAttach d _ _ _ (decides_below d) h

def F_5_7_6.Spec (d : Design) : Prop :=
  ∀ h ∈ d.withRole .frontHoop, HoopAttachP d .sideImpactUpper (AboveP d (Real.pi / 9)) h

theorem F_5_7_6.decides (d : Design) : Decides (F_5_7_6.decide d) (F_5_7_6.Spec d) :=
  Decides.all fun h _ => decides_hoopAttach d _ _ _
    (decides_above d within20 (Real.pi / 9) (by positivity) (fun _ _ hn => within20_iff hn)) h

/-! ## V.1 dimensions -/

def WheelsP (d : Design) (P : Wheel → Wheel → Wheel → Wheel → Prop) : Prop :=
  ∀ fl fr rl rr, wheel? d .FL = some fl → wheel? d .FR = some fr → wheel? d .RL = some rl →
    wheel? d .RR = some rr → P fl fr rl rr

theorem decides_withWheels (d : Design) (f : Wheel → Wheel → Wheel → Wheel → Tri)
    (P : Wheel → Wheel → Wheel → Wheel → Prop) (h : ∀ a b c e, Decides (f a b c e) (P a b c e)) :
    Decides (withWheels d f) (WheelsP d P) := by
  unfold withWheels WheelsP
  rcases h1 : wheel? d .FL with _ | fl <;> rcases h2 : wheel? d .FR with _ | fr <;>
    rcases h3 : wheel? d .RL with _ | rl <;> rcases h4 : wheel? d .RR with _ | rr <;>
    first
    | exact Decides.unknown _
    | exact (h fl fr rl rr).congr ⟨fun hp a b c e ha hb hc he => by
          cases ha; cases hb; cases hc; cases he; exact hp,
        fun hall => hall fl fr rl rr rfl rfl rfl rfl⟩

def V_1_2_side.Spec (d : Design) : Prop :=
  WheelsP d fun fl fr rl rr => 1525 ≤ rabs (fl.center.x - rl.center.x) ∧ 1525 ≤ rabs (fr.center.x - rr.center.x)

theorem V_1_2_side.decides (d : Design) : Decides (V_1_2_side.decide d) (V_1_2_side.Spec d) :=
  decides_withWheels d _ _ fun _ _ _ _ => Decides.ofBoolDecide

def V_1_2_axle.Spec (d : Design) : Prop :=
  WheelsP d fun fl fr rl rr => 1525 ≤ rabs ((fl.center.x + fr.center.x) / 2 - (rl.center.x + rr.center.x) / 2)

theorem V_1_2_axle.decides (d : Design) : Decides (V_1_2_axle.decide d) (V_1_2_axle.Spec d) :=
  decides_withWheels d _ _ fun _ _ _ _ => Decides.ofBoolDecide

def V_1_3_2.Spec (d : Design) : Prop :=
  WheelsP d fun fl fr rl rr =>
    4 * min (rabs (fl.center.y - fr.center.y)) (rabs (rl.center.y - rr.center.y)) ≥
      3 * max (rabs (fl.center.y - fr.center.y)) (rabs (rl.center.y - rr.center.y))

theorem V_1_3_2.decides (d : Design) : Decides (V_1_3_2.decide d) (V_1_3_2.Spec d) :=
  decides_withWheels d _ _ fun _ _ _ _ => Decides.ofBoolDecide

def GroundP (d : Design) (limit : ℚ) : Prop :=
  d.withRole .sideImpactLower ≠ [] → bottomR d (d.withRole .sideImpactLower) ≤ limit

theorem decides_ground (d : Design) (limit : ℚ) : Decides (groundTri d limit) (GroundP d limit) := by
  unfold groundTri GroundP
  by_cases h : d.withRole .sideImpactLower = []
  · simp only [h, ite_true]; exact Decides.unknown _
  · simp only [h, ite_false]
    exact (decides_le (holds_bottomI d _) limit).congr ⟨fun hp _ => hp, fun hp => hp h⟩

def V_1_4_2.Spec (d : Design) : Prop := GroundP d 90
theorem V_1_4_2.decides (d : Design) : Decides (V_1_4_2.decide d) (V_1_4_2.Spec d) := decides_ground d 90

def V_1_4_2_should.Spec (d : Design) : Prop := GroundP d 75
theorem V_1_4_2_should.decides (d : Design) : Decides (V_1_4_2_should.decide d) (V_1_4_2_should.Spec d) :=
  decides_ground d 75

end Chassis
