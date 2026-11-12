import ChassisProofs.Rules.Geometry

/-!
# Batch D and F.5.9.5: statements over ℝ and proofs
-/

namespace Chassis

open Interval

/-! ## F.5.9.5 brace to hoop angle -/

/-- Two lines are at least 30° apart (3D). -/
def Angle3DP (u v : RV) : Prop :=
  u ≠ ⟨0, 0, 0⟩ ∧ v ≠ ⟨0, 0, 0⟩ ∧ Real.pi / 6 ≤ lineAngleR (RV.dot u v) (RV.normSq u) (RV.normSq v)

def sideOf (u : RV) : RV := ⟨u.x, 0, u.z⟩

/-- Side view: the hoop's side view is a point, or both side views are non-zero and ≥ 30° apart. -/
def AngleSideP (u v : RV) : Prop := sideOf v = ⟨0, 0, 0⟩ ∨ Angle3DP (sideOf u) (sideOf v)

theorem toR_eq_zero_iff (u : Vec3) : u.toR = ⟨0, 0, 0⟩ ↔ u = Vec3.zero := by
  constructor
  · intro h
    have hx : (u.x : ℝ) = 0 := congrArg RV.x h
    have hy : (u.y : ℝ) = 0 := congrArg RV.y h
    have hz : (u.z : ℝ) = 0 := congrArg RV.z h
    have : u = ⟨u.x, u.y, u.z⟩ := rfl
    rw [this]
    simp only [Vec3.zero, Vec3.mk.injEq]
    exact ⟨by exact_mod_cast hx, by exact_mod_cast hy, by exact_mod_cast hz⟩
  · rintro rfl; exact Vec3.toR_zero

theorem normSq_pos_of_ne {u : Vec3} (h : u ≠ Vec3.zero) : 0 < RV.normSq u.toR := by
  rcases (RV.normSq_nonneg u.toR).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso; apply h
    rw [← toR_eq_zero_iff]
    have h0 : u.toR.x ^ 2 + u.toR.y ^ 2 + u.toR.z ^ 2 = 0 := by rw [← RV.normSq_eq]; exact heq.symm
    have hx : u.toR.x = 0 := by nlinarith [sq_nonneg u.toR.x, sq_nonneg u.toR.y, sq_nonneg u.toR.z]
    have hy : u.toR.y = 0 := by nlinarith [sq_nonneg u.toR.x, sq_nonneg u.toR.y, sq_nonneg u.toR.z]
    have hz : u.toR.z = 0 := by nlinarith [sq_nonneg u.toR.x, sq_nonneg u.toR.y, sq_nonneg u.toR.z]
    ext
    · exact hx
    · exact hy
    · exact hz

theorem angle3D_iff (u v : Vec3) : angle3D u v = true ↔ Angle3DP u.toR v.toR := by
  unfold angle3D Angle3DP lineAngleGe30
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq]
  rw [toR_eq_zero_iff, toR_eq_zero_iff]
  constructor
  · rintro ⟨⟨hu, hv⟩, h⟩
    refine ⟨hu, hv, ?_⟩
    rw [lineAngleGe30_iff (normSq_pos_of_ne hu) (normSq_pos_of_ne hv) (RV.dot_sq_le _ _),
      ← Vec3.cast_dot, ← Vec3.cast_normSq, ← Vec3.cast_normSq]
    exact_mod_cast h
  · rintro ⟨hu, hv, h⟩
    refine ⟨⟨hu, hv⟩, ?_⟩
    rw [lineAngleGe30_iff (normSq_pos_of_ne hu) (normSq_pos_of_ne hv) (RV.dot_sq_le _ _),
      ← Vec3.cast_dot, ← Vec3.cast_normSq, ← Vec3.cast_normSq] at h
    exact_mod_cast h

theorem sideOf_toR (u : Vec3) : sideOf u.toR = (⟨u.x, 0, u.z⟩ : Vec3).toR := by
  ext <;> simp [sideOf, Vec3.toR]

theorem angleSide_iff (u v : Vec3) : angleSide u v = true ↔ AngleSideP u.toR v.toR := by
  unfold angleSide AngleSideP
  simp only [Bool.or_eq_true, beq_iff_eq]
  rw [sideOf_toR, sideOf_toR, toR_eq_zero_iff, angle3D_iff]

/-- At every point of piece `s` within `onTol` of the brace end `e`, the brace
direction `u` and the piece's tangent satisfy `A`. -/
def AngleNear (d : Design) (A : RV → RV → Prop) (u e : Vec3) (s : Segment) : Prop :=
  ∀ q ∈ pieceSet d s, RV.normSq (e.toR - q) ≤ (onTol : ℝ) ^ 2 → A u.toR (tangentR d s q)

theorem decides_angleAt (d : Design) (test : Vec3 → Vec3 → Bool) (A : RV → RV → Prop)
    (htest : ∀ u v, test u v = true ↔ A u.toR v.toR) (u e : Vec3) (s : Segment) :
    Decides (angleAtPieceTri d test u e s) (AngleNear d A u e s) := by
  cases s with
  | line i j =>
    unfold angleAtPieceTri
    have h := Decides.imp (decides_onPiece d e (.line i j))
      (Decides.ofBool (htest u (Segment.b d (.line i j) - Segment.a d (.line i j))))
    refine h.congr ⟨fun hi q hq hd => ?_, fun hn ⟨q, hq, hd⟩ => ?_⟩
    · have := hi ⟨q, hq, hd⟩
      show A u.toR (Segment.b d (.line i j) - Segment.a d (.line i j)).toR
      exact this
    · exact hn q hq hd
  | arc i v j =>
    unfold angleAtPieceTri
    have hp := decides_onPiece d e (.arc i v j)
    constructor
    · intro hyes
      cases ht : onPieceTri d e (.arc i v j) <;> simp [ht, Tri.imp, Tri.not, Tri.or] at hyes
      intro q hq hd
      exact absurd ⟨q, hq, hd⟩ (hp.no ht)
    · intro hno
      cases ht : onPieceTri d e (.arc i v j) <;> simp [ht, Tri.imp, Tri.not, Tri.or] at hno

def BraceAngleP (d : Design) (A : RV → RV → Prop) : Prop :=
  ∀ b ∈ d.withRole .mainHoopBrace, ∀ first ∈ [true, false],
    PairP (b.ends d) (fun p q => ∀ h ∈ d.withRole .mainHoop, ∀ s ∈ h.segments,
      AngleNear d A (b.dirAtEnd d first) (if first then p else q) s) True

theorem decides_braceAngle (d : Design) (test : Vec3 → Vec3 → Bool) (A : RV → RV → Prop)
    (htest : ∀ u v, test u v = true ↔ A u.toR v.toR) :
    Decides (Tri.all (d.withRole .mainHoopBrace) (braceAngleTri d test)) (BraceAngleP d A) :=
  Decides.all fun b _ => Decides.all fun first _ => by
    exact Decides.pair (fun p q => Decides.all fun h _ => Decides.all fun s _ =>
      decides_angleAt d test A htest _ _ s) Decides.yes_true

def F_5_9_5_3d.Spec (d : Design) : Prop := BraceAngleP d Angle3DP
theorem F_5_9_5_3d.decides (d : Design) : Decides (F_5_9_5_3d.decide d) (F_5_9_5_3d.Spec d) :=
  decides_braceAngle d angle3D Angle3DP angle3D_iff

def F_5_9_5_side.Spec (d : Design) : Prop := BraceAngleP d AngleSideP
theorem F_5_9_5_side.decides (d : Design) : Decides (F_5_9_5_side.decide d) (F_5_9_5_side.Spec d) :=
  decides_braceAngle d angleSide AngleSideP angleSide_iff

/-! ## F.5.6.1 -/

def F_5_6_1.Spec (d : Design) : Prop := d.withRole .mainHoop ≠ [] ∧ d.withRole .frontHoop ≠ []

theorem F_5_6_1.decides (d : Design) : Decides (F_5_6_1.decide d) (F_5_6_1.Spec d) :=
  Decides.ofBool (by simp [F_5_6_1.Spec, List.isEmpty_iff])

/-! ## F.5.8.2, F.5.7.3 hoop feet -/

def HoopFeetP (d : Design) (hoop : Role) : Prop :=
  ∀ sd ∈ Side.all, ∃ h ∈ d.withRole hoop, ∃ e ∈ h.ends d, sd.has e = true ∧ OnRole d e.toR .sideImpactLower

theorem decides_hoopFeet (d : Design) (hoop : Role) :
    Decides (Tri.all Side.all (hoopFootTri d hoop)) (HoopFeetP d hoop) :=
  Decides.all fun sd _ => Decides.any fun h _ => Decides.any fun e _ =>
    (Decides.ofBool Iff.rfl).and (decides_onRole d e .sideImpactLower)

def F_5_8_2.Spec (d : Design) : Prop := HoopFeetP d .mainHoop
theorem F_5_8_2.decides (d : Design) : Decides (F_5_8_2.decide d) (F_5_8_2.Spec d) := decides_hoopFeet d _
def F_5_7_3.Spec (d : Design) : Prop := HoopFeetP d .frontHoop
theorem F_5_7_3.decides (d : Design) : Decides (F_5_7_3.decide d) (F_5_7_3.Spec d) := decides_hoopFeet d _

/-! ## Braces -/

def BraceOkP (d : Design) (hoop : Role) (forward : Bool) (sd : Side) (e o : Vec3) : Prop :=
  (sd.has e = true ∧ OnRole d e.toR hoop) ∧ (if forward then e.x < o.x else e.x ≠ o.x)

def BraceOnSideP (d : Design) (brace hoop : Role) (forward : Bool) : Prop :=
  ∀ sd ∈ Side.all, ∃ b ∈ d.withRole brace,
    PairP (b.ends d) (fun p q => BraceOkP d hoop forward sd p q ∨ BraceOkP d hoop forward sd q p) False

theorem decides_braceOk (d : Design) (hoop : Role) (forward : Bool) (sd : Side) (e o : Vec3) :
    Decides (((Tri.ofBool (sd.has e)).and (onRoleTri d e hoop)).and
      (Tri.ofBool (if forward then decide (e.x < o.x) else decide (e.x ≠ o.x)))) (BraceOkP d hoop forward sd e o) :=
  ((Decides.ofBool Iff.rfl).and (decides_onRole d e hoop)).and
    (Decides.ofBool (by cases forward <;> simp))

theorem decides_braceOnSide (d : Design) (brace hoop : Role) (forward : Bool) :
    Decides (Tri.all Side.all (braceOnSideTri d brace hoop forward)) (BraceOnSideP d brace hoop forward) :=
  Decides.all fun sd _ => Decides.any fun b _ => by
    exact Decides.pair (fun p q => (decides_braceOk d hoop forward sd p q).or (decides_braceOk d hoop forward sd q p))
      Decides.no_false

def F_5_9_2.Spec (d : Design) : Prop := BraceOnSideP d .mainHoopBrace .mainHoop false
theorem F_5_9_2.decides (d : Design) : Decides (F_5_9_2.decide d) (F_5_9_2.Spec d) := decides_braceOnSide d _ _ _
def F_6_3_2.Spec (d : Design) : Prop := BraceOnSideP d .frontHoopBrace .frontHoop true
theorem F_6_3_2.decides (d : Design) : Decides (F_6_3_2.decide d) (F_6_3_2.Spec d) := decides_braceOnSide d _ _ _

def F_5_9_6.Spec (d : Design) : Prop := ∀ m ∈ d.withRole .mainHoopBrace, m.hasArc = false
theorem F_5_9_6.decides (d : Design) : Decides (F_5_9_6.decide d) (F_5_9_6.Spec d) :=
  Decides.all fun m _ => Decides.ofBool (by simp)
def F_6_3_6.Spec (d : Design) : Prop := ∀ m ∈ d.withRole .frontHoopBrace, m.hasArc = false
theorem F_6_3_6.decides (d : Design) : Decides (F_6_3_6.decide d) (F_6_3_6.Spec d) :=
  Decides.all fun m _ => Decides.ofBool (by simp)

def F_6_3_3.Spec (d : Design) : Prop :=
  ∀ b ∈ d.withRole .frontHoopBrace, ∃ e ∈ b.ends d, OnRole d e.toR .frontBulkhead
theorem F_6_3_3.decides (d : Design) : Decides (F_6_3_3.decide d) (F_6_3_3.Spec d) :=
  Decides.all fun b _ => Decides.onlyYes (Decides.any fun e _ => decides_onRole d e .frontBulkhead)

/-! ## Side impact structure -/

def F_6_4_3.Spec (d : Design) : Prop := ∀ sd ∈ Side.all, 3 ≤ sisCount d sd
theorem F_6_4_3.decides (d : Design) : Decides (F_6_4_3.decide d) (F_6_4_3.Spec d) :=
  Decides.ofBool (by simp [F_6_4_3.Spec, List.all_eq_true])

def ConnectsP (d : Design) (r : Role) (sd : Side) (X Y : Vec3 → Prop) : Prop :=
  ∃ u ∈ d.withRoleOn r sd, PairP (u.ends d) (fun p q => (X p ∧ Y q) ∨ (X q ∧ Y p)) False

theorem decides_connects (d : Design) (r : Role) (sd : Side) (onX onY : Vec3 → Tri) (X Y : Vec3 → Prop)
    (hX : ∀ p, Decides (onX p) (X p)) (hY : ∀ p, Decides (onY p) (Y p)) :
    Decides (connectsTri d r sd onX onY) (ConnectsP d r sd X Y) :=
  Decides.any fun u _ => by
    exact Decides.pair (fun p q => ((hX p).and (hY q)).or ((hX q).and (hY p))) Decides.no_false

def F_6_4_4_a.Spec (d : Design) : Prop :=
  ∀ sd ∈ Side.all, ConnectsP d .sideImpactUpper sd (fun p => OnRole d p.toR .mainHoop) (fun p => OnRole d p.toR .frontHoop)

theorem F_6_4_4_a.decides (d : Design) : Decides (F_6_4_4_a.decide d) (F_6_4_4_a.Spec d) :=
  Decides.all fun sd _ =>
    (decides_connects d _ sd _ _ _ _ (fun p => decides_onRole d p _) (fun p => decides_onRole d p _)).softenNo _

def NearEndP (d : Design) (r : Role) (p : Vec3) : Prop :=
  ∃ h ∈ d.withRole r, ∃ e ∈ h.ends d, (p - e).normSq ≤ onTol * onTol

theorem decides_nearEnd (d : Design) (r : Role) (p : Vec3) : Decides (nearEndTri d r p) (NearEndP d r p) :=
  Decides.any fun h _ => Decides.any fun e _ => Decides.ofBoolDecide

def F_6_4_5.Spec (d : Design) : Prop :=
  ∀ sd ∈ Side.all, ConnectsP d .sideImpactLower sd (NearEndP d .mainHoop) (NearEndP d .frontHoop)

theorem F_6_4_5.decides (d : Design) : Decides (F_6_4_5.decide d) (F_6_4_5.Spec d) :=
  Decides.all fun sd _ => decides_connects d _ sd _ _ _ _ (decides_nearEnd d _) (decides_nearEnd d _)

def OffHoopsP (d : Design) (e : Vec3) : Prop := ¬ OnRole d e.toR .mainHoop ∧ ¬ OnRole d e.toR .frontHoop

def DiagonalP (d : Design) (strict : Bool) (g : Member) : Prop :=
  PairP (g.ends d) (fun p q =>
    let joins := (OnRole d p.toR .sideImpactUpper ∧ OnRole d q.toR .sideImpactLower) ∨
      (OnRole d q.toR .sideImpactUpper ∧ OnRole d p.toR .sideImpactLower)
    if strict then joins ∧ (OffHoopsP d p ∧ OffHoopsP d q) else joins) False

theorem decides_diagonal (d : Design) (strict : Bool) (g : Member) :
    Decides (diagonalTri d strict g) (DiagonalP d strict g) := by
  unfold diagonalTri
  refine Decides.pair (fun p q => ?_) Decides.no_false
  have hj := ((decides_onRole d p .sideImpactUpper).and (decides_onRole d q .sideImpactLower)).or
    ((decides_onRole d q .sideImpactUpper).and (decides_onRole d p .sideImpactLower))
  have hoff : ∀ e, Decides ((onRoleTri d e .mainHoop).not.and (onRoleTri d e .frontHoop).not) (OffHoopsP d e) :=
    fun e => (decides_onRole d e _).not.and (decides_onRole d e _).not
  cases strict
  · exact hj
  · exact hj.and ((hoff p).and (hoff q))

def F_6_4_6_a.Spec (d : Design) : Prop :=
  d.withRole .sideImpactDiagonal ≠ [] ∧ ∀ g ∈ d.withRole .sideImpactDiagonal, DiagonalP d true g
theorem F_6_4_6_a.decides (d : Design) : Decides (F_6_4_6_a.decide d) (F_6_4_6_a.Spec d) :=
  (Decides.ofBool (by simp [List.isEmpty_iff])).and (Decides.all fun g _ => decides_diagonal d true g)

def F_6_4_6_a_incl.Spec (d : Design) : Prop :=
  d.withRole .sideImpactDiagonal ≠ [] ∧ ∀ g ∈ d.withRole .sideImpactDiagonal, DiagonalP d false g
theorem F_6_4_6_a_incl.decides (d : Design) : Decides (F_6_4_6_a_incl.decide d) (F_6_4_6_a_incl.Spec d) :=
  (Decides.ofBool (by simp [List.isEmpty_iff])).and (Decides.all fun g _ => decides_diagonal d false g)

/-! ## Bulkhead supports, shoulder bar, brace supports, head restraint protection -/

def F_6_2_3_count.Spec (d : Design) : Prop :=
  ∀ sd ∈ Side.all, 3 ≤ (d.withRoleOn .frontBulkheadSupport sd).length
theorem F_6_2_3_count.decides (d : Design) : Decides (F_6_2_3_count.decide d) (F_6_2_3_count.Spec d) :=
  Decides.ofBool (by simp [F_6_2_3_count.Spec, List.all_eq_true])

def ShbP (d : Design) (m : Member) : Prop :=
  PairP (m.ends d) (fun p q => (OnRole d p.toR .mainHoop ∧ OnRole d q.toR .mainHoop) ∧ p.y * q.y < 0) False

def F_6_5_1_b.Spec (d : Design) : Prop :=
  d.withRole .shoulderHarnessBar ≠ [] ∧ ∀ m ∈ d.withRole .shoulderHarnessBar, ShbP d m
theorem F_6_5_1_b.decides (d : Design) : Decides (F_6_5_1_b.decide d) (F_6_5_1_b.Spec d) :=
  (Decides.ofBool (by simp [List.isEmpty_iff])).and (Decides.all fun m _ => by
    unfold shbTri
    exact Decides.pair (fun p q => ((decides_onRole d p _).and (decides_onRole d q _)).and Decides.ofBoolDecide)
      Decides.no_false)

def SupportAtNodeP (d : Design) (r : Role) (sd : Side) : Prop :=
  ∃ s ∈ d.withRole .mainHoopBraceSupport, ∃ e ∈ s.ends d, sd.has e = true ∧
    ∃ u ∈ d.withRole r, ∃ f ∈ u.ends d, OnRole d f.toR .mainHoop ∧ (e - f).normSq ≤ onTol * onTol

theorem decides_supportAtNode (d : Design) (r : Role) (sd : Side) :
    Decides (supportAtNodeTri d r sd) (SupportAtNodeP d r sd) :=
  Decides.any fun s _ => Decides.any fun e _ => (Decides.ofBool Iff.rfl).and
    (Decides.any fun u _ => Decides.any fun f _ => (decides_onRole d f _).and Decides.ofBoolDecide)

def F_6_6_2_a.Spec (d : Design) : Prop := ∀ sd ∈ Side.all, SupportAtNodeP d .sideImpactUpper sd
theorem F_6_6_2_a.decides (d : Design) : Decides (F_6_6_2_a.decide d) (F_6_6_2_a.Spec d) :=
  Decides.all fun sd _ => decides_supportAtNode d _ sd
def F_6_6_2_b.Spec (d : Design) : Prop := ∀ sd ∈ Side.all, SupportAtNodeP d .sideImpactLower sd
theorem F_6_6_2_b.decides (d : Design) : Decides (F_6_6_2_b.decide d) (F_6_6_2_b.Spec d) :=
  Decides.all fun sd _ => decides_supportAtNode d _ sd

def F_5_10_1_a.Spec (d : Design) : Prop :=
  ∀ m ∈ d.withRole .headRestraintProtection, ∀ e ∈ m.ends d,
    ∃ b ∈ d.withRole .mainHoopBrace, ∃ f ∈ b.ends d, OnRole d f.toR .mainHoop ∧ (e - f).normSq ≤ onTol * onTol
theorem F_5_10_1_a.decides (d : Design) : Decides (F_5_10_1_a.decide d) (F_5_10_1_a.Spec d) :=
  Decides.all fun m _ => Decides.all fun e _ => Decides.any fun b _ => Decides.any fun f _ =>
    (decides_onRole d f _).and Decides.ofBoolDecide

end Chassis
