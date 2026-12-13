import ChassisProofs.Rules.Ground
import ChassisProofs.Rules.Bodywork
import ChassisProofs.Rules.Layout

/-!
# T.7 Bodywork and Aerodynamic Devices: statements and proofs
-/

namespace Chassis

/-! ## Regions over ℝ -/

def HP.holdsR (h : HP) (x y : ℝ) : Prop :=
  if h.gt then (h.c : ℝ) < (if h.onX then x else y) else (if h.onX then x else y) < (h.c : ℝ)

/-- `(x, y)` is in the box's plan rectangle. -/
def InPlanR (p : Part) (x y : ℝ) : Prop := (p.min.x : ℝ) ≤ x ∧ x ≤ p.max.x ∧ (p.min.y : ℝ) ≤ y ∧ y ≤ p.max.y

/-- No point of the box's plan rectangle is in the region. -/
def AvoidsP (p : Part) (R : List HP) : Prop := ∀ x y : ℝ, InPlanR p x y → ¬ ∀ h ∈ R, h.holdsR x y

/-- Every point of the box in the region is at most `L` above the ground `g`. -/
def HeightP (p : Part) (g L : ℚ) (R : List HP) : Prop :=
  ∀ x y z : ℝ, InPlanR p x y → (p.min.z : ℝ) ≤ z → z ≤ p.max.z → (∀ h ∈ R, h.holdsR x y) → z - g ≤ L

theorem misses_spec {p : Part} {h : HP} (hm : h.misses p = true) {x y : ℝ} (hp : InPlanR p x y) :
    ¬ h.holdsR x y := by
  obtain ⟨x1, x2, y1, y2⟩ := hp
  obtain ⟨onX, gt, c⟩ := h
  cases onX <;> cases gt <;>
    simp only [HP.misses, HP.lo, HP.hi, HP.holdsR, decide_eq_true_eq, Bool.false_eq_true, ite_true,
      ite_false] at hm ⊢ <;> intro hc
  · have : ((c : ℚ) : ℝ) ≤ p.min.y := by exact_mod_cast hm
    linarith
  · have : ((p.max.y : ℚ) : ℝ) ≤ c := by exact_mod_cast hm
    linarith
  · have : ((c : ℚ) : ℝ) ≤ p.min.x := by exact_mod_cast hm
    linarith
  · have : ((p.max.x : ℚ) : ℝ) ≤ c := by exact_mod_cast hm
    linarith

theorem clash_spec {h k : HP} (hc : h.clash k = true) (x y : ℝ) : ¬ (h.holdsR x y ∧ k.holdsR x y) := by
  obtain ⟨onX, gt, c⟩ := h
  obtain ⟨onX', gt', c'⟩ := k
  simp only [HP.clash, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hc
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hle⟩ := hc
  have hle' : ((c' : ℚ) : ℝ) ≤ c := by exact_mod_cast hle
  cases onX <;> simp only [HP.holdsR, ite_true, Bool.false_eq_true, ite_false] <;> rintro ⟨h1, h2⟩ <;> linarith

theorem emptyCert_spec {p : Part} {R : List HP} (h : emptyCert p R = true) : AvoidsP p R := by
  intro x y hp hall
  simp only [emptyCert, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨k, hk, hm⟩ | ⟨k, hk, k', hk', hc⟩
  · exact misses_spec hm hp (hall k hk)
  · exact clash_spec hc x y ⟨hall k hk, hall k' hk'⟩

theorem holds_cast {h : HP} {x y : ℚ} (hh : h.holds x y = true) : h.holdsR x y := by
  obtain ⟨onX, gt, c⟩ := h
  cases onX <;> cases gt <;>
    simp only [HP.holds, HP.holdsR, decide_eq_true_eq, Bool.false_eq_true, ite_true, ite_false] at hh ⊢ <;>
    exact_mod_cast hh

theorem witness_spec {p : Part} {R : List HP} {q : ℚ × ℚ} (h : witness? p R = some q) :
    InPlanR p q.1 q.2 ∧ ∀ k ∈ R, k.holdsR q.1 q.2 := by
  have hq := List.find?_some h
  simp only [Bool.and_eq_true, inPlan, decide_eq_true_eq, List.all_eq_true] at hq
  obtain ⟨⟨x1, x2, y1, y2⟩, hall⟩ := hq
  exact ⟨⟨by exact_mod_cast x1, by exact_mod_cast x2, by exact_mod_cast y1, by exact_mod_cast y2⟩,
    fun k hk => holds_cast (hall k hk)⟩

theorem avoid_decides (p : Part) (R : List HP) : Decides (avoidTri p R) (AvoidsP p R) := by
  unfold avoidTri
  split
  · rename_i h; exact ⟨fun _ => emptyCert_spec h, fun h => nomatch h⟩
  · split
    · rename_i _ h
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨hp, hall⟩ := witness_spec hq
      exact ⟨(fun h => nomatch h), fun _ hA => hA _ _ hp hall⟩
    · exact Decides.unknown _

theorem height_decides (p : Part) (g L : ℚ) (R : List HP) : Decides (heightTri p g L R) (HeightP p g L R) := by
  unfold heightTri
  split
  · rename_i hle
    refine ⟨fun _ x y z _ _ hz _ => ?_, fun h => nomatch h⟩
    have : ((p.max.z - g : ℚ) : ℝ) ≤ L := by exact_mod_cast hle
    push_cast at this
    linarith
  · split
    · rename_i _ h
      exact ⟨fun _ x y z hp _ _ hall => absurd hall (emptyCert_spec h x y hp), fun h => nomatch h⟩
    · split
      · rename_i hgt _ h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hs, hz⟩ := h
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨hp, hall⟩ := witness_spec hq
        refine ⟨(fun h => nomatch h), fun _ hH => hgt ?_⟩
        have := hH _ _ _ hp (by exact_mod_cast hz) le_rfl hall
        exact_mod_cast (show ((p.max.z - g : ℚ) : ℝ) ≤ L by push_cast; exact this)
      · exact Decides.unknown _

theorem limits_decides (p : Part) (g : ℚ) (ls : List (List HP × ℚ)) :
    Decides (limitsTri p g ls) (∀ l ∈ ls, HeightP p g l.2 l.1) :=
  Decides.all fun l _ => height_decides p g l.2 l.1

/-! ## The car's reference planes -/

/-- The four tyres and ground give reference planes `G`, there is a Head Restraint Plane `h`, and `Q`. -/
def WithGeoP (d : Design) (Q : Geo → ℚ → Prop) : Prop :=
  match geo? d, hrp? d with
  | some G, some h => Q G h
  | _, _ => False

theorem withGeo_decides (d : Design) (f : Geo → ℚ → Tri) (Q : Geo → ℚ → Prop) (hf : ∀ G h, Decides (f G h) (Q G h)) :
    Decides (withGeo d f) (WithGeoP d Q) := by
  unfold withGeo WithGeoP
  rcases geo? d with _ | G <;> rcases hrp? d with _ | h
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact hf G h

/-! ## T.7.5, T.7.6, T.7.7.1, T.7.7.2 -/

def LengthP (G : Geo) (p : Part) : Prop := AvoidsP p [gtX (G.fFront + 700)] ∧ AvoidsP p [ltX (G.rRear - 250)]

def T_7_5.Spec (d : Design) : Prop := ∀ p ∈ aeroParts d, WithGeoP d fun G _ => LengthP G p

theorem T_7_5.decides (d : Design) : Decides (T_7_5.decide d) (T_7_5.Spec d) :=
  Decides.all fun p _ => withGeo_decides d _ _ fun G _ => Decides.and (avoid_decides _ _) (avoid_decides _ _)

noncomputable def lineLR (G : Geo) (x : ℝ) : ℝ := G.lro + (x - G.rx) * (G.lfo - G.lro) / (G.fx - G.rx)
noncomputable def lineRR (G : Geo) (x : ℝ) : ℝ := G.rro + (x - G.rx) * (G.rfo - G.rro) / (G.fx - G.rx)

theorem lineL_cast (G : Geo) (x : ℚ) : ((lineL G x : ℚ) : ℝ) = lineLR G x := by
  unfold lineL lineLR; push_cast; ring
theorem lineR_cast (G : Geo) (x : ℚ) : ((lineR G x : ℚ) : ℝ) = lineRR G x := by
  unfold lineR lineRR; push_cast; ring

/-- Between the axles every point is inboard of the lines joining the tyres' outer faces. -/
def BetweenP (G : Geo) (p : Part) : Prop :=
  ∀ x y : ℝ, InPlanR p x y → (G.rx : ℝ) ≤ x → x ≤ G.fx → y ≤ lineLR G x ∧ lineRR G x ≤ y

/-- An affine function is at least the smaller of its values at the ends of an interval. -/
theorem affine_ge_min (a k x1 x2 x : ℝ) (h1 : x1 ≤ x) (h2 : x ≤ x2) :
    min (a + x1 * k) (a + x2 * k) ≤ a + x * k := by
  rcases le_total 0 k with hk | hk
  · exact le_trans (min_le_left _ _) (by nlinarith)
  · exact le_trans (min_le_right _ _) (by nlinarith)

theorem affine_le_max (a k x1 x2 x : ℝ) (h1 : x1 ≤ x) (h2 : x ≤ x2) :
    a + x * k ≤ max (a + x1 * k) (a + x2 * k) := by
  rcases le_total 0 k with hk | hk
  · exact le_trans (by nlinarith) (le_max_right _ _)
  · exact le_trans (by nlinarith) (le_max_left _ _)

theorem lineLR_eq (G : Geo) (x : ℝ) : lineLR G x = (G.lro - G.rx * ((G.lfo - G.lro) / (G.fx - G.rx))) +
    x * ((G.lfo - G.lro) / (G.fx - G.rx)) := by unfold lineLR; ring
theorem lineRR_eq (G : Geo) (x : ℝ) : lineRR G x = (G.rro - G.rx * ((G.rfo - G.rro) / (G.fx - G.rx))) +
    x * ((G.rfo - G.rro) / (G.fx - G.rx)) := by unfold lineRR; ring

theorem between_decides (G : Geo) (p : Part) : Decides (betweenTri G p) (BetweenP G p) := by
  unfold betweenTri
  split
  · rename_i h
    refine ⟨fun _ x y hp hx1 hx2 => ?_, fun h => nomatch h⟩
    obtain ⟨px1, px2, py1, py2⟩ := hp
    exfalso
    rcases h with h | h | h | h
    · have : ((p.max.x : ℚ) : ℝ) < G.rx := by exact_mod_cast h
      linarith
    · have : ((G.fx : ℚ) : ℝ) < p.min.x := by exact_mod_cast h
      linarith
    · have : ((p.max.y : ℚ) : ℝ) < p.min.y := by exact_mod_cast h
      linarith
    · have : ((p.max.x : ℚ) : ℝ) < p.min.x := by exact_mod_cast h
      linarith
  split
  · exact Decides.unknown _
  rename_i h hg
  push_neg at h hg
  obtain ⟨hr, hf, hy, hxx⟩ := h
  dsimp only
  apply Decides.ofBool
  simp only [decide_eq_true_eq]
  have e1 := lineL_cast G (max p.min.x G.rx)
  have e2 := lineL_cast G (min p.max.x G.fx)
  have e3 := lineR_cast G (max p.min.x G.rx)
  have e4 := lineR_cast G (min p.max.x G.fx)
  constructor
  · rintro ⟨l1, l2, r1, r2⟩ x y hp hx1 hx2
    obtain ⟨px1, px2, py1, py2⟩ := hp
    have l1' : ((p.max.y : ℚ) : ℝ) ≤ lineLR G ((max p.min.x G.rx : ℚ) : ℝ) := by rw [← e1]; exact_mod_cast l1
    have l2' : ((p.max.y : ℚ) : ℝ) ≤ lineLR G ((min p.max.x G.fx : ℚ) : ℝ) := by rw [← e2]; exact_mod_cast l2
    have r1' : lineRR G ((max p.min.x G.rx : ℚ) : ℝ) ≤ ((p.min.y : ℚ) : ℝ) := by rw [← e3]; exact_mod_cast r1
    have r2' : lineRR G ((min p.max.x G.fx : ℚ) : ℝ) ≤ ((p.min.y : ℚ) : ℝ) := by rw [← e4]; exact_mod_cast r2
    have hx1' : (((max p.min.x G.rx : ℚ)) : ℝ) ≤ x := by push_cast; exact max_le px1 hx1
    have hx2' : x ≤ (((min p.max.x G.fx : ℚ)) : ℝ) := by push_cast; exact le_min px2 hx2
    rw [lineLR_eq] at l1' l2' ⊢
    rw [lineRR_eq] at r1' r2' ⊢
    constructor
    · exact le_trans py2 (le_trans (le_min l1' l2') (affine_ge_min _ _ _ _ x hx1' hx2'))
    · exact le_trans (affine_le_max _ _ _ _ x hx1' hx2') (le_trans (max_le r1' r2') py1)
  · intro hB
    have a1 : max p.min.x G.rx ≤ p.max.x := max_le hxx hr
    have a2 : max p.min.x G.rx ≤ G.fx := max_le hf hg
    have b1 : p.min.x ≤ min p.max.x G.fx := le_min hxx hf
    have b2 : G.rx ≤ min p.max.x G.fx := le_min hr hg
    have at1 := fun (y : ℚ) (hy1 : p.min.y ≤ y) (hy2 : y ≤ p.max.y) =>
      hB ((max p.min.x G.rx : ℚ) : ℝ) (y : ℝ)
        ⟨by exact_mod_cast le_max_left _ _, by exact_mod_cast a1, by exact_mod_cast hy1, by exact_mod_cast hy2⟩
        (by exact_mod_cast le_max_right _ _) (by exact_mod_cast a2)
    have at2 := fun (y : ℚ) (hy1 : p.min.y ≤ y) (hy2 : y ≤ p.max.y) =>
      hB ((min p.max.x G.fx : ℚ) : ℝ) (y : ℝ)
        ⟨by exact_mod_cast b1, by exact_mod_cast min_le_left _ _, by exact_mod_cast hy1, by exact_mod_cast hy2⟩
        (by exact_mod_cast b2) (by exact_mod_cast min_le_right _ _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := (at1 p.max.y hy le_rfl).1; rw [← e1] at this; exact_mod_cast this
    · have := (at2 p.max.y hy le_rfl).1; rw [← e2] at this; exact_mod_cast this
    · have := (at1 p.min.y le_rfl hy).2; rw [← e3] at this; exact_mod_cast this
    · have := (at2 p.min.y le_rfl hy).2; rw [← e4] at this; exact_mod_cast this

def WidthP (G : Geo) (h : ℚ) (p : Part) : Prop :=
  (AvoidsP p [gtX G.fx, gtY G.lfo] ∧ AvoidsP p [gtX G.fx, ltY G.rfo]) ∧
    (BetweenP G p ∧ ((AvoidsP p [ltX G.rx, gtY G.lri] ∧ AvoidsP p [ltX G.rx, ltY G.rri]) ∧ AvoidsP p [ltX G.rx, gtX h]))

def T_7_6.Spec (d : Design) : Prop := ∀ p ∈ aeroParts d, WithGeoP d fun G h => WidthP G h p

theorem T_7_6.decides (d : Design) : Decides (T_7_6.decide d) (T_7_6.Spec d) :=
  Decides.all fun p _ => withGeo_decides d _ _ fun G h =>
    Decides.and (Decides.and (avoid_decides _ _) (avoid_decides _ _))
      (Decides.and (between_decides G p)
        (Decides.and (Decides.and (avoid_decides _ _) (avoid_decides _ _)) (avoid_decides _ _)))

def T_7_7_1.Spec (d : Design) : Prop :=
  ∀ p ∈ aeroParts d, WithGeoP d fun G h => ∀ l ∈ aeroLimits G h, HeightP p G.g l.2 l.1

theorem T_7_7_1.decides (d : Design) : Decides (T_7_7_1.decide d) (T_7_7_1.Spec d) :=
  Decides.all fun p _ => withGeo_decides d _ _ fun G h => limits_decides p G.g _

def T_7_7_2.Spec (d : Design) : Prop :=
  ∀ p ∈ bodyParts d, WithGeoP d fun G h => ∀ l ∈ bodyLimits G h, HeightP p G.g l.2 l.1

theorem T_7_7_2.decides (d : Design) : Decides (T_7_7_2.decide d) (T_7_7_2.Spec d) :=
  Decides.all fun p _ => withGeo_decides d _ _ fun G h => limits_decides p G.g _

/-! ## T.7.4 -/

def V11BoxP (d : Design) (p : Part) : Prop :=
  ∀ w ∈ d.wheels, ¬ OverTyreP (partBox p) w ∧ ¬ (OutboardP (partBox p) w ∧ SideDiscP (partBox p) w) ∧
    ¬ ∃ x y z : ℝ, InBoxR (partBox p) x y z ∧ InZoneR (tyreZone w) x y

def GroundBoxP (d : Design) (p : Part) : Prop :=
  match ground? d, travelCorners? d with
  | some g, some cs => ∀ a b c : ℝ, Feasible cs a b c → ∀ q, ObsMem (partObs1 p) q → q ∉ Grounded g a b c
  | _, _ => False

theorem v11Box_iff (d : Design) (p : Part) : v11Box d p = true ↔ V11BoxP d p := by
  unfold v11Box V11BoxP
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, overTyre_iff,
    outboardOf_iff, sideOverlap_iff, enters_iff, and_assoc]

theorem groundBox_decides (d : Design) (p : Part) : Decides (groundBox d p) (GroundBoxP d p) := by
  unfold groundBox GroundBoxP
  rcases ground? d with _ | g <;> rcases travelCorners? d with _ | cs
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · dsimp only
    split
    · rename_i h
      exact ⟨fun _ a b c hf q hq => obsAbove_spec h hf hq, fun h => nomatch h⟩
    · exact Decides.unknown _

def T_7_4.Spec (d : Design) : Prop :=
  d.wheels ≠ [] ∧ ∀ p ∈ bodyParts d ++ aeroParts d, V11BoxP d p ∧ GroundBoxP d p

theorem T_7_4.decides (d : Design) : Decides (T_7_4.decide d) (T_7_4.Spec d) := by
  show Decides (if d.wheels.isEmpty then .unknown else Tri.all (bodyParts d ++ aeroParts d) (locTri d)) _
  split
  · exact Decides.unknown _
  · rename_i h
    have hne : d.wheels ≠ [] := by simpa using h
    exact (Decides.all fun p _ => Decides.and (Decides.ofBool (v11Box_iff d p)) (groundBox_decides d p)).congr
      ⟨fun q => ⟨hne, q⟩, fun q => q.2⟩

/-! ## T.7.2.4 -/

def T_7_2_4.Spec (d : Design) : Prop :=
  bodyParts d ≠ [] ∧ ∀ p ∈ edgeParts d, ∃ r, p.forwardEdgeRadiusMm = some r ∧ 38 ≤ r

theorem edge_decides (p : Part) : Decides (edgeTri p) (∃ r, p.forwardEdgeRadiusMm = some r ∧ 38 ≤ r) := by
  unfold edgeTri
  rcases p.forwardEdgeRadiusMm with _ | r
  · exact Decides.unknown _
  · exact (Decides.ofDecide (38 ≤ r)).congr ⟨fun h => ⟨r, rfl, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩

theorem T_7_2_4.decides (d : Design) : Decides (T_7_2_4.decide d) (T_7_2_4.Spec d) := by
  show Decides (if (bodyParts d).isEmpty then .unknown else Tri.all (edgeParts d) edgeTri) _
  split
  · exact Decides.unknown _
  · rename_i h
    have hne : bodyParts d ≠ [] := by simpa using h
    exact (Decides.all fun p _ => edge_decides p).congr ⟨fun q => ⟨hne, q⟩, fun q => q.2⟩

/-! ## T.7.1.4, T.7.1.5 and the evidence rows -/

def T_7_1_4.Spec (d : Design) : Prop := aeroParts d = []
def T_7_1_5.Spec (d : Design) : Prop := aeroParts d = []

theorem noAero_decides (d : Design) : Decides (noAeroTri d) (aeroParts d = []) := by
  unfold noAeroTri
  split
  · rename_i h; exact ⟨fun _ => by simpa using h, fun h => nomatch h⟩
  · exact Decides.unknown _

theorem T_7_1_4.decides (d : Design) : Decides (T_7_1_4.decide d) (T_7_1_4.Spec d) := noAero_decides d
theorem T_7_1_5.decides (d : Design) : Decides (T_7_1_5.decide d) (T_7_1_5.Spec d) := noAero_decides d

def T_7_1_2.Spec (_ : Design) : Prop := True
def T_7_1_3.Spec (_ : Design) : Prop := True
def T_7_2_3.Spec (_ : Design) : Prop := True
theorem T_7_1_2.decides (d : Design) : Decides (T_7_1_2.decide d) (T_7_1_2.Spec d) := Decides.unknown _
theorem T_7_1_3.decides (d : Design) : Decides (T_7_1_3.decide d) (T_7_1_3.Spec d) := Decides.unknown _
theorem T_7_2_3.decides (d : Design) : Decides (T_7_2_3.decide d) (T_7_2_3.Spec d) := Decides.unknown _

end Chassis
