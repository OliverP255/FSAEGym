import ChassisProofs.Rules.Brakes

/-! # F.9 and IC.5.4: statements and proofs -/

namespace Chassis

def F_9_1_2.Spec (d : Design) : Prop :=
  structural d ≠ [] → ∀ p ∈ fuelParts d, bottomR d (structural d) ≤ (p.min.z : ℝ)

theorem F_9_1_2.decides (d : Design) : Decides (F_9_1_2.decide d) (F_9_1_2.Spec d) := by
  show Decides (if (structural d).isEmpty || (fuelParts d).isEmpty then .unknown
    else Tri.all (fuelParts d) fun p => Interval.leTri (bottomI d (structural d)) p.min.z) _
  unfold F_9_1_2.Spec
  split
  · exact Decides.unknown _
  · rename_i hE
    have hne : structural d ≠ [] := by intro h; apply hE; simp [h]
    exact (Decides.all fun p _ => Interval.decides_le (holds_bottomI d _) p.min.z).congr
      ⟨fun h _ => h, fun h => h hne⟩

/-- An affine function on [xa, xb] lies between its end values. -/
theorem aff_mono {c k x0 xa xb x : ℚ} (ha : xa ≤ x) (hb : x ≤ xb) :
    (c + k * (x - x0) ≤ c + k * (xa - x0) ∧ c + k * (xb - x0) ≤ c + k * (x - x0)) ∨
    (c + k * (x - x0) ≤ c + k * (xb - x0) ∧ c + k * (xa - x0) ≤ c + k * (x - x0)) := by
  rcases le_total 0 k with hk | hk
  · right
    have e1 := mul_le_mul_of_nonneg_left (sub_le_sub_right hb x0) hk
    have e2 := mul_le_mul_of_nonneg_left (sub_le_sub_right ha x0) hk
    constructor <;> linarith
  · left
    have e1 := mul_le_mul_of_nonpos_left (sub_le_sub_right hb x0) hk
    have e2 := mul_le_mul_of_nonpos_left (sub_le_sub_right ha x0) hk
    constructor <;> linarith

theorem aff_ge {c k x0 xa xb x d M : ℚ} (ha : xa ≤ x) (hb : x ≤ xb)
    (h1 : M ≤ c + k * (xa - x0) + d) (h2 : M ≤ c + k * (xb - x0) + d) : M ≤ c + k * (x - x0) + d := by
  rcases aff_mono (c := c) (k := k) (x0 := x0) ha hb with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith

theorem aff_le0 {c k x0 xa xb x M : ℚ} (ha : xa ≤ x) (hb : x ≤ xb)
    (h1 : c + k * (xa - x0) ≤ M) (h2 : c + k * (xb - x0) ≤ M) : c + k * (x - x0) ≤ M := by
  rcases aff_mono (c := c) (k := k) (x0 := x0) ha hb with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith

theorem aff_ge0 {c k x0 xa xb x M : ℚ} (ha : xa ≤ x) (hb : x ≤ xb)
    (h1 : M ≤ c + k * (xa - x0)) (h2 : M ≤ c + k * (xb - x0)) : M ≤ c + k * (x - x0) := by
  rcases aff_mono (c := c) (k := k) (x0 := x0) ha hb with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith

theorem aff_sub_le {c k x0 xa xb x r M : ℚ} (ha : xa ≤ x) (hb : x ≤ xb)
    (h1 : c + k * (xa - x0) - r ≤ M) (h2 : c + k * (xb - x0) - r ≤ M) : c + k * (x - x0) - r ≤ M := by
  rcases aff_mono (c := c) (k := k) (x0 := x0) ha hb with ⟨u, v⟩ | ⟨u, v⟩ <;> linarith

/-- The bay's bounds are max/min of lines, so a slice inside at both ends is inside between. -/
theorem SIS.sliceIn_between (s : SIS) (p : Part) (h : ℚ) {xa xb x : ℚ} (ha : xa ≤ x) (hb : x ≤ xb)
    (h1 : s.sliceIn p h xa) (h2 : s.sliceIn p h xb) : s.sliceIn p h x := by
  unfold SIS.sliceIn SIS.ylo SIS.yhi SIS.zlo SIS.zhi SideTube.yAt SideTube.zAt at *
  simp only [max_le_iff, le_min_iff] at *
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨e1, e2⟩⟩ := h1
  obtain ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨c1', c2'⟩, ⟨e1', e2'⟩⟩ := h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact aff_le0 ha hb a1 a1'
  · exact aff_le0 ha hb a2 a2'
  · exact aff_ge0 ha hb b1 b1'
  · exact aff_ge0 ha hb b2 b2'
  · exact aff_sub_le ha hb c1 c1'
  · exact aff_sub_le ha hb c2 c2'
  · exact aff_ge ha hb e1 e1'
  · exact aff_ge ha hb e2 e2'

/-- The portion of `p` below the upper tubes' highest point lies in the bay at every x of `p`. -/
def BayP (s : SIS) (p : Part) : Prop :=
  s.topMax ≤ p.min.z ∨
  (p.min.x ≤ p.max.x ∧ s.xlo ≤ p.min.x ∧ p.max.x ≤ s.xhi ∧
    ∀ x, p.min.x ≤ x → x ≤ p.max.x → s.sliceIn p (min p.max.z s.topMax) x)

theorem inBay_iff (s : SIS) (p : Part) : inBay s p = true ↔ BayP s p := by
  unfold inBay BayP
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨h0, h1, h2, ha, hb⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h0, h1, h2, fun x hx1 hx2 => s.sliceIn_between p _ hx1 hx2 ha hb⟩
  · rintro (h | ⟨h0, h1, h2, hall⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h0, h1, h2, hall _ le_rfl h0, hall _ h0 le_rfl⟩

def F_9_1_1_a.Spec (d : Design) : Prop :=
  match sis? d with
  | some s => ∀ p ∈ fuelParts d, BayP s p
  | none => True

theorem F_9_1_1_a.decides (d : Design) : Decides (F_9_1_1_a.decide d) (F_9_1_1_a.Spec d) := by
  show Decides (match sis? d with
    | some s => if (fuelParts d).isEmpty then .unknown
      else (Tri.ofBool ((fuelParts d).all (inBay s))).onlyYes
    | none => .unknown) _
  unfold F_9_1_1_a.Spec
  rcases sis? d with _ | s
  · exact Decides.unknown _
  · show Decides (if (fuelParts d).isEmpty then .unknown
      else (Tri.ofBool ((fuelParts d).all (inBay s))).onlyYes) _
    split
    · exact Decides.unknown _
    · refine (Decides.ofBool ?_).onlyYes
      simp only [List.all_eq_true, inBay_iff]

def F_9_1_1_b.Spec (d : Design) : Prop :=
  match sis? d with
  | some s => ∀ p ∈ fuelOf d .tank, p.max.z ≤ s.topMin
  | none => True

theorem F_9_1_1_b.decides (d : Design) : Decides (F_9_1_1_b.decide d) (F_9_1_1_b.Spec d) := by
  show Decides (match sis? d with
    | some s => if (fuelOf d .tank).all (fun p => decide (p.max.z ≤ s.topMin)) then .yes else .unknown
    | none => .unknown) _
  unfold F_9_1_1_b.Spec
  rcases sis? d with _ | s
  · exact Decides.unknown _
  · show Decides (if (fuelOf d .tank).all (fun p => decide (p.max.z ≤ s.topMin)) then .yes else .unknown) _
    split
    · rename_i h
      exact ⟨fun _ => by simpa [List.all_eq_true] using h, (fun e => nomatch e)⟩
    · exact Decides.unknown _

def IC_5_4_1.Spec (d : Design) : Prop :=
  ∀ p ∈ fuelOf d .fillerNeck, match p.innerDiameterMm with
    | some id => 35 ≤ id
    | none => True

theorem IC_5_4_1.decides (d : Design) : Decides (IC_5_4_1.decide d) (IC_5_4_1.Spec d) := by
  show Decides (if (fuelOf d .fillerNeck).isEmpty then .unknown
    else Tri.all (fuelOf d .fillerNeck) fun p => match p.innerDiameterMm with
      | some id => Tri.ofBool (decide (35 ≤ id))
      | none => .unknown) _
  split
  · exact Decides.unknown _
  · refine Decides.all fun p _ => ?_
    rcases p.innerDiameterMm with _ | id
    · exact Decides.unknown _
    · exact Decides.ofBoolDecide

def IC_5_4_2_a.Spec (d : Design) : Prop :=
  match capNeck? d, tankTop? d with
  | some n, some t => 125 ≤ n.max.z - t
  | _, _ => True

theorem IC_5_4_2_a.decides (d : Design) : Decides (IC_5_4_2_a.decide d) (IC_5_4_2_a.Spec d) := by
  show Decides (match capNeck? d, tankTop? d with
    | some n, some t => Tri.ofBool (decide (125 ≤ n.max.z - t))
    | _, _ => .unknown) _
  unfold IC_5_4_2_a.Spec
  rcases capNeck? d with _ | n <;> rcases tankTop? d with _ | t
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.ofBoolDecide

def IC_5_4_2_b.Spec (d : Design) : Prop :=
  match capNeck? d with
  | some n => neckAxis n ≤ 30
  | none => True

theorem IC_5_4_2_b.decides (d : Design) : Decides (IC_5_4_2_b.decide d) (IC_5_4_2_b.Spec d) := by
  show Decides (match capNeck? d with
    | some n => Tri.ofBool (decide (neckAxis n ≤ 30))
    | none => .unknown) _
  unfold IC_5_4_2_b.Spec
  rcases capNeck? d with _ | n
  · exact Decides.unknown _
  · exact Decides.ofBoolDecide

def IC_5_4_3.Spec (d : Design) : Prop :=
  match tankTop? d with
  | some t => sightTubes d ≠ [] → ∃ p ∈ sightTubes d, 125 ≤ p.max.z - p.min.z ∧ t ≤ p.min.z
  | none => True

theorem IC_5_4_3.decides (d : Design) : Decides (IC_5_4_3.decide d) (IC_5_4_3.Spec d) := by
  show Decides (match tankTop? d with
    | some t => if (sightTubes d).isEmpty then .unknown else Tri.ofBool ((sightTubes d).any (sightOK t))
    | none => .unknown) _
  unfold IC_5_4_3.Spec
  rcases tankTop? d with _ | t
  · exact Decides.unknown _
  · show Decides (if (sightTubes d).isEmpty then .unknown else Tri.ofBool ((sightTubes d).any (sightOK t))) _
    split
    · exact Decides.unknown _
    · rename_i hE
      have hne : sightTubes d ≠ [] := by simpa using hE
      apply Decides.ofBool
      simp only [List.any_eq_true, sightOK, decide_eq_true_eq]
      exact ⟨fun h _ => h, fun h => h hne⟩

end Chassis
