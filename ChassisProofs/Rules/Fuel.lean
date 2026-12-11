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

/-- The portion of `p` below `top` lies in the bay box. -/
def BayP (b : Bay) (top : ℚ) (p : Part) : Prop :=
  top ≤ p.min.z ∨ (b.xlo ≤ p.min.x ∧ p.max.x ≤ b.xhi ∧ b.ylo ≤ p.min.y ∧ p.max.y ≤ b.yhi ∧ b.zlo ≤ p.min.z ∧
    min p.max.z top ≤ b.zhi)

def F_9_1_1_a.Spec (d : Design) : Prop :=
  match bay? d, usiTop? d with
  | some b, some top => ∀ p ∈ fuelParts d, BayP b top p
  | _, _ => True

theorem F_9_1_1_a.decides (d : Design) : Decides (F_9_1_1_a.decide d) (F_9_1_1_a.Spec d) := by
  show Decides (match bay? d, usiTop? d with
    | some b, some top => if (fuelParts d).isEmpty then .unknown
      else (Tri.ofBool ((fuelParts d).all (inBay b top))).onlyYes
    | _, _ => .unknown) _
  unfold F_9_1_1_a.Spec
  rcases bay? d with _ | b <;> rcases usiTop? d with _ | top
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · show Decides (if (fuelParts d).isEmpty then .unknown
      else (Tri.ofBool ((fuelParts d).all (inBay b top))).onlyYes) _
    split
    · exact Decides.unknown _
    · refine (Decides.ofBool ?_).onlyYes
      simp [List.all_eq_true, inBay, BayP]

def F_9_1_1_b.Spec (d : Design) : Prop :=
  match usiTop? d with
  | some top => ∀ p ∈ fuelOf d .tank, p.max.z ≤ top
  | none => True

theorem F_9_1_1_b.decides (d : Design) : Decides (F_9_1_1_b.decide d) (F_9_1_1_b.Spec d) := by
  show Decides (match usiTop? d with
    | some top => if (fuelOf d .tank).all (fun p => decide (p.max.z ≤ top)) then .yes else .unknown
    | none => .unknown) _
  unfold F_9_1_1_b.Spec
  rcases usiTop? d with _ | top
  · exact Decides.unknown _
  · show Decides (if (fuelOf d .tank).all (fun p => decide (p.max.z ≤ top)) then .yes else .unknown) _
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
