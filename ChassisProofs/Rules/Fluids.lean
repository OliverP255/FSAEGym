import ChassisProofs.Rules.Shutdown

/-!
# Drain holes (T.5.5.4) and catch cans (T.5.6): statements and proofs
-/

namespace Chassis

/-! ## T.5.5.4 -/

def HoleDiaP (h : NamedPoint) : Prop := ∃ r, h.diameterMm = some r ∧ 25 ≤ r

/-- The two holes' plan circles do not overlap. -/
def ApartP (a b : NamedPoint) : Prop :=
  ((a.diameterMm.getD 0 + b.diameterMm.getD 0) / 2) * ((a.diameterMm.getD 0 + b.diameterMm.getD 0) / 2) ≤
    (a.at_.x - b.at_.x) ^ 2 + (a.at_.y - b.at_.y) ^ 2

def SetP (p : NamedPoint × NamedPoint) : Prop := (HoleDiaP p.1 ∧ HoleDiaP p.2) ∧ ApartP p.1 p.2

/-- `p` lies within the plan extent of the chassis's nodes. -/
def InNodePlanP (d : Design) (p : Vec3) : Prop :=
  ((∃ n ∈ chassisNodes d, n.x ≤ p.x) ∧ (∃ n ∈ chassisNodes d, p.x ≤ n.x)) ∧
    ((∃ n ∈ chassisNodes d, n.y ≤ p.y) ∧ (∃ n ∈ chassisNodes d, p.y ≤ n.y))

/-- (a) At most `onTol` above the lowest point of the chassis's tube surfaces, within its plan extent. -/
def AtLowestP (d : Design) (h : NamedPoint) : Prop :=
  (((h.at_.z - onTol : ℚ)) : ℝ) ≤ bottomR d d.members ∧ InNodePlanP d h.at_

/-- (b) Behind the seat and ahead of every liquid source with some point behind it (one seat, some source). -/
def BehindDriverP (d : Design) (h : NamedPoint) : Prop :=
  ∃ rear, seatRear? d = some rear ∧ sourcesBehind d rear ≠ [] ∧
    h.at_.x + h.diameterMm.getD 0 / 2 ≤ rear ∧ ∀ s ∈ sourcesBehind d rear, s.max.x ≤ h.at_.x - h.diameterMm.getD 0 / 2

def T_5_5_4.Spec (d : Design) : Prop :=
  (∃ p ∈ listPairs (drainHoles d), SetP p ∧ AtLowestP d p.1 ∧ AtLowestP d p.2) ∧
    ∃ p ∈ listPairs (drainHoles d), SetP p ∧ BehindDriverP d p.1 ∧ BehindDriverP d p.2

theorem holeDia_decides (h : NamedPoint) : Decides (holeDia h) (HoleDiaP h) := by
  unfold holeDia HoleDiaP
  rcases h.diameterMm with _ | r
  · exact Decides.unknown _
  · exact (Decides.ofDecide (25 ≤ r)).congr ⟨fun h => ⟨r, rfl, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩

theorem set_decides (p : NamedPoint × NamedPoint) : Decides (setTri p) (SetP p) :=
  Decides.and (Decides.and (holeDia_decides _) (holeDia_decides _))
    (Decides.ofBool (by simp [holesApart, ApartP]))

theorem inNodePlan_iff (d : Design) (p : Vec3) : inNodePlan d p = true ↔ InNodePlanP d p := by
  simp [inNodePlan, InNodePlanP, List.any_eq_true, and_assoc]

theorem atLowest_decides (d : Design) (h : NamedPoint) : Decides (atLowestTri d h) (AtLowestP d h) :=
  Decides.and (Interval.decides_ge (holds_bottomI d d.members) _) (Decides.ofBool (inNodePlan_iff d _))

theorem behindDriver_decides (d : Design) (h : NamedPoint) : Decides (behindDriverTri d h) (BehindDriverP d h) := by
  unfold behindDriverTri BehindDriverP
  rcases hs : seatRear? d with _ | rear
  · exact Decides.unknown _
  · dsimp only
    split
    · exact Decides.unknown _
    · rename_i hne
      have hne' : sourcesBehind d rear ≠ [] := by simpa using hne
      apply Decides.ofBool
      simp only [betweenOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨rear, rfl, hne', h1, h2⟩
      · rintro ⟨r, hr, _, h1, h2⟩; cases hr; exact ⟨h1, h2⟩

theorem T_5_5_4.decides (d : Design) : Decides (T_5_5_4.decide d) (T_5_5_4.Spec d) :=
  Decides.and
    (Decides.any fun p _ => Decides.and (set_decides p) (Decides.and (atLowest_decides d _) (atLowest_decides d _)))
    (Decides.any fun p _ => Decides.and (set_decides p) (Decides.and (behindDriver_decides d _) (behindDriver_decides d _)))

/-! ## T.5.6.1 -/

/-- The interiors of two boxes overlap. -/
def OverlapP (a b : Part) : Prop :=
  a.min.x < b.max.x ∧ b.min.x < a.max.x ∧ a.min.y < b.max.y ∧ b.min.y < a.max.y ∧ a.min.z < b.max.z ∧ b.min.z < a.max.z

def T_5_6_1.Spec (d : Design) : Prop :=
  ((hasRole d .coolant = true → cansFor d [.coolant] ≠ []) ∧ (hasRole d .engine = true → cansFor d [.engineOil] ≠ [])) ∧
    ∀ p ∈ listPairs (cans d), ¬ OverlapP p.1 p.2

theorem T_5_6_1.decides (d : Design) : Decides (T_5_6_1.decide d) (T_5_6_1.Spec d) := by
  apply Decides.ofBool
  simp only [separateOK, overlapIn, OverlapP, T_5_6_1.Spec, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨fun hc => ?_, fun he => ?_⟩, h3⟩
    · rcases h1 with h | h
      · rw [h] at hc; exact absurd hc (by simp)
      · exact h
    · rcases h2 with h | h
      · rw [h] at he; exact absurd he (by simp)
      · exact h
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, h3⟩
    · cases hc : hasRole d .coolant
      · exact Or.inl rfl
      · exact Or.inr (h1 hc)
    · cases he : hasRole d .engine
      · exact Or.inl rfl
      · exact Or.inr (h2 he)

/-! ## T.5.6.2.b -/

/-- Rearward of every firewall part and below the template's shoulder point. -/
def PlaceP (d : Design) (p : Part) : Prop :=
  ∃ t, d.driverTemplate = some t ∧ firewalls d ≠ [] ∧ (∀ f ∈ firewalls d, p.max.x ≤ f.min.x) ∧ p.max.z < t.shoulder.z

theorem place_decides (d : Design) (p : Part) : Decides (placeTri d p) (PlaceP d p) := by
  unfold placeTri PlaceP
  rcases ht : d.driverTemplate with _ | t
  · exact Decides.unknown _
  · dsimp only
    split
    · exact Decides.unknown _
    · rename_i hne
      have hne' : firewalls d ≠ [] := by simpa using hne
      apply Decides.ofBool
      simp only [placeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨t, rfl, hne', h1, h2⟩
      · rintro ⟨t', ht', _, h1, h2⟩; cases ht'; exact ⟨h1, h2⟩

def T_5_6_2_b.Spec (d : Design) : Prop := ∀ p ∈ cans d, PlaceP d p

theorem T_5_6_2_b.decides (d : Design) : Decides (T_5_6_2_b.decide d) (T_5_6_2_b.Spec d) :=
  Decides.all fun p _ => place_decides d p

/-! ## T.5.6.3, T.5.6.4 -/

/-- Declared capacity at least `m` litres and 10% of the system's fluid, and within the box. -/
def CapP (m : ℚ) (p : Part) : Prop :=
  ∃ c f, p.capacityL = some c ∧ p.systemFluidL = some f ∧ m ≤ c ∧ f / 10 ≤ c ∧ c * 1000000 ≤ boxVolume p

theorem cap_decides (m : ℚ) (p : Part) : Decides (capTri m p) (CapP m p) := by
  unfold capTri CapP
  rcases hc : p.capacityL with _ | c <;> rcases hf : p.systemFluidL with _ | f
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.ofBool (by simp)

def T_5_6_3.Spec (d : Design) : Prop := ∀ p ∈ cansFor d [.coolant, .engineOil], CapP (9 / 10) p
def T_5_6_4.Spec (d : Design) : Prop := ∀ p ∈ cansFor d [.differential, .gearbox], CapP (1 / 2) p

theorem T_5_6_3.decides (d : Design) : Decides (T_5_6_3.decide d) (T_5_6_3.Spec d) :=
  Decides.all fun p _ => cap_decides _ p
theorem T_5_6_4.decides (d : Design) : Decides (T_5_6_4.decide d) (T_5_6_4.Spec d) :=
  Decides.all fun p _ => cap_decides _ p

/-! ## T.5.6.5 -/

/-- A vent hose of inner diameter at least 3 mm ending at or below every node of the chassis. -/
def VentP (d : Design) (p : Part) : Prop :=
  ∃ r z, p.ventHoseInnerDiameterMm = some r ∧ p.ventHoseOutletZ = some z ∧ chassisNodes d ≠ [] ∧ 3 ≤ r ∧
    ∀ n ∈ chassisNodes d, z ≤ n.z

theorem vent_decides (d : Design) (p : Part) : Decides (ventTri d p) (VentP d p) := by
  unfold ventTri VentP
  rcases hr : p.ventHoseInnerDiameterMm with _ | r <;> rcases hz : p.ventHoseOutletZ with _ | z
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact Decides.unknown _
  · dsimp only
    split
    · exact Decides.unknown _
    · rename_i hne
      have hne' : chassisNodes d ≠ [] := by simpa using hne
      apply Decides.ofBool
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨r, z, rfl, rfl, hne', h1, h2⟩
      · rintro ⟨r', z', hr', hz', _, h1, h2⟩; cases hr'; cases hz'; exact ⟨h1, h2⟩

def T_5_6_5.Spec (d : Design) : Prop := ∀ p ∈ cansFor d [.coolant], VentP d p

theorem T_5_6_5.decides (d : Design) : Decides (T_5_6_5.decide d) (T_5_6_5.Spec d) :=
  Decides.all fun p _ => vent_decides d p

/-! ## Evidence -/

def T_5_5_1.Spec (_ : Design) : Prop := True
def T_5_5_2.Spec (_ : Design) : Prop := True
def T_5_5_3.Spec (_ : Design) : Prop := True
def T_5_5_5.Spec (_ : Design) : Prop := True
def T_5_6_2_a.Spec (_ : Design) : Prop := True
def T_5_6_2_c.Spec (_ : Design) : Prop := True
theorem T_5_5_1.decides (d : Design) : Decides (T_5_5_1.decide d) (T_5_5_1.Spec d) := Decides.unknown _
theorem T_5_5_2.decides (d : Design) : Decides (T_5_5_2.decide d) (T_5_5_2.Spec d) := Decides.unknown _
theorem T_5_5_3.decides (d : Design) : Decides (T_5_5_3.decide d) (T_5_5_3.Spec d) := Decides.unknown _
theorem T_5_5_5.decides (d : Design) : Decides (T_5_5_5.decide d) (T_5_5_5.Spec d) := Decides.unknown _
theorem T_5_6_2_a.decides (d : Design) : Decides (T_5_6_2_a.decide d) (T_5_6_2_a.Spec d) := Decides.unknown _
theorem T_5_6_2_c.decides (d : Design) : Decides (T_5_6_2_c.decide d) (T_5_6_2_c.Spec d) := Decides.unknown _

end Chassis
