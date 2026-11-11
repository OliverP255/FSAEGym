import ChassisProofs.Real.Section

/-!
# Batch A proofs: tube sizes
-/

namespace Chassis

/-- F.3.2.1 for one member: steel meets the row's size, aluminium is permitted
by the row; non-structural members are exempt (F.3.3.2). -/
def RoleSizeOK (m : Member) : Prop :=
  match m.f321Row with
  | none => True
  | some row =>
    match m.material with
    | .steel =>
      match f321Size row with
      | some z => MeetsSize m.profile z
      | none => True
    | .aluminum => f321Aluminum row = true

theorem decides_roleSize (m : Member) : Decides (roleSizeTri m) (RoleSizeOK m) := by
  unfold roleSizeTri RoleSizeOK
  rcases h : m.f321Row with _ | row
  · exact ⟨fun _ => trivial, fun h => nomatch h⟩
  · dsimp only
    rcases hm : m.material
    · dsimp only
      rcases hz : f321Size row with _ | z
      · exact ⟨fun _ => trivial, fun h => nomatch h⟩
      · exact decides_meetsSize m.profile z
    · exact Decides.ofBool Iff.rfl

def RoleSizeSpec (roles : List Role) (d : Design) : Prop :=
  ∀ m ∈ d.withRoles roles, RoleSizeOK m

theorem decides_roleSizeCheck (id statement : String) (roles : List Role) (d : Design) :
    Decides ((roleSizeCheck id statement roles).decide d) (RoleSizeSpec roles d) :=
  Decides.all (fun m _ => decides_roleSize m)

def F_3_2_1.Spec (d : Design) : Prop := ∀ m ∈ d.members, RoleSizeOK m

theorem F_3_2_1.decides (d : Design) : Decides (F_3_2_1.decide d) (F_3_2_1.Spec d) :=
  Decides.all (fun m _ => decides_roleSize m)

/-- Steel and meeting size `z`. -/
def SteelSize (z : Size) (m : Member) : Prop := m.material = .steel ∧ MeetsSize m.profile z

theorem decides_steelSize (z : Size) (m : Member) : Decides (steelSizeTri z m) (SteelSize z m) :=
  (Decides.ofBool (by simp)).and (decides_meetsSize m.profile z)

def F_5_8_1.Spec (d : Design) : Prop :=
  (d.withRole .mainHoop).length = 1 ∧ ∀ m ∈ d.withRole .mainHoop, SteelSize .A m

theorem F_5_8_1.decides (d : Design) : Decides (F_5_8_1.decide d) (F_5_8_1.Spec d) :=
  (Decides.ofBool (by simp)).and (Decides.all (fun m _ => decides_steelSize .A m))

def F_5_10_1_b.Spec (d : Design) : Prop := ∀ m ∈ d.withRole .headRestraintProtection, SteelSize .B m

theorem F_5_10_1_b.decides (d : Design) : Decides (F_5_10_1_b.decide d) (F_5_10_1_b.Spec d) :=
  Decides.all (fun m _ => decides_steelSize .B m)

def F_6_5_1_a.Spec (d : Design) : Prop := ∀ m ∈ d.withRole .shoulderHarnessBar, SteelSize .A m

theorem F_6_5_1_a.decides (d : Design) : Decides (F_6_5_1_a.decide d) (F_6_5_1_a.Spec d) :=
  Decides.all (fun m _ => decides_steelSize .A m)

/-- F.3.5.3.a (non-welded reading). -/
def F_3_5_3_a.Spec (d : Design) : Prop :=
  ∀ m ∈ d.members, m.material = .aluminum → m.role ≠ .nonStructural → 2 ≤ m.profile.wall

theorem F_3_5_3_a.decides (d : Design) : Decides (F_3_5_3_a.decide d) (F_3_5_3_a.Spec d) := by
  refine Decides.all (fun m _ => Decides.ofBool ?_)
  cases hm : m.material <;> cases hr : m.role <;> simp [hm, hr]

end Chassis
