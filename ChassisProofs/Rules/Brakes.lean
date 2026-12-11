import ChassisProofs.Rules.Harness

/-! # T.3.1 brake system geometry: statements and proofs -/

namespace Chassis

/-- No brake part is lower than the lowest point of the structural tubes' surface. -/
def T_3_1_9.Spec (d : Design) : Prop :=
  structural d ≠ [] → ∀ p ∈ brakeParts d, bottomR d (structural d) ≤ (p.min.z : ℝ)

theorem T_3_1_9.decides (d : Design) : Decides (T_3_1_9.decide d) (T_3_1_9.Spec d) := by
  show Decides (if (structural d).isEmpty || (brakeParts d).isEmpty then .unknown
    else Tri.all (brakeParts d) fun p => Interval.leTri (bottomI d (structural d)) p.min.z) _
  unfold T_3_1_9.Spec
  split
  · exact Decides.unknown _
  · rename_i hE
    have hne : structural d ≠ [] := by intro h; apply hE; simp [h]
    exact (Decides.all fun p _ => Interval.decides_le (holds_bottomI d _) p.min.z).congr
      ⟨fun h _ => h, fun h => h hne⟩

def T_3_1_3.Spec (d : Design) : Prop :=
  HasCircuit d .brakeMasterCylinder .front ∧ HasCircuit d .brakeMasterCylinder .rear

theorem T_3_1_3.decides (d : Design) : Decides (T_3_1_3.decide d) (T_3_1_3.Spec d) := by
  show Decides (if (d.parts.filter (·.role == .brakeMasterCylinder)).isEmpty then .unknown
    else Tri.ofBool (decide (HasCircuit d .brakeMasterCylinder .front ∧ HasCircuit d .brakeMasterCylinder .rear))) _
  split
  · exact Decides.unknown _
  · exact Decides.ofBoolDecide

/-- Separate reservoirs for the front and rear circuits (an OEM-style reservoir is evidence,
so only passes are claimed). -/
def T_3_1_4.Spec (d : Design) : Prop :=
  HasCircuit d .brakeReservoir .front ∧ HasCircuit d .brakeReservoir .rear

theorem T_3_1_4.decides (d : Design) : Decides (T_3_1_4.decide d) (T_3_1_4.Spec d) := by
  show Decides (if (d.parts.filter (·.role == .brakeReservoir)).isEmpty then .unknown
    else (Tri.ofBool (decide (HasCircuit d .brakeReservoir .front ∧ HasCircuit d .brakeReservoir .rear))).softenNo true) _
  split
  · exact Decides.unknown _
  · exact Decides.softenNo Decides.ofBoolDecide true

end Chassis
