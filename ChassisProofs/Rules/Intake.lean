import ChassisProofs.Rules.Steering

/-! # IC.2.4.1–3 intake restrictor and IC.3.1.1 throttle: statements and proofs -/

namespace Chassis

/-- `a` is strictly upstream of `b` by the declared flow orders. -/
def Upstream (a b : Part) : Prop := ∃ x y, a.flowOrder = some x ∧ b.flowOrder = some y ∧ x < y

theorem upstream_iff (a b : Part) : upstream a b = true ↔ Upstream a b := by
  unfold upstream Upstream
  rcases a.flowOrder with _ | x <;> rcases b.flowOrder with _ | y <;> simp

theorem allBefore_iff (as bs : List Part) : allBefore as bs = true ↔ ∀ a ∈ as, ∀ b ∈ bs, Upstream a b := by
  simp [allBefore, List.all_eq_true, upstream_iff]

/-! ## IC.2.4.1 -/

/-- Exactly one restrictor is declared. -/
def IC_2_4_1.Spec (d : Design) : Prop := (intakeOf d .restrictor).length = 1

theorem IC_2_4_1.decides (d : Design) : Decides (IC_2_4_1.decide d) (IC_2_4_1.Spec d) := by
  show Decides (if !intakeDeclared d then .unknown
    else if (intakeOf d .restrictor).length = 1 then .unknown else .no) _
  split_ifs with h1 h2
  · exact Decides.unknown _
  · exact Decides.unknown _
  · exact ⟨fun h => (nomatch h), fun _ h => h2 h⟩

/-! ## IC.2.4.2 -/

/-- There is a restrictor and a throttle body or carburetor, and by the declared flow order: with no
compressor, every throttle is upstream of every restrictor; with one, every restrictor is upstream
of every compressor and every compressor of every throttle. -/
def IC_2_4_2.Spec (d : Design) : Prop :=
  intakeOf d .restrictor ≠ [] ∧ throttles d ≠ [] ∧
  (boosted d = true → (∀ r ∈ intakeOf d .restrictor, ∀ c ∈ intakeOf d .compressor, Upstream r c) ∧
    (∀ c ∈ intakeOf d .compressor, ∀ t ∈ throttles d, Upstream c t)) ∧
  (boosted d = false → ∀ t ∈ throttles d, ∀ r ∈ intakeOf d .restrictor, Upstream t r)

theorem sequenceOK_iff (d : Design) :
    sequenceOK d = true ↔
      (boosted d = true → (∀ r ∈ intakeOf d .restrictor, ∀ c ∈ intakeOf d .compressor, Upstream r c) ∧
        (∀ c ∈ intakeOf d .compressor, ∀ t ∈ throttles d, Upstream c t)) ∧
      (boosted d = false → ∀ t ∈ throttles d, ∀ r ∈ intakeOf d .restrictor, Upstream t r) := by
  unfold sequenceOK
  cases hb : boosted d <;> simp [allBefore_iff]

theorem IC_2_4_2.decides (d : Design) : Decides (IC_2_4_2.decide d) (IC_2_4_2.Spec d) := by
  show Decides (if (intakeOf d .restrictor).isEmpty || (throttles d).isEmpty ||
      !(sequenceParts d).all (·.flowOrder.isSome) then .unknown else Tri.ofBool (sequenceOK d)) _
  split_ifs with h
  · exact Decides.unknown _
  · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, List.isEmpty_iff] at h
    obtain ⟨⟨hr, ht⟩, _⟩ := h
    refine Decides.ofBool ?_
    rw [sequenceOK_iff]
    exact ⟨fun h => ⟨hr, ht, h⟩, fun h => h.2.2⟩

/-! ## IC.2.4.3 -/

/-- Every declared restrictor has a diameter at most the limit for its declared fuel (19.0 mm when
no fuel is declared), and there is one. -/
def IC_2_4_3.Spec (d : Design) : Prop :=
  intakeOf d .restrictor ≠ [] ∧
  ∀ r ∈ intakeOf d .restrictor, ∃ dia, r.innerDiameterMm = some dia ∧ dia ≤ restrictorLimit r.fuel

theorem restrictorTri_decides (p : Part) :
    Decides (restrictorTri p) (∃ dia, p.innerDiameterMm = some dia ∧ dia ≤ restrictorLimit p.fuel) := by
  unfold restrictorTri
  rcases hp : p.innerDiameterMm with _ | dia
  · exact Decides.unknown _
  · dsimp only
    split_ifs with h1 h2
    · exact ⟨fun _ => ⟨dia, rfl, h1⟩, fun h => (nomatch h)⟩
    · exact ⟨fun h => (nomatch h), fun _ ⟨x, hx, hle⟩ => h1 (by cases hx; exact hle)⟩
    · exact Decides.unknown _

theorem IC_2_4_3.decides (d : Design) : Decides (IC_2_4_3.decide d) (IC_2_4_3.Spec d) := by
  show Decides (if (intakeOf d .restrictor).isEmpty then .unknown
    else Tri.all (intakeOf d .restrictor) restrictorTri) _
  split_ifs with h
  · exact Decides.unknown _
  · have hne : intakeOf d .restrictor ≠ [] := by simpa [List.isEmpty_iff] using h
    exact (Decides.all fun p _ => restrictorTri_decides p).congr ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩

/-! ## IC.3.1.1 -/

/-- A throttle body or carburetor is declared, and with a compressor no carburetor is. -/
def IC_3_1_1.Spec (d : Design) : Prop :=
  throttles d ≠ [] ∧ (boosted d = true → intakeOf d .carburetor = [])

theorem IC_3_1_1.decides (d : Design) : Decides (IC_3_1_1.decide d) (IC_3_1_1.Spec d) := by
  show Decides (if !intakeDeclared d then .unknown else Tri.ofBool (throttleOK d)) _
  split_ifs
  · exact Decides.unknown _
  · refine Decides.ofBool ?_
    unfold throttleOK IC_3_1_1.Spec
    cases boosted d <;> simp [List.isEmpty_iff]

end Chassis
