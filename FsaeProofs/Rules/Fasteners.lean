import Fsae.Rules.Fasteners
import FsaeProofs.Rules.Lines

/-!
# Fasteners, brackets and joints: statements and proofs

The conditions (`GradeOk`, `TabHolds`, ...) are the propositions the checks decide, defined once in
`Fsae/Rules/Fasteners.lean`; `propTri_decides` says a yes means the condition and a no its negation.
-/

namespace Fsae

theorem propTri_decides {P Q : Prop} [Decidable P] [Decidable Q] : Decides (propTri P Q) P := by
  unfold propTri
  by_cases h : P
  · rw [if_pos h]; exact ⟨fun _ => h, fun e => nomatch e⟩
  · rw [if_neg h]
    split
    · exact ⟨(fun e => nomatch e), fun _ => h⟩
    · exact Decides.unknown _

theorem onRows_decides {α : Type} {rows : List α} {f : α → Tri} {P : α → Prop} (h : ∀ x ∈ rows, Decides (f x) (P x)) :
    Decides (onRows rows f) (rows ≠ [] ∧ ∀ x ∈ rows, P x) := by
  unfold onRows
  split
  · exact Decides.unknown _
  · rename_i he
    have hne : rows ≠ [] := by simpa using he
    exact (Decides.all h).congr ⟨fun p => ⟨hne, p⟩, fun p => p.2⟩

/-- Some fastener is listed and `P` holds of each. -/
def EveryFastener (P : Fastener → Prop) (d : Design) : Prop := (sys d).fasteners ≠ [] ∧ ∀ f ∈ (sys d).fasteners, P f

theorem allFasteners_decides {id stmt : String} {P Q : Fastener → Prop} [DecidablePred P] [DecidablePred Q] (d : Design) :
    Decides ((allFasteners id stmt P Q).decide d) (EveryFastener P d) := onRows_decides fun _ _ => propTri_decides

def L_T_8_2_1.Spec : Design → Prop := EveryFastener GradeOk
theorem L_T_8_2_1.decides (d : Design) : Decides (L_T_8_2_1.decide d) (L_T_8_2_1.Spec d) := allFasteners_decides d
def L_T_8_2_2.Spec : Design → Prop := EveryFastener HeadOk
theorem L_T_8_2_2.decides (d : Design) : Decides (L_T_8_2_2.decide d) (L_T_8_2_2.Spec d) := allFasteners_decides d
def L_T_8_2_3.Spec : Design → Prop := EveryFastener NotCountersunk
theorem L_T_8_2_3.decides (d : Design) : Decides (L_T_8_2_3.decide d) (L_T_8_2_3.Spec d) := allFasteners_decides d
def L_T_8_2_4.Spec : Design → Prop := EveryFastener LockOk
theorem L_T_8_2_4.decides (d : Design) : Decides (L_T_8_2_4.decide d) (L_T_8_2_4.Spec d) := allFasteners_decides d
def L_T_8_2_5.Spec : Design → Prop := EveryFastener ThreadsOk
theorem L_T_8_2_5.decides (d : Design) : Decides (L_T_8_2_5.decide d) (L_T_8_2_5.Spec d) := allFasteners_decides d

/-- No listed fastener's locking is declared not visible. -/
def L_T_8_3_1.Spec (d : Design) : Prop := ∀ f ∈ (sys d).fasteners, f.lockingVisible ≠ some false
theorem L_T_8_3_1.decides (d : Design) : Decides (L_T_8_3_1.decide d) (L_T_8_3_1.Spec d) := by
  show Decides (onRows (sys d).fasteners fun f => propTri False (f.lockingVisible = some false)) _
  unfold onRows
  split
  · exact Decides.unknown _
  · refine Decides.all fun f _ => ?_
    unfold propTri
    rw [if_neg not_false]
    split
    · rename_i h
      exact ⟨(fun e => nomatch e), fun _ hn => hn h⟩
    · exact Decides.unknown _
def L_T_8_3_3.Spec (_ : Design) : Prop := True
theorem L_T_8_3_3.decides (d : Design) : Decides (L_T_8_3_3.decide d) (L_T_8_3_3.Spec d) := Decides.unknown _

/-- Some fastener of these uses is listed; each is critical grade and at least `lim` mm in diameter. -/
def CriticalP (us : List PartUse) (lim : ℚ) (d : Design) : Prop :=
  fastenersFor d us ≠ [] ∧ ∀ f ∈ fastenersFor d us, CriticalOk f ∧ lim ≤ f.diameterMm

theorem critical_decides {id stmt what : String} {us : List PartUse} {lim : ℚ} (d : Design) :
    Decides ((criticalEntry id stmt what us lim).decide d) (CriticalP us lim d) := onRows_decides fun _ _ => propTri_decides

def L_V_3_1_4.Spec : Design → Prop := CriticalP [.suspension] 0
theorem L_V_3_1_4.decides (d : Design) : Decides (L_V_3_1_4.decide d) (L_V_3_1_4.Spec d) := critical_decides d
def L_V_3_2_8.Spec : Design → Prop := CriticalP [.steering] 0
theorem L_V_3_2_8.decides (d : Design) : Decides (L_V_3_2_8.decide d) (L_V_3_2_8.Spec d) := critical_decides d
def L_T_3_1_10.Spec : Design → Prop := CriticalP [.brake, .brakePedal] 0
theorem L_T_3_1_10.decides (d : Design) : Decides (L_T_3_1_10.decide d) (L_T_3_1_10.Spec d) := critical_decides d
def L_IC_6_1_2_d.Spec : Design → Prop := CriticalP [.fuelRail] 0
theorem L_IC_6_1_2_d.decides (d : Design) : Decides (L_IC_6_1_2_d.decide d) (L_IC_6_1_2_d.Spec d) := critical_decides d
def S_T_5_2_9.Spec : Design → Prop := CriticalP [.scatterShield] 6
theorem S_T_5_2_9.decides (d : Design) : Decides (S_T_5_2_9.decide d) (S_T_5_2_9.Spec d) := critical_decides d

/-- With no bolt listed the belt wraps; otherwise each bolt is critical and wide enough. -/
def BeltBoltP (att : Systems → Option BeltAttachment) (u : PartUse) (lim : ℚ) (d : Design) : Prop :=
  (fastenersFor d [u] = [] → Wraps (att (sys d))) ∧ ∀ f ∈ fastenersFor d [u], CriticalOk f ∧ DiameterOk lim f

theorem belt_decides {id belt ls : String} {att : Systems → Option BeltAttachment} {u : PartUse} {lim : ℚ} (d : Design) :
    Decides ((beltEntry id belt ls att u lim).decide d) (BeltBoltP att u lim d) := by
  show Decides (beltBoltTri (att (sys d)) (fastenersFor d [u]) lim) _
  unfold beltBoltTri BeltBoltP
  split
  · rename_i he
    have he : fastenersFor d [u] = [] := by simpa using he
    split
    · rename_i hw
      exact ⟨fun _ => ⟨fun _ => hw, by simp [he]⟩, fun e => nomatch e⟩
    · exact Decides.unknown _
  · rename_i he
    have he : fastenersFor d [u] ≠ [] := by simpa using he
    exact (Decides.all fun f _ => propTri_decides).congr ⟨fun h => ⟨fun e => absurd e he, h⟩, fun h => h.2⟩

def L_T_2_5_8.Spec : Design → Prop := BeltBoltP (·.lapAttachment) .lapBelt (381 / 40)
theorem L_T_2_5_8.decides (d : Design) : Decides (L_T_2_5_8.decide d) (L_T_2_5_8.Spec d) := belt_decides d
def L_T_2_6_4.Spec : Design → Prop := BeltBoltP (·.shoulderAttachment) .shoulderBelt (381 / 40)
theorem L_T_2_6_4.decides (d : Design) : Decides (L_T_2_6_4.decide d) (L_T_2_6_4.Spec d) := belt_decides d
def L_T_2_7_5.Spec : Design → Prop := BeltBoltP (·.antiSubmarineAttachment) .antiSubmarineBelt (127 / 16)
theorem L_T_2_7_5.decides (d : Design) : Decides (L_T_2_7_5.decide d) (L_T_2_7_5.Spec d) := belt_decides d

/-- With no harness bracket listed every belt wraps; otherwise `P` holds of each. -/
def BracketsP (P : Bracket → Prop) (d : Design) : Prop :=
  (beltBrackets d = [] → AllWrap (sys d)) ∧ ∀ b ∈ beltBrackets d, P b

theorem brackets_decides {P Q : Bracket → Prop} [DecidablePred P] [DecidablePred Q] (d : Design) :
    Decides (bracketsTri d P Q) (BracketsP P d) := by
  unfold bracketsTri BracketsP
  split
  · rename_i he
    have he : beltBrackets d = [] := by simpa using he
    split
    · rename_i hw
      exact ⟨fun _ => ⟨fun _ => hw, by simp [he]⟩, fun e => nomatch e⟩
    · exact Decides.unknown _
  · rename_i he
    have he : beltBrackets d ≠ [] := by simpa using he
    exact (Decides.all fun b _ => propTri_decides).congr ⟨fun h => ⟨fun e => absurd e he, h⟩, fun h => h.2⟩

def L_T_2_4_3_a.Spec : Design → Prop := BracketsP TabHolds
theorem L_T_2_4_3_a.decides (d : Design) : Decides (L_T_2_4_3_a.decide d) (L_T_2_4_3_a.Spec d) := brackets_decides d
def L_T_2_4_3_b.Spec : Design → Prop := BracketsP fun b => 8 / 5 ≤ b.thicknessMm
theorem L_T_2_4_3_b.decides (d : Design) : Decides (L_T_2_4_3_b.decide d) (L_T_2_4_3_b.Spec d) := brackets_decides d
def L_T_2_4_3_c.Spec (_ : Design) : Prop := True
theorem L_T_2_4_3_c.decides (d : Design) : Decides (L_T_2_4_3_c.decide d) (L_T_2_4_3_c.Spec d) := Decides.unknown _
def L_T_2_4_3_d.Spec (_ : Design) : Prop := True
theorem L_T_2_4_3_d.decides (d : Design) : Decides (L_T_2_4_3_d.decide d) (L_T_2_4_3_d.Spec d) := Decides.unknown _
def L_T_2_4_4_a.Spec (d : Design) : Prop :=
  BracketsP (fun b => b.attachment = .welded ∨ (b.attachment = .bolted ∧ TwoBolts b ∧ BracketBoltsOk d)) d
theorem L_T_2_4_4_a.decides (d : Design) : Decides (L_T_2_4_4_a.decide d) (L_T_2_4_4_a.Spec d) := brackets_decides d
def L_T_2_4_4_b.Spec : Design → Prop :=
  BracketsP fun b => b.attachment = .bolted ∨ (b.attachment = .welded ∧ b.widthMm ≤ b.baseMm)
theorem L_T_2_4_4_b.decides (d : Design) : Decides (L_T_2_4_4_b.decide d) (L_T_2_4_4_b.Spec d) := brackets_decides d
def L_T_2_4_4_c.Spec : Design → Prop := BracketsP fun b => b.shear = .double ∨ b.attachment = .bolted
theorem L_T_2_4_4_c.decides (d : Design) : Decides (L_T_2_4_4_c.decide d) (L_T_2_4_4_c.Spec d) := brackets_decides d

def L_F_5_4_1.Spec : Design → Prop := NoBoltedJoints
theorem L_F_5_4_1.decides (d : Design) : Decides (L_F_5_4_1.decide d) (L_F_5_4_1.Spec d) := by
  show Decides (if NoBoltedJoints d then .yes else .unknown) _
  split
  · rename_i h; exact ⟨fun _ => h, fun e => nomatch e⟩
  · exact Decides.unknown _

def L_F_5_4_2.Spec (d : Design) : Prop :=
  NoBoltedJoints d ∨ (fastenersFor d [.primaryStructure] ≠ [] ∧ ∀ f ∈ fastenersFor d [.primaryStructure], CriticalOk f)
theorem L_F_5_4_2.decides (d : Design) : Decides (L_F_5_4_2.decide d) (L_F_5_4_2.Spec d) := by
  show Decides (if NoBoltedJoints d then .yes
    else onRows (fastenersFor d [.primaryStructure]) fun f => propTri (CriticalOk f) (CriticalBad f)) _
  split
  · rename_i h; exact ⟨fun _ => Or.inl h, fun e => nomatch e⟩
  · rename_i h
    exact (onRows_decides fun _ _ => propTri_decides).congr ⟨Or.inr, fun e => e.resolve_left h⟩

def L_F_5_4_3.Spec (d : Design) : Prop := ∀ b ∈ structureBrackets d, EdgeRatioOk b
theorem L_F_5_4_3.decides (d : Design) : Decides (L_F_5_4_3.decide d) (L_F_5_4_3.Spec d) := by
  show Decides (if (sys d).brackets.isEmpty && !decide (NoBoltedJoints d) then .unknown
    else Tri.all (structureBrackets d) fun b => propTri (EdgeRatioOk b) (b.use = .primaryStructure ∧ ¬EdgeRatioOk b)) _
  split
  · exact Decides.unknown _
  · exact Decides.all fun b _ => propTri_decides

/-- Such links are listed with spherical joints, and each joint is in double shear or captured. -/
def JointsP (d : Design) (u : PartUse) : Prop :=
  sphericals (linksFor d u) ≠ [] ∧ ∀ e ∈ sphericals (linksFor d u), Captured e.2
def L_V_3_1_5.Spec (d : Design) : Prop := JointsP d .suspension ∧ JointsP d .steering
theorem L_V_3_1_5.decides (d : Design) : Decides (L_V_3_1_5.decide d) (L_V_3_1_5.Spec d) :=
  Decides.and (onRows_decides fun _ _ => propTri_decides) (onRows_decides fun _ _ => propTri_decides)

def L_T_8_4.Spec (d : Design) : Prop := rodEnds d ≠ [] ∧ ∀ e ∈ rodEnds d, e.2.jamNut = some true
theorem L_T_8_4.decides (d : Design) : Decides (L_T_8_4.decide d) (L_T_8_4.Spec d) :=
  onRows_decides fun _ _ => propTri_decides

end Fsae
