import Fsae.Rules.BrakeSystem
import FsaeProofs.Rules.Fasteners

/-!
# Brake specification: statements and proofs

As for fasteners, the conditions are defined once in `Fsae/Rules/BrakeSystem.lean` and decided exactly.
`lockLoad_sum` checks the load transfer: the wheel loads add up to the car's weight.
-/

namespace Fsae

/-- A brakes section is given and `P` holds of it. -/
def OnBrakes (P : Design → BrakeSpec → Prop) (d : Design) : Prop := ∃ b, (sys d).brakes = some b ∧ P d b

theorem brake_decides {id stmt what : String} {P Q : Design → BrakeSpec → Prop} [∀ d b, Decidable (P d b)]
    [∀ d b, Decidable (Q d b)] {f : Design → BrakeSpec → String} (d : Design) :
    Decides ((brakeEntry id stmt what P Q f).decide d) (OnBrakes P d) := by
  show Decides (match (sys d).brakes with
    | some b => propTri (P d b) (Q d b)
    | none => .unknown) _
  unfold OnBrakes
  rcases (sys d).brakes with _ | b
  · exact Decides.unknown _
  · exact propTri_decides.congr ⟨fun h => ⟨b, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩

def L_T_3_1_1.Spec : Design → Prop := OnBrakes fun _ b => b.circuits ≠ []
theorem L_T_3_1_1.decides (d : Design) : Decides (L_T_3_1_1.decide d) (L_T_3_1_1.Spec d) := brake_decides d
def L_T_3_1_2_a.Spec : Design → Prop := OnBrakes fun _ b => ActsOnAll b
theorem L_T_3_1_2_a.decides (d : Design) : Decides (L_T_3_1_2_a.decide d) (L_T_3_1_2_a.Spec d) := brake_decides d
def L_T_3_1_2_b.Spec : Design → Prop := OnBrakes fun _ b => b.operatedBy = .singlePedal
theorem L_T_3_1_2_b.decides (d : Design) : Decides (L_T_3_1_2_b.decide d) (L_T_3_1_2_b.Spec d) := brake_decides d

/-- The four wheel loads add up to the weight, whatever the friction and height. -/
theorem lockLoad_sum (b : BrakeSpec) :
    lockLoad b .FL + lockLoad b .FR + lockLoad b .RL + lockLoad b .RR = b.massKg * (981 / 100) := by
  simp only [lockLoad, reduceCtorEq, or_false, or_true, if_true, if_false]
  ring

/-- Locking, for brake data that agree with the layout; with data that disagree nothing is claimed. -/
def L_T_3_1_2_c.Spec : Design → Prop := OnBrakes fun d b => AgreesWithLayout d b ∧ Locks b
theorem L_T_3_1_2_c.decides (d : Design) : Decides (L_T_3_1_2_c.decide d) (L_T_3_1_2_c.Spec d) := brake_decides d

def L_T_3_1_3.Spec : Design → Prop :=
  OnBrakes fun d b => Independent b ∧ ∀ c ∈ b.circuits, inLayout d .brakeMasterCylinder c.masterCylinder
theorem L_T_3_1_3.decides (d : Design) : Decides (L_T_3_1_3.decide d) (L_T_3_1_3.Spec d) := brake_decides d
def L_T_3_1_4.Spec : Design → Prop :=
  OnBrakes fun d b => OwnReservoirs b ∧ ∀ c ∈ b.circuits, inLayout d .brakeReservoir c.reservoir
theorem L_T_3_1_4.decides (d : Design) : Decides (L_T_3_1_4.decide d) (L_T_3_1_4.Spec d) := brake_decides d

/-- Brake by wire is not declared (or no brakes section is given). -/
def L_T_3_1_6.Spec (d : Design) : Prop := ∀ b, (sys d).brakes = some b → b.byWire ≠ some true
theorem L_T_3_1_6.decides (d : Design) : Decides (L_T_3_1_6.decide d) (L_T_3_1_6.Spec d) := by
  show Decides (match (sys d).brakes with
    | some b => propTri False (b.byWire = some true)
    | none => .unknown) _
  unfold L_T_3_1_6.Spec
  rcases (sys d).brakes with _ | b
  · exact Decides.unknown _
  · dsimp only
    unfold propTri
    rw [if_neg not_false]
    split
    · rename_i h
      exact ⟨(fun e => nomatch e), fun _ hn => hn b rfl h⟩
    · exact Decides.unknown _

def L_T_3_2_1.Spec : Design → Prop := OnBrakes fun _ b => PedalMade b.pedal
theorem L_T_3_2_1.decides (d : Design) : Decides (L_T_3_2_1.decide d) (L_T_3_2_1.Spec d) := brake_decides d
def L_T_3_2_2.Spec : Design → Prop := OnBrakes fun _ b => Holds2000 b
theorem L_T_3_2_2.decides (d : Design) : Decides (L_T_3_2_2.decide d) (L_T_3_2_2.Spec d) := brake_decides d
def L_T_3_2_3.Spec (_ : Design) : Prop := True
theorem L_T_3_2_3.decides (d : Design) : Decides (L_T_3_2_3.decide d) (L_T_3_2_3.Spec d) := Decides.unknown _
def L_T_3_3_1.Spec (_ : Design) : Prop := True
theorem L_T_3_3_1.decides (d : Design) : Decides (L_T_3_3_1.decide d) (L_T_3_3_1.Spec d) := Decides.unknown _
def L_T_3_4_1.Spec (_ : Design) : Prop := True
theorem L_T_3_4_1.decides (d : Design) : Decides (L_T_3_4_1.decide d) (L_T_3_4_1.Spec d) := Decides.unknown _

/-- A Brake Light is given and `P` holds of it. -/
def OnLight (P : BrakeLight → Prop) (d : Design) : Prop := ∃ l, (sys d).brakes.bind (·.light) = some l ∧ P l

theorem light_decides {id stmt : String} {P Q : BrakeLight → Prop} [DecidablePred P] [DecidablePred Q] (d : Design) :
    Decides ((lightEntry id stmt P Q).decide d) (OnLight P d) := by
  show Decides (match (sys d).brakes.bind (·.light) with
    | some l => propTri (P l) (Q l)
    | none => .unknown) _
  unfold OnLight
  rcases (sys d).brakes.bind (·.light) with _ | l
  · exact Decides.unknown _
  · exact propTri_decides.congr ⟨fun h => ⟨l, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩

def L_T_3_4_2_a.Spec : Design → Prop := OnLight LightRed
theorem L_T_3_4_2_a.decides (d : Design) : Decides (L_T_3_4_2_a.decide d) (L_T_3_4_2_a.Spec d) := light_decides d
def L_T_3_4_2_b.Spec : Design → Prop := OnLight LightBig
theorem L_T_3_4_2_b.decides (d : Design) : Decides (L_T_3_4_2_b.decide d) (L_T_3_4_2_b.Spec d) := light_decides d
def L_T_3_4_3.Spec : Design → Prop := OnLight LedsClose
theorem L_T_3_4_3.decides (d : Design) : Decides (L_T_3_4_3.decide d) (L_T_3_4_3.Spec d) := light_decides d
def L_T_3_4_4.Spec : Design → Prop := OnLight LineLong
theorem L_T_3_4_4.decides (d : Design) : Decides (L_T_3_4_4.decide d) (L_T_3_4_4.Spec d) := light_decides d

end Fsae
