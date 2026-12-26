import Fsae.Rules.DriverSystems
import FsaeProofs.Rules.BrakeSystem

/-!
# Harness, cockpit, steering, suspension and wheels: statements and proofs

The conditions are defined once in `Fsae/Rules/DriverSystems.lean` and decided exactly. An entry that needs evidence
claims only that the data do not declare the opposite. `usableTravel_le` and `strut_load` check the two calculations.
-/

namespace Fsae

theorem sys_decides {id stmt what : String} {P Q : Design → Prop} [DecidablePred P] [DecidablePred Q] {f : Design → String}
    (d : Design) : Decides ((sysEntry id stmt what P Q f).decide d) (P d) := propTri_decides

theorem declared_decides {id stmt what : String} {Bad : Design → Prop} [DecidablePred Bad] (d : Design) :
    Decides ((declaredEntry id stmt what Bad).decide d) (¬Bad d) := by
  show Decides (propTri False (Bad d)) _
  unfold propTri
  rw [if_neg not_false]
  split
  · rename_i h
    exact ⟨(fun e => nomatch e), fun _ hn => hn h⟩
  · exact Decides.unknown _

/-- Usable travel is never more than the whole travel, nor more than bump plus sag. -/
theorem usableTravel_le (s : AxleSpring) (t : WheelTravel) (z : Rat) :
    usableTravel s t z ≤ t.bump - t.droop ∧ usableTravel s t z ≤ t.bump - z + sagMm s := by
  unfold usableTravel
  have h1 := min_le_left (sagMm s) (z - t.droop)
  have h2 := min_le_right (sagMm s) (z - t.droop)
  constructor <;> linarith

/-- With the padding's standoff `e` at most twice the strut spacing `s`, 300 N sideways and its couple `300 e / s` on one strut
add up to at most the 900 N it is checked for. -/
theorem strut_load {e s : Rat} (hs : 0 < s) (h : e / 2 ≤ s) : 300 + 300 * e / s ≤ 900 := by
  have : 300 * e / s ≤ 600 := by rw [div_le_iff₀ hs]; linarith
  linarith

def L_T_1_3_1.Spec (_ : Design) : Prop := True
theorem L_T_1_3_1.decides (d : Design) : Decides (L_T_1_3_1.decide d) (L_T_1_3_1.Spec d) := Decides.unknown _
def L_T_1_3_2.Spec (_ : Design) : Prop := True
theorem L_T_1_3_2.decides (d : Design) : Decides (L_T_1_3_2.decide d) (L_T_1_3_2.Spec d) := Decides.unknown _
def L_T_1_3_3.Spec (_ : Design) : Prop := True
theorem L_T_1_3_3.decides (d : Design) : Decides (L_T_1_3_3.decide d) (L_T_1_3_3.Spec d) := Decides.unknown _
def L_T_1_3_4.Spec (d : Design) : Prop := ¬((cockpitOf d).shieldsRemovable = some false)
theorem L_T_1_3_4.decides (d : Design) : Decides (L_T_1_3_4.decide d) (L_T_1_3_4.Spec d) := declared_decides d
def L_T_1_4_1.Spec (d : Design) : Prop := ¬((cockpitOf d).pedalReturns = some false ∨ (cockpitOf d).pedalStop = some false)
theorem L_T_1_4_1.decides (d : Design) : Decides (L_T_1_4_1.decide d) (L_T_1_4_1.Spec d) := declared_decides d
def L_T_1_4_2.Spec (d : Design) : Prop := ¬((cockpitOf d).mechanismCovered = some false)
theorem L_T_1_4_2.decides (d : Design) : Decides (L_T_1_4_2.decide d) (L_T_1_4_2.Spec d) := declared_decides d
def L_T_1_4_3.Spec (_ : Design) : Prop := True
theorem L_T_1_4_3.decides (d : Design) : Decides (L_T_1_4_3.decide d) (L_T_1_4_3.Spec d) := Decides.unknown _
def L_T_2_2_1.Spec : Design → Prop := fun d => PointsOk d ∧ (harnessOf d).standard ∈ [some .sfi16_1, some .sfi16_5, some .fia8853_2016]
theorem L_T_2_2_1.decides (d : Design) : Decides (L_T_2_2_1.decide d) (L_T_2_2_1.Spec d) := sys_decides d
def L_T_2_2_2.Spec (d : Design) : Prop := ¬((harnessOf d).labelled = some false)
theorem L_T_2_2_2.decides (d : Design) : Decides (L_T_2_2_2.decide d) (L_T_2_2_2.Spec d) := declared_decides d
def L_T_2_2_3.Spec : Design → Prop := fun d => Given (harnessOf d).expiryYear fun y => 2027 ≤ y
theorem L_T_2_2_3.decides (d : Design) : Decides (L_T_2_2_3.decide d) (L_T_2_2_3.Spec d) := sys_decides d
def L_T_2_2_4.Spec (_ : Design) : Prop := True
theorem L_T_2_2_4.decides (d : Design) : Decides (L_T_2_2_4.decide d) (L_T_2_2_4.Spec d) := Decides.unknown _
def L_T_2_2_5.Spec (_ : Design) : Prop := True
theorem L_T_2_2_5.decides (d : Design) : Decides (L_T_2_2_5.decide d) (L_T_2_2_5.Spec d) := Decides.unknown _
def L_T_2_2_6.Spec (d : Design) : Prop := ¬((harnessOf d).modified = some true)
theorem L_T_2_2_6.decides (d : Design) : Decides (L_T_2_2_6.decide d) (L_T_2_2_6.Spec d) := declared_decides d
def L_T_2_3_1.Spec : Design → Prop := fun d => Upright d ∨ (Reclined d ∧ SixOrSeven d ∧ ((harnessOf d).antiSubmarineAdjuster = some .tiltLock ∨ (harnessOf d).antiSubmarineSets = some 2))
theorem L_T_2_3_1.decides (d : Design) : Decides (L_T_2_3_1.decide d) (L_T_2_3_1.Spec d) := sys_decides d
def L_T_2_3_2.Spec : Design → Prop := fun d => (harnessOf d).lapAdjuster = some .tiltLock
theorem L_T_2_3_2.decides (d : Design) : Decides (L_T_2_3_2.decide d) (L_T_2_3_2.Spec d) := sys_decides d
def L_T_2_3_3.Spec : Design → Prop := fun d => (harnessOf d).shoulderType ∈ [some .separateStraps, some .hType]
theorem L_T_2_3_3.decides (d : Design) : Decides (L_T_2_3_3.decide d) (L_T_2_3_3.Spec d) := sys_decides d
def L_T_2_4_2.Spec (_ : Design) : Prop := True
theorem L_T_2_4_2.decides (d : Design) : Decides (L_T_2_4_2.decide d) (L_T_2_4_2.Spec d) := Decides.unknown _
def L_T_2_4_5.Spec : Design → Prop := NoEyes
theorem L_T_2_4_5.decides (d : Design) : Decides (L_T_2_4_5.decide d) (L_T_2_4_5.Spec d) := sys_decides d
def L_T_2_4_6.Spec : Design → Prop := NoEyes
theorem L_T_2_4_6.decides (d : Design) : Decides (L_T_2_4_6.decide d) (L_T_2_4_6.Spec d) := sys_decides d
def L_T_2_5_1.Spec (_ : Design) : Prop := True
theorem L_T_2_5_1.decides (d : Design) : Decides (L_T_2_5_1.decide d) (L_T_2_5_1.Spec d) := Decides.unknown _
def L_T_2_5_2.Spec (d : Design) : Prop := ¬((harnessOf d).touchesSeatOrStructure = some true)
theorem L_T_2_5_2.decides (d : Design) : Decides (L_T_2_5_2.decide d) (L_T_2_5_2.Spec d) := declared_decides d
def L_T_2_5_3.Spec (d : Design) : Prop := ¬((harnessOf d).seatOpeningsRolled = some false)
theorem L_T_2_5_3.decides (d : Design) : Decides (L_T_2_5_3.decide d) (L_T_2_5_3.Spec d) := declared_decides d
def L_T_2_5_6.Spec : Design → Prop := fun d => (sys d).lapAttachment ∈ [some .boltToTab, some .boltThroughInsert, some .clipToEye]
theorem L_T_2_5_6.decides (d : Design) : Decides (L_T_2_5_6.decide d) (L_T_2_5_6.Spec d) := sys_decides d
def L_T_2_5_7.Spec (d : Design) : Prop := ¬((harnessOf d).lapPivotsFreely = some false)
theorem L_T_2_5_7.decides (d : Design) : Decides (L_T_2_5_7.decide d) (L_T_2_5_7.Spec d) := declared_decides d
def L_T_2_6_3.Spec : Design → Prop := fun d => (sys d).shoulderAttachment ∈ [some .wrapAroundBar, some .boltThroughInsert]
theorem L_T_2_6_3.decides (d : Design) : Decides (L_T_2_6_3.decide d) (L_T_2_6_3.Spec d) := sys_decides d
def L_T_2_7_1.Spec : Design → Prop := SixOrSeven
theorem L_T_2_7_1.decides (d : Design) : Decides (L_T_2_7_1.decide d) (L_T_2_7_1.Spec d) := sys_decides d
def L_T_2_7_3.Spec (d : Design) : Prop := ¬((harnessOf d).touchesSeatOrStructure = some true)
theorem L_T_2_7_3.decides (d : Design) : Decides (L_T_2_7_3.decide d) (L_T_2_7_3.Spec d) := declared_decides d
def L_T_2_7_4.Spec : Design → Prop := fun d => (harnessOf d).beltCanTouchGround ≠ some true ∧ ((sys d).antiSubmarineAttachment ∈ [some .boltToTab, some .boltThroughInsert, some .clipToEye] ∨ ((sys d).antiSubmarineAttachment = some .wrapAroundTube ∧ Given (harnessOf d).antiSubmarineTube (JoinsLowerTubes d)))
theorem L_T_2_7_4.decides (d : Design) : Decides (L_T_2_7_4.decide d) (L_T_2_7_4.Spec d) := sys_decides d
def L_T_2_8_1.Spec : Design → Prop := fun d => restraints d ≠ []
theorem L_T_2_8_1.decides (d : Design) : Decides (L_T_2_8_1.decide d) (L_T_2_8_1.Spec d) := sys_decides d
def L_T_2_8_2.Spec (d : Design) : Prop := ¬((restraintOf d).nearVertical = some false)
theorem L_T_2_8_2.decides (d : Design) : Decides (L_T_2_8_2.decide d) (L_T_2_8_2.Spec d) := declared_decides d
def L_T_2_8_3.Spec : Design → Prop := fun d => restraints d ≠ [] ∧ ∀ b ∈ restraints d, InRollover d b
theorem L_T_2_8_3.decides (d : Design) : Decides (L_T_2_8_3.decide d) (L_T_2_8_3.Spec d) := sys_decides d
def L_T_2_8_4.Spec : Design → Prop := fun d => restraints d ≠ [] ∧ closeItems d = [] ∧ (restraintOf d).itemsAttached ≠ some true
theorem L_T_2_8_4.decides (d : Design) : Decides (L_T_2_8_4.decide d) (L_T_2_8_4.Spec d) := sys_decides d
def L_T_2_8_5.Spec : Design → Prop := StrutsHold
theorem L_T_2_8_5.decides (d : Design) : Decides (L_T_2_8_5.decide d) (L_T_2_8_5.Spec d) := sys_decides d
def L_T_2_8_7_a.Spec : Design → Prop := fun d => (restraintOf d).foam ∈ [some .conforCF45, some .conforCF45M, some .sfi45_2]
theorem L_T_2_8_7_a.decides (d : Design) : Decides (L_T_2_8_7_a.decide d) (L_T_2_8_7_a.Spec d) := sys_decides d
def L_T_2_8_7_e.Spec (_ : Design) : Prop := True
theorem L_T_2_8_7_e.decides (d : Design) : Decides (L_T_2_8_7_e.decide d) (L_T_2_8_7_e.Spec d) := Decides.unknown _
def L_V_3_1_1.Spec : Design → Prop := Travels
theorem L_V_3_1_1.decides (d : Design) : Decides (L_V_3_1_1.decide d) (L_V_3_1_1.Spec d) := sys_decides d
def L_V_3_1_3.Spec (d : Design) : Prop := ¬((sys d).mountingPointsVisible = some false ∧ (sys d).coversRemovable = some false)
theorem L_V_3_1_3.decides (d : Design) : Decides (L_V_3_1_3.decide d) (L_V_3_1_3.Spec d) := declared_decides d
def L_V_3_2_1.Spec (d : Design) : Prop := ¬((steeringOf d).actuation = some .other)
theorem L_V_3_2_1.decides (d : Design) : Decides (L_V_3_2_1.decide d) (L_V_3_2_1.Spec d) := declared_decides d
def L_V_3_2_2.Spec (d : Design) : Prop := ¬((steeringOf d).electric = some true)
theorem L_V_3_2_2.decides (d : Design) : Decides (L_V_3_2_2.decide d) (L_V_3_2_2.Spec d) := declared_decides d
def L_V_3_2_3.Spec (d : Design) : Prop := ¬((steeringOf d).rigidLinkage = some false)
theorem L_V_3_2_3.decides (d : Design) : Decides (L_V_3_2_3.decide d) (L_V_3_2_3.Spec d) := declared_decides d
def L_V_3_2_6.Spec (_ : Design) : Prop := True
theorem L_V_3_2_6.decides (d : Design) : Decides (L_V_3_2_6.decide d) (L_V_3_2_6.Spec d) := Decides.unknown _
def L_V_3_2_7.Spec (d : Design) : Prop := ¬((steeringOf d).bondedJoints = some true ∨ (steeringOf d).jointsVisible = some false)
theorem L_V_3_2_7.decides (d : Design) : Decides (L_V_3_2_7.decide d) (L_V_3_2_7.Spec d) := declared_decides d
def L_V_3_2_10.Spec : Design → Prop := fun d => (steeringOf d).rearWheelSteering = some false
theorem L_V_3_2_10.decides (d : Design) : Decides (L_V_3_2_10.decide d) (L_V_3_2_10.Spec d) := sys_decides d
def L_V_3_3_2.Spec (d : Design) : Prop := ¬((steeringOf d).quickDisconnect = some false)
theorem L_V_3_3_2.decides (d : Design) : Decides (L_V_3_3_2.decide d) (L_V_3_3_2.Spec d) := declared_decides d
def L_V_3_3_3.Spec (d : Design) : Prop := ¬((steeringOf d).gloves = some false)
theorem L_V_3_3_3.decides (d : Design) : Decides (L_V_3_3_3.decide d) (L_V_3_3_3.Spec d) := declared_decides d
def L_V_3_3_4.Spec (d : Design) : Prop := ¬((steeringOf d).rimShape = some .other ∨ (steeringOf d).concave = some true ∨ (steeringOf d).continuous = some false)
theorem L_V_3_3_4.decides (d : Design) : Decides (L_V_3_3_4.decide d) (L_V_3_3_4.Spec d) := declared_decides d
def L_V_4_1.Spec : Design → Prop := fun d => Given (wheelSpec d).rimDiameterMm fun x => 1016 / 5 ≤ x
theorem L_V_4_1.decides (d : Design) : Decides (L_V_4_1.decide d) (L_V_4_1.Spec d) := sys_decides d
def L_V_4_2_1.Spec : Design → Prop := fun d => Given (wheelSpec d).lugsPerWheel fun n => 2 ≤ n
theorem L_V_4_2_1.decides (d : Design) : Decides (L_V_4_2_1.decide d) (L_V_4_2_1.Spec d) := sys_decides d
def L_V_4_2_2.Spec : Design → Prop := fun d => (wheelSpec d).customLugBolts = some false
theorem L_V_4_2_2.decides (d : Design) : Decides (L_V_4_2_2.decide d) (L_V_4_2_2.Spec d) := sys_decides d
def L_V_4_2_3.Spec : Design → Prop := fun d => (wheelSpec d).nutMaterial = some .steel
theorem L_V_4_2_3.decides (d : Design) : Decides (L_V_4_2_3.decide d) (L_V_4_2_3.Spec d) := sys_decides d
def L_V_4_3_2.Spec : Design → Prop := fun d => (tyresOf d).wet = some .noSet
theorem L_V_4_3_2.decides (d : Design) : Decides (L_V_4_3_2.decide d) (L_V_4_3_2.Spec d) := sys_decides d
def L_V_4_3_4.Spec : Design → Prop := fun d => Given (tyresOf d).pressureKPa fun p => (Given (tyresOf d).pressureMinKPa fun a => a ≤ p) ∧ Given (tyresOf d).pressureMaxKPa fun b => p ≤ b
theorem L_V_4_3_4.decides (d : Design) : Decides (L_V_4_3_4.decide d) (L_V_4_3_4.Spec d) := sys_decides d
def L_V_4_3_5.Spec (d : Design) : Prop := ¬((tyresOf d).modified = some true ∨ (tyresOf d).warmers = some true ∨ (tyresOf d).enhancers = some true)
theorem L_V_4_3_5.decides (d : Design) : Decides (L_V_4_3_5.decide d) (L_V_4_3_5.Spec d) := declared_decides d
def L_V_3_2_9.Spec (d : Design) : Prop :=
  sphericals (linksFor d .steering) ≠ [] ∧ ∀ e ∈ sphericals (linksFor d .steering), Captured e.2
theorem L_V_3_2_9.decides (d : Design) : Decides (L_V_3_2_9.decide d) (L_V_3_2_9.Spec d) := onRows_decides fun _ _ => propTri_decides

end Fsae
