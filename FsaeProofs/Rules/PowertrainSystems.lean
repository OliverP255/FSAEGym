import Fsae.Rules.PowertrainSystems
import FsaeProofs.Rules.DriverSystems

/-!
# Powertrain, electrical system, scatter shield and firewall: statements and proofs

The conditions are defined once in `Fsae/Rules/PowertrainSystems.lean` and decided exactly.
-/

namespace Fsae

def L_IC_2_3_1.Spec : Design → Prop := fun d => (intakeSpecOf d).manifold = some .boltedBracket
theorem L_IC_2_3_1.decides (d : Design) : Decides (L_IC_2_3_1.decide d) (L_IC_2_3_1.Spec d) := sys_decides d
def L_IC_2_3_3_a.Spec : Design → Prop := fun d => (intakeSpecOf d).engineSupport = some .rigid
theorem L_IC_2_3_3_a.decides (d : Design) : Decides (L_IC_2_3_3_a.decide d) (L_IC_2_3_3_a.Spec d) := sys_decides d
def L_IC_2_3_3_b.Spec : Design → Prop := fun d => (intakeSpecOf d).chassisSupport ∈ [some .none, some .isolated]
theorem L_IC_2_3_3_b.decides (d : Design) : Decides (L_IC_2_3_3_b.decide d) (L_IC_2_3_3_b.Spec d) := sys_decides d
def L_IC_2_4_4.Spec (_ : Design) : Prop := True
theorem L_IC_2_4_4.decides (d : Design) : Decides (L_IC_2_4_4.decide d) (L_IC_2_4_4.Spec d) := Decides.unknown _
def L_IC_2_4_5.Spec (d : Design) : Prop := ¬((intakeSpecOf d).restrictorFixed = some false)
theorem L_IC_2_4_5.decides (d : Design) : Decides (L_IC_2_4_5.decide d) (L_IC_2_4_5.Spec d) := declared_decides d
def L_IC_2_4_6.Spec : Design → Prop := fun d => (intakeSpecOf d).body = some .butterfly ∧ (intakeSpecOf d).restrictorInBarrel ≠ some true
theorem L_IC_2_4_6.decides (d : Design) : Decides (L_IC_2_4_6.decide d) (L_IC_2_4_6.Spec d) := sys_decides d
def L_IC_2_5_1.Spec : Design → Prop := NaturallyAspirated
theorem L_IC_2_5_1.decides (d : Design) : Decides (L_IC_2_5_1.decide d) (L_IC_2_5_1.Spec d) := sys_decides d
def L_IC_2_5_2.Spec : Design → Prop := NaturallyAspirated
theorem L_IC_2_5_2.decides (d : Design) : Decides (L_IC_2_5_2.decide d) (L_IC_2_5_2.Spec d) := sys_decides d
def L_IC_2_5_3.Spec : Design → Prop := PlenumAfter
theorem L_IC_2_5_3.decides (d : Design) : Decides (L_IC_2_5_3.decide d) (L_IC_2_5_3.Spec d) := sys_decides d
def L_IC_2_5_4.Spec : Design → Prop := NaturallyAspirated
theorem L_IC_2_5_4.decides (d : Design) : Decides (L_IC_2_5_4.decide d) (L_IC_2_5_4.Spec d) := sys_decides d
def L_IC_2_6.Spec : Design → Prop := fun d => (intakeSpecOf d).breatherToIntake = some false
theorem L_IC_2_6.decides (d : Design) : Decides (L_IC_2_6.decide d) (L_IC_2_6.Spec d) := sys_decides d
def L_IC_3_3_2.Spec : Design → Prop := fun d => (Given (intakeSpecOf d).returnSprings fun n => 2 ≤ n) ∧ (intakeSpecOf d).tpsAsSpring ≠ some true
theorem L_IC_3_3_2.decides (d : Design) : Decides (L_IC_3_3_2.decide d) (L_IC_3_3_2.Spec d) := sys_decides d
def L_IC_3_3_3.Spec (d : Design) : Prop := ¬((intakeSpecOf d).failsClosed = some false)
theorem L_IC_3_3_3.decides (d : Design) : Decides (L_IC_3_3_3.decide d) (L_IC_3_3_3.Spec d) := declared_decides d
def L_IC_5_2_1_a.Spec (d : Design) : Prop := ¬((fuelSpecOf d).fillable = some false)
theorem L_IC_5_2_1_a.decides (d : Design) : Decides (L_IC_5_2_1_a.decide d) (L_IC_5_2_1_a.Spec d) := declared_decides d
def L_IC_5_2_1_b.Spec (_ : Design) : Prop := True
theorem L_IC_5_2_1_b.decides (d : Design) : Decides (L_IC_5_2_1_b.decide d) (L_IC_5_2_1_b.Spec d) := Decides.unknown _
def L_IC_5_2_1_c.Spec (_ : Design) : Prop := True
theorem L_IC_5_2_1_c.decides (d : Design) : Decides (L_IC_5_2_1_c.decide d) (L_IC_5_2_1_c.Spec d) := Decides.unknown _
def L_IC_5_3_1_b.Spec (d : Design) : Prop := ¬((fuelSpecOf d).tankRigid ≠ some false ∧ (fuelSpecOf d).carriesLoad = some true)
theorem L_IC_5_3_1_b.decides (d : Design) : Decides (L_IC_5_3_1_b.decide d) (L_IC_5_3_1_b.Spec d) := declared_decides d
def L_IC_5_3_2.Spec : Design → Prop := fun d => (fuelSpecOf d).tankRigid = some true
theorem L_IC_5_3_2.decides (d : Design) : Decides (L_IC_5_3_2.decide d) (L_IC_5_3_2.Spec d) := sys_decides d
def L_IC_5_3_4.Spec (d : Design) : Prop := ¬((fuelSpecOf d).variableCapacity = some true)
theorem L_IC_5_3_4.decides (d : Design) : Decides (L_IC_5_3_4.decide d) (L_IC_5_3_4.Spec d) := declared_decides d
def L_IC_5_3_5.Spec (_ : Design) : Prop := True
theorem L_IC_5_3_5.decides (d : Design) : Decides (L_IC_5_3_5.decide d) (L_IC_5_3_5.Spec d) := Decides.unknown _
def L_IC_5_4_4_a.Spec (_ : Design) : Prop := True
theorem L_IC_5_4_4_a.decides (d : Design) : Decides (L_IC_5_4_4_a.decide d) (L_IC_5_4_4_a.Spec d) := Decides.unknown _
def L_IC_5_4_4_b.Spec (_ : Design) : Prop := True
theorem L_IC_5_4_4_b.decides (d : Design) : Decides (L_IC_5_4_4_b.decide d) (L_IC_5_4_4_b.Spec d) := Decides.unknown _
def L_IC_5_4_4_c.Spec (d : Design) : Prop := ¬((fuelSpecOf d).beadedEnds = some false)
theorem L_IC_5_4_4_c.decides (d : Design) : Decides (L_IC_5_4_4_c.decide d) (L_IC_5_4_4_c.Spec d) := declared_decides d
def L_IC_5_4_5.Spec : Design → Prop := fun d => (Given (fuelSpecOf d).levelLineMm fun x => 12 ≤ x ∧ x ≤ 25) ∧ (fuelSpecOf d).levelLinePermanent ≠ some false
theorem L_IC_5_4_5.decides (d : Design) : Decides (L_IC_5_4_5.decide d) (L_IC_5_4_5.Spec d) := sys_decides d
def L_IC_5_4_6.Spec (d : Design) : Prop := ¬((fuelSpecOf d).levelVisible = some false)
theorem L_IC_5_4_6.decides (d : Design) : Decides (L_IC_5_4_6.decide d) (L_IC_5_4_6.Spec d) := declared_decides d
def L_IC_5_4_7.Spec (d : Design) : Prop := ¬((fuelSpecOf d).canAccess = some false)
theorem L_IC_5_4_7.decides (d : Design) : Decides (L_IC_5_4_7.decide d) (L_IC_5_4_7.Spec d) := declared_decides d
def L_IC_5_4_8.Spec (_ : Design) : Prop := True
theorem L_IC_5_4_8.decides (d : Design) : Decides (L_IC_5_4_8.decide d) (L_IC_5_4_8.Spec d) := Decides.unknown _
def L_IC_6_1.Spec : Design → Prop := fun d => Given (fuelSpecOf d).pressureBar fun p => p < 10
theorem L_IC_6_1.decides (d : Design) : Decides (L_IC_6_1.decide d) (L_IC_6_1.Spec d) := sys_decides d
def L_IC_6_1_2_b.Spec : Design → Prop := fun d => (fuelSpecOf d).rail ∈ [some .unmodifiedOem, some .metal]
theorem L_IC_6_1_2_b.decides (d : Design) : Decides (L_IC_6_1_2_b.decide d) (L_IC_6_1_2_b.Spec d) := sys_decides d
def L_IC_6_1_2_c.Spec : Design → Prop := fun d => (fuelSpecOf d).railFixing = some .boltedBracket
theorem L_IC_6_1_2_c.decides (d : Design) : Decides (L_IC_6_1_2_c.decide d) (L_IC_6_1_2_c.Spec d) := sys_decides d
def L_IC_7_2_4.Spec (d : Design) : Prop := ¬((exhaustOf d).wrapped = some true)
theorem L_IC_7_2_4.decides (d : Design) : Decides (L_IC_7_2_4.decide d) (L_IC_7_2_4.Spec d) := declared_decides d
def L_IC_7_3_2.Spec : Design → Prop := fun d => (exhaustOf d).adjustable = some false
theorem L_IC_7_3_2.decides (d : Design) : Decides (L_IC_7_3_2.decide d) (L_IC_7_3_2.Spec d) := sys_decides d
def L_IC_7_4.Spec (d : Design) : Prop := ¬((exhaustOf d).breather = some true ∨ (exhaustOf d).vacuum = some true)
theorem L_IC_7_4.decides (d : Design) : Decides (L_IC_7_4.decide d) (L_IC_7_4.Spec d) := declared_decides d
def L_IC_7_5_1.Spec (_ : Design) : Prop := True
theorem L_IC_7_5_1.decides (d : Design) : Decides (L_IC_7_5_1.decide d) (L_IC_7_5_1.Spec d) := Decides.unknown _
def L_T_5_4_1.Spec (d : Design) : Prop := ¬((coolingOf d).coolant = some .other ∨ (coolingOf d).additives = some true)
theorem L_T_5_4_1.decides (d : Design) : Decides (L_T_5_4_1.decide d) (L_T_5_4_1.Spec d) := declared_decides d
def L_T_5_5_1.Spec (d : Design) : Prop := ¬((coolingOf d).sealed_ = some false)
theorem L_T_5_5_1.decides (d : Design) : Decides (L_T_5_5_1.decide d) (L_T_5_5_1.Spec d) := declared_decides d
def L_T_5_6_2_a.Spec : Design → Prop := fun d => (coolingOf d).canMaterial ∈ [some .steel, some .aluminum, some .titanium]
theorem L_T_5_6_2_a.decides (d : Design) : Decides (L_T_5_6_2_a.decide d) (L_T_5_6_2_a.Spec d) := sys_decides d
def L_T_5_6_2_c.Spec : Design → Prop := fun d => (coolingOf d).canFixing = some .boltedBracket
theorem L_T_5_6_2_c.decides (d : Design) : Decides (L_T_5_6_2_c.decide d) (L_T_5_6_2_c.Spec d) := sys_decides d
def L_T_5_2_5.Spec : Design → Prop := fun d => Given ((shieldOf d).gapMm) fun x => x < 3
theorem L_T_5_2_5.decides (d : Design) : Decides (L_T_5_2_5.decide d) (L_T_5_2_5.Spec d) := sys_decides d
def L_T_5_2_7_a.Spec : Design → Prop := fun d => (shieldOf d).material = some .steel ∧ Given (shieldOf d).thicknessMm fun t => 133 / 50 ≤ t
theorem L_T_5_2_7_a.decides (d : Design) : Decides (L_T_5_2_7_a.decide d) (L_T_5_2_7_a.Spec d) := sys_decides d
def L_T_5_2_10_c.Spec : Design → Prop := fun d => Given ((shieldOf d).meshMm) fun x => x < 12
theorem L_T_5_2_10_c.decides (d : Design) : Decides (L_T_5_2_10_c.decide d) (L_T_5_2_10_c.Spec d) := sys_decides d
def L_IC_8_1.Spec (d : Design) : Prop := ¬((electricOf d).starter = some false)
theorem L_IC_8_1.decides (d : Design) : Decides (L_IC_8_1.decide d) (L_IC_8_1.Spec d) := declared_decides d
def L_IC_8_3_1.Spec : Design → Prop := fun d => Given ((electricOf d).maximumV) fun v => v ≤ 60
theorem L_IC_8_3_1.decides (d : Design) : Decides (L_IC_8_3_1.decide d) (L_IC_8_3_1.Spec d) := sys_decides d
def L_IC_9_1_3.Spec (d : Design) : Prop := ¬((electricOf d).masterSymbol = some false ∨ (electricOf d).cockpitSymbol = some false)
theorem L_IC_9_1_3.decides (d : Design) : Decides (L_IC_9_1_3.decide d) (L_IC_9_1_3.Spec d) := declared_decides d
def L_IC_9_4_2.Spec (d : Design) : Prop := ¬((electricOf d).cockpitUnobstructed = some false)
theorem L_IC_9_4_2.decides (d : Design) : Decides (L_IC_9_4_2.decide d) (L_IC_9_4_2.Spec d) := declared_decides d
def L_T_9_2_2.Spec : Design → Prop := fun d => Given (electricOf d).tripA fun t => Given (electricOf d).dischargeA fun m => t ≤ m
theorem L_T_9_2_2.decides (d : Design) : Decides (L_T_9_2_2.decide d) (L_T_9_2_2.Spec d) := sys_decides d
def L_T_9_2_3.Spec (d : Design) : Prop := ¬((electricOf d).terminalInsulated = some false)
theorem L_T_9_2_3.decides (d : Design) : Decides (L_T_9_2_3.decide d) (L_T_9_2_3.Spec d) := declared_decides d
def L_T_9_2_4.Spec : Design → Prop := fun d => (electricOf d).wetCell = some false ∨ (electricOf d).inCompartment = some false
theorem L_T_9_2_4.decides (d : Design) : Decides (L_T_9_2_4.decide d) (L_T_9_2_4.Spec d) := sys_decides d
def L_T_9_2_5.Spec : Design → Prop := LeadAcid
theorem L_T_9_2_5.decides (d : Design) : Decides (L_T_9_2_5.decide d) (L_T_9_2_5.Spec d) := sys_decides d
def L_T_9_2_6.Spec : Design → Prop := LeadAcid
theorem L_T_9_2_6.decides (d : Design) : Decides (L_T_9_2_6.decide d) (L_T_9_2_6.Spec d) := sys_decides d
def L_T_9_3_1_d.Spec (_ : Design) : Prop := True
theorem L_T_9_3_1_d.decides (d : Design) : Decides (L_T_9_3_1_d.decide d) (L_T_9_3_1_d.Spec d) := Decides.unknown _
def L_T_9_3_2_a.Spec : Design → Prop := fun d => (electricOf d).masterType = some .rotary
theorem L_T_9_3_2_a.decides (d : Design) : Decides (L_T_9_3_2_a.decide d) (L_T_9_3_2_a.Spec d) := sys_decides d
def L_T_9_3_2_b.Spec (d : Design) : Prop := ¬((electricOf d).masterRigid = some false)
theorem L_T_9_3_2_b.decides (d : Design) : Decides (L_T_9_3_2_b.decide d) (L_T_9_3_2_b.Spec d) := declared_decides d
def L_T_9_3_2_c.Spec : Design → Prop := fun d => (electricOf d).masterAxis = some .lateral
theorem L_T_9_3_2_c.decides (d : Design) : Decides (L_T_9_3_2_c.decide d) (L_T_9_3_2_c.Spec d) := sys_decides d
def L_T_9_3_2_d.Spec (d : Design) : Prop := ¬((electricOf d).onHorizontal = some false ∨ (electricOf d).onMarked = some false)
theorem L_T_9_3_2_d.decides (d : Design) : Decides (L_T_9_3_2_d.decide d) (L_T_9_3_2_d.Spec d) := declared_decides d
def L_T_9_3_2_e.Spec (d : Design) : Prop := ¬((electricOf d).offMarked = some false)
theorem L_T_9_3_2_e.decides (d : Design) : Decides (L_T_9_3_2_e.decide d) (L_T_9_3_2_e.Spec d) := declared_decides d
def L_T_9_4_2.Spec (d : Design) : Prop := ¬((electricOf d).inertiaResettable = some false ∨ (electricOf d).inertiaRigid = some false ∨ (electricOf d).inertiaRemovable = some false)
theorem L_T_9_4_2.decides (d : Design) : Decides (L_T_9_4_2.decide d) (L_T_9_4_2.Spec d) := declared_decides d
def L_T_9_4_3_a.Spec : Design → Prop := fun d => Given (electricOf d).triggerG fun g => 8 ≤ g.1 ∧ g.1 ≤ g.2 ∧ g.2 ≤ 11
theorem L_T_9_4_3_a.decides (d : Design) : Decides (L_T_9_4_3_a.decide d) (L_T_9_4_3_a.Spec d) := sys_decides d
def L_T_1_8_3_a.Spec (d : Design) : Prop := ¬((firewallOf d).permeable = some true ∨ (firewallOf d).rigid = some false ∨ (firewallOf d).nonflammable = some false)
theorem L_T_1_8_3_a.decides (d : Design) : Decides (L_T_1_8_3_a.decide d) (L_T_1_8_3_a.Spec d) := declared_decides d
def L_T_1_8_4_a.Spec : Design → Prop := LeadAcid
theorem L_T_1_8_4_a.decides (d : Design) : Decides (L_T_1_8_4_a.decide d) (L_T_1_8_4_a.Spec d) := sys_decides d
def L_T_1_8_4_b.Spec : Design → Prop := LeadAcid
theorem L_T_1_8_4_b.decides (d : Design) : Decides (L_T_1_8_4_b.decide d) (L_T_1_8_4_b.Spec d) := sys_decides d
def L_T_1_8_6_b.Spec (d : Design) : Prop := ¬((firewallOf d).jointsSealed = some false ∨ Given (firewallOf d).overlapMm fun x => x ≤ 0)
theorem L_T_1_8_6_b.decides (d : Design) : Decides (L_T_1_8_6_b.decide d) (L_T_1_8_6_b.Spec d) := declared_decides d
def L_T_1_8_6_c.Spec (d : Design) : Prop := ¬((firewallOf d).sealStressed = some true)
theorem L_T_1_8_6_c.decides (d : Design) : Decides (L_T_1_8_6_c.decide d) (L_T_1_8_6_c.Spec d) := declared_decides d
def L_IC_2_3_2.Spec (d : Design) : Prop := fastenersFor d [.intake] ≠ [] ∧ ∀ f ∈ fastenersFor d [.intake], LockOk f
theorem L_IC_2_3_2.decides (d : Design) : Decides (L_IC_2_3_2.decide d) (L_IC_2_3_2.Spec d) := onRows_decides fun _ _ => propTri_decides

end Fsae
