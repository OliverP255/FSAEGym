import Fsae.Rules.DriverSystems

/-!
# Powertrain, electrical system, scatter shield and firewall (`systems.json`)

Numbers, materials and types are checked. A yes/no field that only repeats its rule can fail it, never pass it.
-/

namespace Fsae

abbrev intakeSpecOf (d : Design) : IntakeSpec := (sys d).intake
abbrev fuelSpecOf (d : Design) : FuelSpec := (sys d).fuel
abbrev coolingOf (d : Design) : CoolingSpec := (sys d).cooling
abbrev exhaustOf (d : Design) : ExhaustSpec := (sys d).exhaust
abbrev shieldOf (d : Design) : ShieldSpec := (sys d).shield
abbrev electricOf (d : Design) : ElectricalSpec := (sys d).electrical
abbrev firewallOf (d : Design) : FirewallSpec := (sys d).firewall

/-- A given number for which `p` decides the rule. -/
def numEntry (id stmt what unit : String) (get : Design → Option Rat) (p : Rat → Prop) [DecidablePred p] : CheckEntry :=
  sysEntry id stmt what (fun d => Given (get d) p) (fun d => Given (get d) fun x => ¬p x) fun d => s!"{optStr (get d)} {unit}"
/-- The rule does not apply, or is met by the kind of part, when `P` holds; otherwise it needs evidence. -/
def kindEntry (id stmt what : String) (P : Design → Prop) [DecidablePred P] (yes no : String) : CheckEntry :=
  sysEntry id stmt what P (fun _ => False) fun d => if P d then yes else no

/-- Clamps, ties, tape and wire do not hold a part structurally. -/
def LooseFixing (f : Option Fixing) : Prop := f ∈ [some .hoseClamp, some .tie, some .tape, some .safetyWire]
instance (f : Option Fixing) : Decidable (LooseFixing f) := by unfold LooseFixing; infer_instance
def fixingEntry (id stmt what : String) (get : Design → Option Fixing) : CheckEntry :=
  sysEntry id stmt what (fun d => get d = some .boltedBracket) (fun d => LooseFixing (get d))
    fun d => if get d = some .boltedBracket then "bolted bracket" else if LooseFixing (get d) then "clamp, tie, tape or wire" else "not a bolted bracket, or not given"

/-! ## Intake and throttle -/

def L_IC_2_3_1 : CheckEntry := fixingEntry "IC.2.3.1"
  "the intake manifold is held by a bolted bracket (manifoldAttachment); hose clamps, ties, tape and safety wire fail" "intake manifold"
  fun d => (intakeSpecOf d).manifold
def L_IC_2_3_2 : CheckEntry where
  id := "IC.2.3.2"
  statement := "every listed intake fastener has a Positive Locking Mechanism (T.8.3), as read for T.8.2.4"
  decide d := onRows (fastenersFor d [.intake]) fun f => propTri (LockOk f) (LockBad f)
  explain d := rowFindings "intake fasteners" (fastenersFor d [.intake]) fun f =>
    { subject := f.id, verdict := propTri (LockOk f) (LockBad f), detail := if LockOk f then "locked" else "not shown locked" }
def L_IC_2_3_3_a : CheckEntry := sysEntry "IC.2.3.3.a" "the intake's support to the engine is rigid (supportToEngine)" "intake support"
  (fun d => (intakeSpecOf d).engineSupport = some .rigid) (fun d => (intakeSpecOf d).engineSupport = some .isolated)
  fun d => if (intakeSpecOf d).engineSupport = some .rigid then "rigid" else "not declared rigid"
def L_IC_2_3_3_b : CheckEntry := sysEntry "IC.2.3.3.b" "the intake has no support to the Chassis, or an isolated one (supportToChassis); a rigid one fails"
  "intake support" (fun d => (intakeSpecOf d).chassisSupport ∈ [some .none, some .isolated]) (fun d => (intakeSpecOf d).chassisSupport = some .rigid)
  fun d => if (intakeSpecOf d).chassisSupport = some .none then "none" else if (intakeSpecOf d).chassisSupport = some .isolated then "isolated" else "rigid, or not given"
def L_IC_2_4_4 : CheckEntry := evidenceEntry "IC.2.4.4" "the restrictor can be measured at Technical Inspection: evidence"
def L_IC_2_4_5 : CheckEntry := declaredEntry "IC.2.4.5" "the restrictor is not declared movable or flexible (restrictorFixed false)" "restrictor"
  fun d => (intakeSpecOf d).restrictorFixed = some false
def L_IC_2_4_6 : CheckEntry := sysEntry "IC.2.4.6"
  "the throttle body is a butterfly type, so there is no barrel for the restrictor to be part of; restrictorInBarrelThrottle true fails" "restrictor"
  (fun d => (intakeSpecOf d).body = some .butterfly ∧ (intakeSpecOf d).restrictorInBarrel ≠ some true) (fun d => (intakeSpecOf d).restrictorInBarrel = some true)
  fun d => if (intakeSpecOf d).body = some .butterfly then "butterfly throttle body" else "throttle body not declared a butterfly"
def NaturallyAspirated (d : Design) : Prop := (intakeSpecOf d).aspiration = some .natural
instance : DecidablePred NaturallyAspirated := fun d => by unfold NaturallyAspirated; infer_instance
def naEntry (id : String) : CheckEntry := kindEntry id
  "the engine is naturally aspirated (intake.aspiration), so the rule for turbochargers and superchargers does not apply" "induction"
  NaturallyAspirated "naturally aspirated" "not declared naturally aspirated"
def L_IC_2_5_1 : CheckEntry := naEntry "IC.2.5.1"
def L_IC_2_5_2 : CheckEntry := naEntry "IC.2.5.2"

def ofIntake (d : Design) (c : IntakeComponent) : List Part := d.parts.filter fun p => p.role == .airIntake && p.intakeComponent == some c
def throttleParts (d : Design) : List Part := ofIntake d .throttleBody ++ ofIntake d .carburetor
/-- Every plenum is downstream of every throttle body, by the declared flow order. -/
def PlenumAfter (d : Design) : Prop :=
  throttleParts d ≠ [] ∧ ∀ p ∈ ofIntake d .plenum, ∀ t ∈ throttleParts d, Given p.flowOrder fun a => Given t.flowOrder fun b => b < a
def PlenumBefore (d : Design) : Prop :=
  ∃ p ∈ ofIntake d .plenum, ∃ t ∈ throttleParts d, Given p.flowOrder fun a => Given t.flowOrder fun b => a < b
instance : DecidablePred PlenumAfter := fun d => by unfold PlenumAfter; infer_instance
instance : DecidablePred PlenumBefore := fun d => by unfold PlenumBefore; infer_instance
def L_IC_2_5_3 : CheckEntry := sysEntry "IC.2.5.3" "by the layout's flow order, every plenum box is downstream of every throttle body" "plenum"
  PlenumAfter PlenumBefore fun d => s!"{(ofIntake d .plenum).length} plenum, {(throttleParts d).length} throttle body"
def L_IC_2_5_4 : CheckEntry := naEntry "IC.2.5.4"
def L_IC_2_6 : CheckEntry := kindEntry "IC.2.6"
  "no crankcase or lubrication vent goes to the intake (breatherRoutedToIntake false); otherwise its connection upstream of the restrictor needs evidence"
  "breather" (fun d => (intakeSpecOf d).breatherToIntake = some false) "not routed to the intake" "routed to the intake, or not given"
def L_IC_3_3_2 : CheckEntry := sysEntry "IC.3.3.2"
  "returnSpringsAtBody is at least 2, not counting a Throttle Position Sensor (tpsUsedAsSpring is not true)" "return springs"
  (fun d => (Given (intakeSpecOf d).returnSprings fun n => 2 ≤ n) ∧ (intakeSpecOf d).tpsAsSpring ≠ some true)
  (fun d => (Given (intakeSpecOf d).returnSprings fun n => n < 2) ∨ (intakeSpecOf d).tpsAsSpring = some true)
  fun d => s!"{optStr (intakeSpecOf d).returnSprings} springs"
def L_IC_3_3_3 : CheckEntry := declaredEntry "IC.3.3.3" "the throttle is not declared able to stay open after a failure (failsClosed false)" "throttle"
  fun d => (intakeSpecOf d).failsClosed = some false

/-! ## Fuel system -/

def L_IC_5_2_1_a : CheckEntry := declaredEntry "IC.5.2.1.a" "the tank is not declared to need moving to fill (fillableWithoutMoving false)" "fuel tank"
  fun d => (fuelSpecOf d).fillable = some false
def L_IC_5_2_1_b : CheckEntry := evidenceEntry "IC.5.2.1.b" "no air cavity lets the fuel level drop after refueling: evidence"
def L_IC_5_2_1_c : CheckEntry := evidenceEntry "IC.5.2.1.c" "spilled fuel cannot reach the driver, exhaust, hot engine parts or ignition: evidence"
def L_IC_5_3_1_b : CheckEntry := declaredEntry "IC.5.3.1.b" "the fuel tank is not declared to carry structural load" "fuel tank"
  fun d => (fuelSpecOf d).tankRigid ≠ some false ∧ (fuelSpecOf d).carriesLoad = some true
def L_IC_5_3_2 : CheckEntry := kindEntry "IC.5.3.2" "the fuel tank is rigid (tank.rigid true), so the rule for flexible tanks does not apply" "fuel tank"
  (fun d => (fuelSpecOf d).tankRigid = some true) "rigid" "flexible, or not given"
def L_IC_5_3_4 : CheckEntry := declaredEntry "IC.5.3.4" "the fuel tank is not declared of variable capacity" "fuel tank"
  fun d => (fuelSpecOf d).variableCapacity = some true
def L_IC_5_3_5 : CheckEntry := evidenceEntry "IC.5.3.5" "the fuel tank can be emptied: evidence"
def L_IC_5_4_4_a : CheckEntry := evidenceEntry "IC.5.4.4.a" "a clear filler neck suits long contact with gasoline and ethanol: evidence"
def L_IC_5_4_4_b : CheckEntry := evidenceEntry "IC.5.4.4.b" "a clear filler neck is protected from heat sources above 60 °C: evidence"
def L_IC_5_4_4_c : CheckEntry := declaredEntry "IC.5.4.4.c" "a clear filler neck's connections are not declared without beads or ridges (beadedEnds false)" "filler neck"
  fun d => (fuelSpecOf d).beadedEnds = some false
def L_IC_5_4_5 : CheckEntry := sysEntry "IC.5.4.5" "levelLineBelowTopMm is 12 to 25; levelLinePermanent false fails; the line on the car needs evidence" "fuel level line"
  (fun d => (Given (fuelSpecOf d).levelLineMm fun x => 12 ≤ x ∧ x ≤ 25) ∧ (fuelSpecOf d).levelLinePermanent ≠ some false)
  (fun d => (Given (fuelSpecOf d).levelLineMm fun x => ¬(12 ≤ x ∧ x ≤ 25)) ∨ (fuelSpecOf d).levelLinePermanent = some false)
  fun d => s!"{optStr (fuelSpecOf d).levelLineMm} mm below the top"
def L_IC_5_4_6 : CheckEntry := declaredEntry "IC.5.4.6" "the sight tube is not declared hidden (visibleWithoutRemovingParts false)" "sight tube"
  fun d => (fuelSpecOf d).levelVisible = some false
def L_IC_5_4_7 : CheckEntry := declaredEntry "IC.5.4.7" "the filler opening is not declared out of a gas can's reach (directCanAccess false)" "filler neck"
  fun d => (fuelSpecOf d).canAccess = some false
def L_IC_5_4_8 : CheckEntry := evidenceEntry "IC.5.4.8" "the fuel cap withstands vibration and the pressures of a rollover: evidence"
def L_IC_6_1 : CheckEntry := kindEntry "IC.6.1" "injection.pressureBar is below 10, so the Low Pressure Injection rules apply" "fuel injection"
  (fun d => Given (fuelSpecOf d).pressureBar fun p => p < 10) "low pressure" "10 bar or more, or not given"
def L_IC_6_1_2_b : CheckEntry := sysEntry "IC.6.1.2.b" "the fuel rail is an unmodified OEM part or metal; plastic, carbon fiber and rapid prototyped rails fail" "fuel rail"
  (fun d => (fuelSpecOf d).rail ∈ [some .unmodifiedOem, some .metal]) (fun d => (fuelSpecOf d).rail ∈ [some .plastic, some .carbonFiber, some .rapidPrototyped])
  fun d => match (fuelSpecOf d).rail with
    | some .unmodifiedOem => "unmodified OEM" | some .metal => "metal" | none => "not given" | _ => "another kind"
def L_IC_6_1_2_c : CheckEntry := fixingEntry "IC.6.1.2.c"
  "the fuel rail is held by a bolted bracket (railAttachment); hose clamps, ties, tape and safety wire fail" "fuel rail" fun d => (fuelSpecOf d).railFixing

/-! ## Exhaust, cooling and catch cans -/

def L_IC_7_2_4 : CheckEntry := declaredEntry "IC.7.2.4" "the exhaust is not declared wrapped" "exhaust" fun d => (exhaustOf d).wrapped = some true
def L_IC_7_3_2 : CheckEntry := kindEntry "IC.7.3.2" "the exhaust has no adjustable device (adjustable false); otherwise that it needs tools is evidence" "exhaust"
  (fun d => (exhaustOf d).adjustable = some false) "not adjustable" "adjustable, or not given"
def L_IC_7_4 : CheckEntry := declaredEntry "IC.7.4" "no crankcase breather or vacuum device is declared connected to the exhaust" "exhaust"
  fun d => (exhaustOf d).breather = some true ∨ (exhaustOf d).vacuum = some true
def L_IC_7_5_1 : CheckEntry := evidenceEntry "IC.7.5.1" "the car stays below the permitted sound level: evidence from a test"
def L_T_5_4_1 : CheckEntry := declaredEntry "T.5.4.1" "the coolant is not declared other than plain water, or with additives" "coolant"
  fun d => (coolingOf d).coolant = some .other ∨ (coolingOf d).additives = some true
def L_T_5_5_1 : CheckEntry := declaredEntry "T.5.5.1" "the cooling system is not declared unsealed" "cooling system" fun d => (coolingOf d).sealed_ = some false
def L_T_5_6_2_a : CheckEntry := kindEntry "T.5.6.2.a" "the catch cans are steel, aluminum or titanium, which boiling water does not deform; other materials need evidence"
  "catch cans" (fun d => (coolingOf d).canMaterial ∈ [some .steel, some .aluminum, some .titanium]) "metal" "not a listed metal, or not given"
def L_T_5_6_2_c : CheckEntry := fixingEntry "T.5.6.2.c" "the catch cans are held by a bolted bracket (catchCanRetention); ties and tape fail" "catch cans"
  fun d => (coolingOf d).canFixing

/-! ## Scatter shield -/

def L_T_5_2_5 : CheckEntry := numEntry "T.5.2.5" "maxGapMm, the widest gap in the scatter shield, is less than 3" "scatter shield" "mm" (fun d => (shieldOf d).gapMm) fun x => x < 3
def L_T_5_2_7_a : CheckEntry := sysEntry "T.5.2.7.a" "the chain's scatter shield is steel at least 2.66 mm thick" "scatter shield"
  (fun d => (shieldOf d).material = some .steel ∧ Given (shieldOf d).thicknessMm fun t => 133 / 50 ≤ t)
  (fun d => ((shieldOf d).material ≠ none ∧ (shieldOf d).material ≠ some .steel) ∨ Given (shieldOf d).thicknessMm fun t => t < 133 / 50)
  fun d => s!"{if (shieldOf d).material = some .steel then "steel" else "not steel, or not given"}, {optStr (shieldOf d).thicknessMm} mm"
def L_T_5_2_10_c : CheckEntry := numEntry "T.5.2.10.c" "fingerGuardMeshOpeningMm is less than 12" "finger guards" "mm" (fun d => (shieldOf d).meshMm) fun x => x < 12

/-! ## Electrical system -/

def L_IC_8_1 : CheckEntry := declaredEntry "IC.8.1" "the car is not declared without an onboard starter" "starter" fun d => (electricOf d).starter = some false
def L_IC_8_3_1 : CheckEntry := numEntry "IC.8.3.1" "maximumVoltageV is at most 60 (T.9.1.2)" "electrical system" "V" (fun d => (electricOf d).maximumV) fun v => v ≤ 60
def L_IC_9_1_3 : CheckEntry := declaredEntry "IC.9.1.3" "the electrical symbol is not declared missing beside a switch (symbolAdjacent false)" "switch symbols"
  fun d => (electricOf d).masterSymbol = some false ∨ (electricOf d).cockpitSymbol = some false
def L_IC_9_4_2 : CheckEntry := declaredEntry "IC.9.4.2" "the Cockpit Main Switch is not declared obstructed (unobstructed false)" "Cockpit Main Switch"
  fun d => (electricOf d).cockpitUnobstructed = some false
def L_T_9_2_2 : CheckEntry := sysEntry "T.9.2.2" "overcurrentTripA is at most the battery's maximumDischargeA" "battery"
  (fun d => Given (electricOf d).tripA fun t => Given (electricOf d).dischargeA fun m => t ≤ m)
  (fun d => Given (electricOf d).tripA fun t => Given (electricOf d).dischargeA fun m => m < t)
  fun d => s!"trips at {optStr (electricOf d).tripA} A, maximum discharge {optStr (electricOf d).dischargeA} A"
def L_T_9_2_3 : CheckEntry := declaredEntry "T.9.2.3" "the battery's hot terminal is not declared bare (positiveTerminalInsulated false)" "battery"
  fun d => (electricOf d).terminalInsulated = some false
def L_T_9_2_4 : CheckEntry := kindEntry "T.9.2.4" "the battery is not a wet cell, or is not in the driver compartment; otherwise its box needs evidence" "battery"
  (fun d => (electricOf d).wetCell = some false ∨ (electricOf d).inCompartment = some false) "does not apply" "wet cell in the compartment, or not given"
def LeadAcid (d : Design) : Prop := (electricOf d).chemistry = some .leadAcid
instance : DecidablePred LeadAcid := fun d => by unfold LeadAcid; infer_instance
def leadEntry (id stmt : String) : CheckEntry := kindEntry id stmt "battery" LeadAcid "lead acid" "not declared lead acid"
def L_T_9_2_5 : CheckEntry := leadEntry "T.9.2.5" "the battery is lead acid, so the rule for lithium batteries does not apply"
def L_T_9_2_6 : CheckEntry := leadEntry "T.9.2.6" "the battery is lead acid, so the rule for other chemistries does not apply"
def L_T_9_3_1_d : CheckEntry := evidenceEntry "T.9.3.1.d" "the master switch is easily operated from outside the vehicle: evidence"
def L_T_9_3_2_a : CheckEntry := sysEntry "T.9.3.2.a" "the master switch is of the rotary type" "master switch"
  (fun d => (electricOf d).masterType = some .rotary) (fun d => (electricOf d).masterType = some .other)
  fun d => if (electricOf d).masterType = some .rotary then "rotary" else "not rotary, or not given"
def L_T_9_3_2_b : CheckEntry := declaredEntry "T.9.3.2.b" "the master switch is not declared loosely mounted (rigidlyMounted false)" "master switch"
  fun d => (electricOf d).masterRigid = some false
def L_T_9_3_2_c : CheckEntry := sysEntry "T.9.3.2.c" "the master switch key's axis is lateral" "master switch"
  (fun d => (electricOf d).masterAxis = some .lateral) (fun d => (electricOf d).masterAxis ∈ [some .longitudinal, some .vertical])
  fun d => if (electricOf d).masterAxis = some .lateral then "lateral" else "not lateral, or not given"
def L_T_9_3_2_d : CheckEntry := declaredEntry "T.9.3.2.d" "the ON position is not declared unmarked or other than horizontal" "master switch"
  fun d => (electricOf d).onHorizontal = some false ∨ (electricOf d).onMarked = some false
def L_T_9_3_2_e : CheckEntry := declaredEntry "T.9.3.2.e" "the OFF position is not declared unmarked" "master switch" fun d => (electricOf d).offMarked = some false
def L_T_9_4_2 : CheckEntry := declaredEntry "T.9.4.2" "the Inertia Switch is not declared without reset, loosely attached or fixed in place" "Inertia Switch"
  fun d => (electricOf d).inertiaResettable = some false ∨ (electricOf d).inertiaRigid = some false ∨ (electricOf d).inertiaRemovable = some false
def L_T_9_4_3_a : CheckEntry := sysEntry "T.9.4.3.a" "the Inertia Switch trips within triggerG, which lies between 8 g and 11 g" "Inertia Switch"
  (fun d => Given (electricOf d).triggerG fun g => 8 ≤ g.1 ∧ g.1 ≤ g.2 ∧ g.2 ≤ 11)
  (fun d => Given (electricOf d).triggerG fun g => ¬(8 ≤ g.1 ∧ g.1 ≤ g.2 ∧ g.2 ≤ 11))
  fun d => match (electricOf d).triggerG with
    | some g => s!"{fmt3 g.1} g to {fmt3 g.2} g" | none => "not given"

/-! ## Firewall -/

def L_T_1_8_3_a : CheckEntry := declaredEntry "T.1.8.3.a" "the firewall is not declared permeable, flexible or flammable" "firewall"
  fun d => (firewallOf d).permeable = some true ∨ (firewallOf d).rigid = some false ∨ (firewallOf d).nonflammable = some false
def L_T_1_8_4_a : CheckEntry := leadEntry "T.1.8.4.a" "the battery is lead acid, so the rule for lithium batteries does not apply"
def L_T_1_8_4_b : CheckEntry := leadEntry "T.1.8.4.b" "the battery is lead acid, so the rule for lithium batteries does not apply"
def L_T_1_8_6_b : CheckEntry := declaredEntry "T.1.8.6.b" "the firewall's panels are not declared without overlap or unsealed (panelOverlapMm 0, jointsSealed false)" "firewall"
  fun d => (firewallOf d).jointsSealed = some false ∨ Given (firewallOf d).overlapMm fun x => x ≤ 0
def L_T_1_8_6_c : CheckEntry := declaredEntry "T.1.8.6.c" "the firewall's seals are not declared stressed" "firewall" fun d => (firewallOf d).sealStressed = some true

def powertrainChecks : List CheckEntry := [
  L_IC_2_3_1, L_IC_2_3_2, L_IC_2_3_3_a, L_IC_2_3_3_b, L_IC_2_4_4, L_IC_2_4_5, L_IC_2_4_6, L_IC_2_5_1, L_IC_2_5_2, L_IC_2_5_3, L_IC_2_5_4,
  L_IC_2_6, L_IC_3_3_2, L_IC_3_3_3, L_IC_5_2_1_a, L_IC_5_2_1_b, L_IC_5_2_1_c, L_IC_5_3_1_b, L_IC_5_3_2, L_IC_5_3_4, L_IC_5_3_5,
  L_IC_5_4_4_a, L_IC_5_4_4_b, L_IC_5_4_4_c, L_IC_5_4_5, L_IC_5_4_6, L_IC_5_4_7, L_IC_5_4_8, L_IC_6_1, L_IC_6_1_2_b, L_IC_6_1_2_c,
  L_IC_7_2_4, L_IC_7_3_2, L_IC_7_4, L_IC_7_5_1, L_T_5_4_1, L_T_5_5_1, L_T_5_6_2_a, L_T_5_6_2_c, L_T_5_2_5, L_T_5_2_7_a, L_T_5_2_10_c,
  L_IC_8_1, L_IC_8_3_1, L_IC_9_1_3, L_IC_9_4_2, L_T_9_2_2, L_T_9_2_3, L_T_9_2_4, L_T_9_2_5, L_T_9_2_6, L_T_9_3_1_d, L_T_9_3_2_a,
  L_T_9_3_2_b, L_T_9_3_2_c, L_T_9_3_2_d, L_T_9_3_2_e, L_T_9_4_2, L_T_9_4_3_a, L_T_1_8_3_a, L_T_1_8_4_a, L_T_1_8_4_b, L_T_1_8_6_b, L_T_1_8_6_c]

end Fsae
