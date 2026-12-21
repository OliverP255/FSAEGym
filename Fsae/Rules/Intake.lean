import Chassis.Rules.Steering

/-!
# IC.2.4 intake restrictor and IC.3.1.1 throttle, from the declared intake components

Each part tagged airIntake may say what it is (`intakeComponent`) and where it sits along the
airflow (`flowOrder`, larger is further downstream). The restrictor gives its throat diameter
(`innerDiameterMm`) and the fuel it is sized for (`fuel`). The checks read these declarations; the
location rules (IC.1.2, IC.2.2.2) are checked from the geometry elsewhere.
-/

namespace Chassis

def intakeParts (d : Design) : List Part := partsWith d .airIntake

def intakeOf (d : Design) (c : IntakeComponent) : List Part :=
  (intakeParts d).filter (·.intakeComponent == some c)

/-- Some intake part says what it is. -/
def intakeDeclared (d : Design) : Bool := (intakeParts d).any (·.intakeComponent.isSome)

/-- Throttle bodies and carburetors. -/
def throttles (d : Design) : List Part := intakeOf d .throttleBody ++ intakeOf d .carburetor

def boosted (d : Design) : Bool := !(intakeOf d .compressor).isEmpty

/-- `a` is strictly upstream of `b`: both have a flow order and `a`'s is smaller. -/
def upstream (a b : Part) : Bool :=
  match a.flowOrder, b.flowOrder with
  | some x, some y => decide (x < y)
  | _, _ => false

def allBefore (as bs : List Part) : Bool := as.all fun a => bs.all fun b => upstream a b

def orderStr (p : Part) : String :=
  s!"{p.name} ({(p.intakeComponent.map fun c => (reprStr c).replace "Chassis.IntakeComponent." "").getD "?"}, " ++
    s!"flow order {(p.flowOrder.map fmt3).getD "missing"})"

/-! ## IC.2.4.1 a single restrictor -/

def IC_2_4_1 : CheckEntry where
  id := "IC.2.4.1"
  statement := "exactly one airIntake part is declared intakeComponent restrictor (all airflow passing through " ++
    "it, and its being circular, need evidence)"
  decide d := if !intakeDeclared d then .unknown
    else if (intakeOf d .restrictor).length = 1 then .unknown else .no
  explain d :=
    if !intakeDeclared d then
      [{ subject := "intake", verdict := .unknown, detail := "no airIntake part declares its intakeComponent" }]
    else
      let n := (intakeOf d .restrictor).length
      [{ subject := "restrictors", verdict := if n = 1 then .unknown else .no,
         detail := s!"{n} declared" ++ (if n = 1 then "" else " (exactly one required)") }]

/-! ## IC.2.4.2 the sequence of components -/

/-- Naturally aspirated: throttle, restrictor, engine. Boosted: restrictor, compressor, throttle,
engine. -/
def sequenceOK (d : Design) : Bool :=
  if boosted d then allBefore (intakeOf d .restrictor) (intakeOf d .compressor) &&
    allBefore (intakeOf d .compressor) (throttles d)
  else allBefore (throttles d) (intakeOf d .restrictor)

def sequenceParts (d : Design) : List Part := intakeOf d .restrictor ++ throttles d ++ intakeOf d .compressor

def IC_2_4_2 : CheckEntry where
  id := "IC.2.4.2"
  statement := "by the declared flow order: without a compressor every throttle body or carburetor is upstream of " ++
    "every restrictor; with one, every restrictor is upstream of every compressor and every compressor upstream " ++
    "of every throttle body or carburetor"
  decide d :=
    if (intakeOf d .restrictor).isEmpty || (throttles d).isEmpty ||
        !(sequenceParts d).all (·.flowOrder.isSome) then .unknown
    else Tri.ofBool (sequenceOK d)
  explain d :=
    if (intakeOf d .restrictor).isEmpty || (throttles d).isEmpty then
      [{ subject := "intake", verdict := .unknown,
         detail := "needs a restrictor and a throttle body or carburetor among the airIntake parts" }]
    else if !(sequenceParts d).all (·.flowOrder.isSome) then
      [{ subject := "intake", verdict := .unknown,
         detail := "every restrictor, compressor, throttle body and carburetor needs a flowOrder" }]
    else
      [{ subject := if boosted d then "sequence (boosted)" else "sequence (naturally aspirated)",
         verdict := Tri.ofBool (sequenceOK d),
         detail := ", ".intercalate (((sequenceParts d).mergeSort fun a b =>
           decide ((a.flowOrder.getD 0) ≤ (b.flowOrder.getD 0))).map orderStr) }]

/-! ## IC.2.4.3 restrictor diameter -/

/-- The largest diameter allowed for the declared fuel; with no fuel declared, the smaller (E85) one. -/
def restrictorLimit : Option FuelType → Rat
  | some .gasoline => 20
  | some .e85 => 19
  | none => 19

def restrictorTri (p : Part) : Tri :=
  match p.innerDiameterMm with
  | none => .unknown
  | some dia =>
    if dia ≤ restrictorLimit p.fuel then .yes
    else if p.fuel.isSome || 20 < dia then .no else .unknown

def IC_2_4_3 : CheckEntry where
  id := "IC.2.4.3"
  statement := "every declared restrictor's innerDiameterMm is at most 20.0 mm for gasoline and 19.0 mm for E85 " ++
    "(its declared fuel; with no fuel declared, 19.0 mm)"
  decide d := if (intakeOf d .restrictor).isEmpty then .unknown else Tri.all (intakeOf d .restrictor) restrictorTri
  explain d := match intakeOf d .restrictor with
    | [] => [{ subject := "restrictor", verdict := .unknown, detail := "no airIntake part is declared a restrictor" }]
    | rs => rs.map fun p =>
      { subject := p.name, verdict := restrictorTri p,
        detail := match p.innerDiameterMm with
          | none => "no innerDiameterMm"
          | some dia => s!"{fmt3 dia} mm, limit {fmt3 (restrictorLimit p.fuel)} mm" ++
              (if p.fuel.isNone then " (no fuel declared)" else ""),
        value := p.innerDiameterMm.map ratF, bound := some (.atMost (ratF (restrictorLimit p.fuel))), unit := "mm" }

/-! ## IC.3.1.1 throttle -/

def throttleOK (d : Design) : Bool :=
  !(throttles d).isEmpty && !(boosted d && !(intakeOf d .carburetor).isEmpty)

def IC_3_1_1 : CheckEntry where
  id := "IC.3.1.1"
  statement := "some airIntake part is declared a throttle body or carburetor, and with a compressor none is a " ++
    "carburetor"
  decide d := if !intakeDeclared d then .unknown else Tri.ofBool (throttleOK d)
  explain d :=
    if !intakeDeclared d then
      [{ subject := "intake", verdict := .unknown, detail := "no airIntake part declares its intakeComponent" }]
    else
      [{ subject := "throttle", verdict := Tri.ofBool (throttleOK d),
         detail := s!"{(intakeOf d .throttleBody).length} throttle body, {(intakeOf d .carburetor).length} " ++
           s!"carburetor, {(intakeOf d .compressor).length} compressor declared" }]

end Chassis
