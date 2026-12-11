import Chassis.Rules.Harness

/-!
# T.3.1 brake system geometry

Readings: T.3.1.9 "the lower surface of the chassis" is the lowest point of
the structural tubes' surface; every brake part drawn (master cylinders,
reservoirs, pedal box) must be no lower. T.3.1.3/T.3.1.4 (structure only):
a master cylinder and a reservoir tagged for each of the front and rear
circuits; an OEM-style single reservoir and the circuits' independence need
evidence. Statements and proofs: `ChassisProofs/Rules/Brakes.lean`.
-/

namespace Chassis

def brakeParts (d : Design) : List Part :=
  d.parts.filter fun p => p.role == .brakeMasterCylinder || p.role == .brakeReservoir || p.role == .pedalBox

def T_3_1_9 : CheckEntry where
  id := "T.3.1.9"
  statement := "every brake system part drawn (master cylinders, reservoirs, pedal box) is no lower than the " ++
    "lowest point of the structural tubes' surface (the chassis's lower surface)"
  decide d := if (structural d).isEmpty || (brakeParts d).isEmpty then .unknown
    else Tri.all (brakeParts d) fun p => Interval.leTri (bottomI d (structural d)) p.min.z
  explain d :=
    if (structural d).isEmpty then [{ subject := "chassis", verdict := .unknown, detail := "no structural tubes" }]
    else if (brakeParts d).isEmpty then
      [{ subject := "brakes", verdict := .unknown, detail := "no part tagged as a brake part or pedal box" }]
    else
      let L := bottomI d (structural d)
      (brakeParts d).map fun p =>
        { subject := p.name, verdict := Interval.leTri L p.min.z,
          detail := s!"lowest point z = {fmt3 p.min.z}, chassis lower surface z = {fmtI L} (must be no lower)",
          value := some (ratF (p.min.z - L.mid)), bound := some (.atLeast 0), unit := "mm" }

def HasCircuit (d : Design) (r : PartRole) (c : BrakeCircuit) : Prop :=
  ∃ p ∈ d.parts, p.role = r ∧ p.circuit = some c

instance (d : Design) (r : PartRole) (c : BrakeCircuit) : Decidable (HasCircuit d r c) := by
  unfold HasCircuit; infer_instance

def circuitFindings (d : Design) (r : PartRole) (what : String) : List Finding :=
  [BrakeCircuit.front, .rear].map fun c =>
    let name := if c == .front then "front" else "rear"
    { subject := s!"{name} circuit", verdict := Tri.ofBool (decide (HasCircuit d r c)),
      detail := if decide (HasCircuit d r c) then s!"has its own {what}" else s!"no {what} tagged circuit {name}" }

def T_3_1_3 : CheckEntry where
  id := "T.3.1.3"
  statement := "the brake system has two hydraulic circuits: a master cylinder tagged for the front circuit and " ++
    "one for the rear (their independence needs evidence)"
  decide d := if (d.parts.filter (·.role == .brakeMasterCylinder)).isEmpty then .unknown
    else Tri.ofBool (decide (HasCircuit d .brakeMasterCylinder .front ∧ HasCircuit d .brakeMasterCylinder .rear))
  explain d := circuitFindings d .brakeMasterCylinder "master cylinder"

def T_3_1_4 : CheckEntry where
  id := "T.3.1.4"
  statement := "each hydraulic circuit has its own reservoir: a brake reservoir tagged for the front circuit and " ++
    "one for the rear (an OEM-style single reservoir needs evidence)"
  decide d := if (d.parts.filter (·.role == .brakeReservoir)).isEmpty then .unknown
    else (Tri.ofBool (decide (HasCircuit d .brakeReservoir .front ∧ HasCircuit d .brakeReservoir .rear))).softenNo true
  explain d := circuitFindings d .brakeReservoir "reservoir"

end Chassis
