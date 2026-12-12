import Chassis.Rules.Jacking

/-!
# T.2.5.4.b lap belt position at the seat bottom (should)

Reading (recommended; template geometry, lap belt reading (i)):

* Seat bottom: the line z = hip.z − 100 that the template's hip circle (radius
  100) sits on.
* Seat back: the line tangent to the rear of the hip and shoulder circles (both
  radius 100), i.e. the hip–shoulder line moved 100 rearward. With
  b = shoulder − hip (b_z > 0), it meets the seat bottom at
  x_J = hip.x − 100 · (b_x + |b|) / b_z.
* Lap belt centreline: the line from each lap belt anchor to the hip centre; it
  crosses the seat bottom at x_B.
* With an Upright Driving Position, 0 ≤ x_B − x_J ≤ 75 for every anchor; with a
  Reclined one the rule does not apply. Decided exactly (|b| compared by squares).
-/

namespace Chassis

def seatBottomZ (t : DriverTemplate) : Rat := t.hip.z - 100

/-- x where the anchor-to-hip line crosses the seat bottom. -/
def lapCrossX (t : DriverTemplate) (a : Vec3) : Rat :=
  a.x + (seatBottomZ t - a.z) / (t.hip.z - a.z) * (t.hip.x - a.x)

/-- x_B − x_J without the irrational part: x_B − x_J = lapDelta + 100 |b| / b_z. -/
def lapDelta (t : DriverTemplate) (a : Vec3) : Rat :=
  lapCrossX t a - t.hip.x + 100 * (backVec t).1 / (backVec t).2

def backL2 (t : DriverTemplate) : Rat := (backVec t).1 ^ 2 + (backVec t).2 ^ 2

/-- 0 ≤ lapDelta + 100 |b| / b_z ≤ 75, for b_z > 0: −Δ b_z ≤ 100 |b| ≤ (75 − Δ) b_z. -/
def junctionOK (t : DriverTemplate) (a : Vec3) : Bool :=
  let Δ := lapDelta t a
  let c := -Δ * (backVec t).2
  let e := (75 - Δ) * (backVec t).2
  decide (c ≤ 0 ∨ c ^ 2 ≤ 10000 * backL2 t) && decide (0 ≤ e ∧ 10000 * backL2 t ≤ e ^ 2)

/-- The data the reading needs: back rising (b_z > 0) and no anchor level with the hip. -/
def junctionWellPosed (d : Design) (t : DriverTemplate) : Bool :=
  decide (0 < (backVec t).2) && (lapAnchors d).all fun a => decide (t.hip.z ≠ a.at_.z)

def T_2_5_4_b : CheckEntry where
  id := "T.2.5.4.b"
  statement := "with an Upright Driving Position, each lap belt centreline (anchor to hip centre) crosses the seat " ++
    "bottom (z = hip − 100) 0–75 mm forward of where the seat back (tangent to the rear of the hip and shoulder " ++
    "circles) meets it (a 'should')"
  decide d := match d.driverTemplate with
    | none => .unknown
    | some t =>
      if !nondegenerate (backVec t) || (lapAnchors d).isEmpty then .unknown
      else if isUpright t then
        (if junctionWellPosed d t then Tri.ofBool ((lapAnchors d).all fun a => junctionOK t a.at_) else .unknown)
      else .yes
  explain d := match d.driverTemplate with
    | none => [{ subject := "lap belt", verdict := .unknown, detail := "no driver template" }]
    | some t =>
      if (lapAnchors d).isEmpty then
        [{ subject := "lap belt", verdict := .unknown, detail := "no point tagged lapBeltAnchor" }]
      else if !isUpright t then
        [{ subject := "seat back", verdict := .yes, detail := "Reclined Driving Position: T.2.5.4 does not apply" }]
      else if !junctionWellPosed d t then
        [{ subject := "lap belt", verdict := .unknown,
           detail := "needs the shoulder above the hip and no anchor level with the hip centre" }]
      else (lapAnchors d).map fun a =>
        let b := backVec t
        let xJ := ratF t.hip.x - 100 * (ratF b.1 + Float.sqrt (ratF (backL2 t))) / ratF b.2
        let off := ratF (lapCrossX t a.at_) - xJ
        { subject := a.name, verdict := Tri.ofBool (junctionOK t a.at_),
          detail := s!"crosses the seat bottom about {fmtF3 off} mm forward of the seat back junction (0 to 75)",
          value := some off, bound := some (.within 0 75), unit := "mm" }

end Chassis
