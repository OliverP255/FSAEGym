import Chassis.Design
import Chassis.WellFormed
import Chassis.Exact.Tri
import Chassis.Exact.Interval

/-!
# Rule checks: shared types

A `CheckEntry` is one formal reading of one rule: a three-valued decision
procedure plus human-readable findings. Its correctness (`yes` ⇒ the rule's
statement over ℝ holds, `no` ⇒ it fails) is proved in `ChassisProofs`, and
`ChassisProofs/Verified.lean` checks that every entry in `allChecks` has such a
proof. The findings are for people and play no part in the verdict.
-/

namespace Chassis

inductive Modality where
  | must | should
  deriving DecidableEq, Repr, Inhabited

/-- Which side of a limit passes. For margins in reports only; verdicts never use it. -/
inductive Bound where
  /-- `value ≥ limit` passes. -/
  | atLeast (limit : Float)
  /-- `value ≤ limit` passes. -/
  | atMost (limit : Float)
  /-- `value < limit` passes. -/
  | below (limit : Float)
  /-- `value > limit` passes. -/
  | above (limit : Float)
  /-- `lo ≤ value ≤ hi` passes. -/
  | within (lo hi : Float)
  deriving Repr, Inhabited

/-- Signed distance from `v` to the bound: positive on the passing side. -/
def Bound.margin (b : Bound) (v : Float) : Float :=
  match b with
  | .atLeast l => v - l
  | .atMost l => l - v
  | .below l => l - v
  | .above l => v - l
  | .within lo hi => min (v - lo) (hi - v)

/-- One observation behind a verdict, e.g. one tube that passes or fails. -/
structure Finding where
  subject : String
  verdict : Tri
  detail : String
  /-- Measured value, if the rule compares a number with a limit (for JSON). -/
  value : Option Float := none
  /-- The limit the value is compared with, and which side passes. -/
  bound : Option Bound := none
  /-- Set only when the margin is not `bound.margin value`, e.g. a zone whose
  lower and upper ends are measured at different points. -/
  marginOverride : Option Float := none
  /-- Unit of `value` and the margin: "mm", "deg", or "" for a ratio. -/
  unit : String := ""
  deriving Repr, Inhabited

/-- Signed distance to the limit, in the value's unit: positive means the
finding passes by that much, negative that it fails by that much. Measured with
floats from the checker's exact or interval values; for reading, not deciding. -/
def Finding.margin (f : Finding) : Option Float :=
  match f.marginOverride with
  | some m => some m
  | none => match f.value, f.bound with
    | some v, some b => some (b.margin v)
    | _, _ => none

structure CheckEntry where
  id : String
  /-- Empty for an unambiguous rule; otherwise the name of this reading. -/
  reading : String := ""
  modality : Modality := .must
  /-- The formal reading in one line of plain English. -/
  statement : String
  decide : Design → Tri
  explain : Design → List Finding

/-! ## Helpers used by many rules -/

def ratF (q : Rat) : Float := ratToFloat q

/-- A rational rounded to 3 decimal places, for messages. -/
def fmt3 (q : Rat) : String :=
  let neg := q < 0
  let a := if neg then -q else q
  let n := (a * 1000 + 1 / 2).floor.toNat
  let whole := n / 1000
  let frac := n % 1000
  let fracS := toString frac
  let pad := String.ofList (List.replicate (3 - fracS.length) '0')
  (if neg && n != 0 then "-" else "") ++ toString whole ++ "." ++ pad ++ fracS

/-- A float rounded to 3 decimal places, for messages. -/
def fmtF3 (v : Float) : String :=
  let q : Rat := ((Float.abs v * 1000).round.toUInt64.toNat : Nat) / (1000 : Rat)
  fmt3 (if v < 0 then -q else q)

/-- An interval as one number when both ends round the same, else lo..hi. -/
def fmtI (I : Interval) : String :=
  if fmt3 I.lo == fmt3 I.hi then fmt3 I.lo else s!"{fmt3 I.lo}..{fmt3 I.hi}"

def Design.withRole (d : Design) (r : Role) : List Member :=
  d.members.filter (·.role == r)

def Design.withRoles (d : Design) (rs : List Role) : List Member :=
  d.members.filter (fun m => rs.contains m.role)

def Member.hasArc (m : Member) : Bool :=
  m.segments.any (fun s => match s with | .arc .. => true | _ => false)

def Member.isStructural (m : Member) : Bool := m.role != .nonStructural

end Chassis
