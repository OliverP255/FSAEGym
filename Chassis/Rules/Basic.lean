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

/-- One observation behind a verdict, e.g. one tube that passes or fails. -/
structure Finding where
  subject : String
  verdict : Tri
  detail : String
  /-- Measured value, if the rule compares a number with a limit (for JSON). -/
  value : Option Float := none
  limit : Option Float := none
  deriving Repr, Inhabited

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
