import Chassis.Catalogue
import Lean.Data.Json

/-!
# Per-rule report

Combines the formal checks with the catalogue into one status per rule id:

* pass / fail: every reading agrees (each verdict is backed by a proof);
* depends on interpretation: some readings pass, some fail;
* undetermined: a check could not decide (a value within ~10⁻¹² of a limit,
  missing data, or geometry not formalised yet; the findings say which);
* warning: a "should" rule is not met (does not affect the exit code);
* needs evidence / not yet formalised / not applicable / information: from the catalogue.
-/

open Lean

namespace Chassis

inductive RuleStatus where
  | pass | fail | interpretation | undetermined | warning
  | needsEvidence | notYetFormalised | notApplicable | information | seeSubRules
  deriving DecidableEq, Repr, Inhabited

def RuleStatus.label : RuleStatus → String
  | .pass => "pass" | .fail => "FAIL" | .interpretation => "depends on interpretation"
  | .undetermined => "undetermined" | .warning => "warning (should)"
  | .needsEvidence => "needs evidence" | .notYetFormalised => "not yet formalised"
  | .notApplicable => "not applicable" | .information => "information" | .seeSubRules => "see sub-rules"

def RuleStatus.key : RuleStatus → String
  | .pass => "pass" | .fail => "fail" | .interpretation => "depends_on_interpretation"
  | .undetermined => "undetermined" | .warning => "warning"
  | .needsEvidence => "needs_evidence" | .notYetFormalised => "not_yet_formalised"
  | .notApplicable => "not_applicable" | .information => "information" | .seeSubRules => "see_sub_rules"

structure ReadingResult where
  entry : CheckEntry
  verdict : Tri
  findings : List Finding

structure RuleResult where
  id : String
  text : String
  status : RuleStatus
  note : String
  readings : List ReadingResult

def combine (rs : List ReadingResult) : RuleStatus :=
  let must := rs.filter (·.entry.modality == .must)
  let should := rs.filter (·.entry.modality == .should)
  let vs := must.map (·.verdict)
  let base :=
    if vs.isEmpty then RuleStatus.pass
    else if vs.all (· == .yes) then .pass
    else if vs.all (· == .no) then .fail
    else if vs.any (· == .yes) && vs.any (· == .no) then .interpretation
    else if vs.any (· == .no) && !vs.any (· == .yes) && vs.any (· == .unknown) then .undetermined
    else .undetermined
  if base == .pass && should.any (·.verdict == .no) then .warning else base

def evaluateRule (d : Design) (id : String) : RuleResult :=
  let checks := allChecks.filter (·.id == id)
  let text := ruleText id
  if !checks.isEmpty then
    let rs := checks.map fun c => { entry := c, verdict := c.decide d, findings := c.explain d }
    { id, text, status := combine rs, note := "", readings := rs }
  else match rowFor id with
    | some r =>
      let st := match r.status with
        | .needsEvidence => RuleStatus.needsEvidence | .notYetFormalised => .notYetFormalised
        | .notApplicable => .notApplicable | .information => .information
      { id, text, status := st, note := r.note, readings := [] }
    | none =>
      if hasChildren id then { id, text, status := .seeSubRules, note := "", readings := [] }
      else { id, text, status := .notYetFormalised, note := "", readings := [] }

def evaluate (d : Design) : List RuleResult :=
  (ruleTexts.map (·.1)).filter inScope |>.map (evaluateRule d)

/-! ## Text -/

def findingLine (f : Finding) : String := s!"      [{triMsg f.verdict}] {f.subject}: {f.detail}"

def renderRule (r : RuleResult) (verbose : Bool) : List String :=
  let head := s!"{r.status.label.toUpper} {r.id}" ++ (if r.note.isEmpty then "" else s!" ({r.note})")
  let text := if verbose || r.status == .fail || r.status == .interpretation || r.status == .undetermined
    then [s!"    rule: {r.text}"] else []
  let readings := r.readings.flatMap fun rr =>
    [s!"    reading{if rr.entry.reading.isEmpty then "" else s!" '{rr.entry.reading}'"}: {rr.entry.statement} -> {triMsg rr.verdict}"] ++
    (if verbose || rr.verdict != .yes then rr.findings.filter (fun f => verbose || f.verdict != .yes) |>.map findingLine else [])
  [head] ++ text ++ readings

def counts (rs : List RuleResult) (st : RuleStatus) : Nat := (rs.filter (·.status == st)).length

def renderText (rs : List RuleResult) (verbose : Bool) : String :=
  let order := [RuleStatus.fail, .interpretation, .undetermined, .warning, .pass, .needsEvidence,
    .notYetFormalised, .notApplicable, .information, .seeSubRules]
  let summary := s!"{rs.length} rules in F.3, F.5, F.6 and V.1: " ++
    ", ".intercalate (order.filterMap fun st =>
      let n := counts rs st
      if n == 0 then none else some s!"{n} {st.label}")
  let shown := if verbose then order else [.fail, .interpretation, .undetermined, .warning, .pass]
  let body := shown.flatMap fun st => (rs.filter (·.status == st)).flatMap fun r =>
    renderRule r (verbose || st != .pass)
  "\n".intercalate ([summary, ""] ++ body ++
    (if verbose then [] else ["", "(needs-evidence, not-yet-formalised and information rules hidden; use --all)"]))

/-! ## JSON -/

def floatJ (f : Float) : Json :=
  match JsonNumber.fromFloat? f with
  | .inr n => Json.num n
  | .inl _ => Json.null

def findingJ (f : Finding) : Json :=
  Json.mkObj ([("subject", Json.str f.subject), ("verdict", Json.str f.verdict.toString),
    ("detail", Json.str f.detail)] ++
    (match f.value with | some v => [("value", floatJ v)] | none => []) ++
    (match f.limit with | some v => [("limit", floatJ v)] | none => []))

def ruleJ (r : RuleResult) : Json :=
  Json.mkObj [("id", Json.str r.id), ("status", Json.str r.status.key), ("note", Json.str r.note),
    ("text", Json.str r.text),
    ("readings", Json.arr (r.readings.map fun rr => Json.mkObj [
      ("reading", Json.str rr.entry.reading), ("modality", Json.str (if rr.entry.modality == .must then "must" else "should")),
      ("statement", Json.str rr.entry.statement), ("verdict", Json.str rr.verdict.toString),
      ("findings", Json.arr (rr.findings.map findingJ).toArray)]).toArray)]

def renderJson (rs : List RuleResult) : Json :=
  Json.mkObj [("format", Json.str "fsae-chassis-check"), ("formatVersion", Json.num 1),
    ("summary", Json.mkObj ([RuleStatus.pass, .fail, .interpretation, .undetermined, .warning, .needsEvidence,
      .notYetFormalised, .notApplicable, .information, .seeSubRules].map fun st => (st.key, Json.num (counts rs st)))),
    ("rules", Json.arr (rs.map ruleJ).toArray)]

end Chassis
