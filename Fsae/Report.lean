import Fsae.Catalogue
import Fsae.Idealise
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

Every rule is first checked on the design exactly as exported. If input
assumption A-LATERAL-PLANE (`Fsae/Idealise.lean`) moves any bend, every rule
is checked again on the idealised design. A rule whose verdicts change is
reported from the idealised design, marked as depending on A-LATERAL-PLANE, and
shows its as-exported status as well. Every other rule is reported as exported,
so an unmarked result is a proof about the exported geometry itself.
`--strict` skips the idealisation.
-/

open Lean

namespace Fsae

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
  /-- Input assumptions this result depends on. Empty means it holds for the
  design as exported. -/
  assumptions : List String := []
  /-- The status on the design as exported, when the result depends on an assumption. -/
  asExported : Option RuleStatus := none
  /-- With `--parts`: the parts this rule reads that are not the exact part, by kind. -/
  parts : List (String × List String) := []

def combine (rs : List ReadingResult) : RuleStatus :=
  let must := rs.filter (·.entry.modality == .must)
  let should := rs.filter (·.entry.modality == .should)
  let vs := must.map (·.verdict)
  let base :=
    if vs.isEmpty then
      -- only should readings: pass only when every one passes
      (if should.all (·.verdict == .yes) then RuleStatus.pass
       else if should.any (·.verdict == .no) then .warning else .undetermined)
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

/-- One run of the checker: the rule results plus what the input assumptions did. -/
structure Run where
  strict : Bool
  /-- Hoops A-FRONT-PLANE moves onto a front-view plane (or would, in strict mode). -/
  frontMoves : List FrontMove
  /-- Bends A-LATERAL-PLANE moves (or would move, in strict mode), after A-FRONT-PLANE and A-LEVEL-TUBE. -/
  moves : List BendMove
  /-- Heights A-LEVEL-TUBE levels tubes to (or would, in strict mode), after A-FRONT-PLANE. -/
  levelMoves : List LevelMove := []
  /-- Applied: not strict, some bend moves, and the idealised design is still well-formed. -/
  applied : Bool
  /-- Why the idealised design was not used, if it is not well-formed. -/
  rejected : List String
  rules : List RuleResult
  /-- What the rules cover, for the summary line. -/
  scope : String := "F.3, F.5, F.6 and V.1"
  /-- Named input assumptions that move no geometry, as (id, statement); applied
  unless strict. A result that uses one lists it in `assumptions`. -/
  notes : List (String × String) := []

def verdictsOf (r : RuleResult) : List Tri := r.readings.map (·.verdict)

/-- Use the idealised result only for rules whose verdicts it changes, marked
with the assumptions that moved anything. -/
def mergeIdealised (ids : List String) (lit ideal : List RuleResult) : List RuleResult :=
  (lit.zip ideal).map fun (r, r') =>
    if verdictsOf r == verdictsOf r' then r
    else { r' with assumptions := ids, asExported := some r.status }

def Run.ids (run : Run) : List String :=
  (if run.frontMoves.isEmpty then [] else [frontPlaneId]) ++ (if run.levelMoves.isEmpty then [] else [levelTubeId]) ++
    (if run.moves.isEmpty then [] else [lateralPlaneId])

def evaluateRun (d : Design) (strict : Bool) : Run :=
  let frontMoves := frontMoves d
  let levelMoves := levelMoves (frontSnapHoops d)
  let moves := bendMoves (levelSnap (frontSnapHoops d))
  let lit := evaluate d
  let base : Run := { strict, frontMoves, moves, levelMoves, applied := false, rejected := [], rules := lit }
  if strict || (moves.isEmpty && frontMoves.isEmpty && levelMoves.isEmpty) then base
  else
    let d' := idealise d
    let errs := diagnose d'
    if !errs.isEmpty then { base with rejected := errs }
    else { base with applied := true, rules := mergeIdealised base.ids lit (evaluate d') }

/-! ## Text -/

def findingLine (f : Finding) : String := s!"      [{triMsg f.verdict}] {f.subject}: {f.detail}"

def assumptionTag (r : RuleResult) : String :=
  if r.assumptions.isEmpty then "" else
    s!" [under {", ".intercalate r.assumptions}; as exported: " ++
    s!"{(r.asExported.map (·.label)).getD "?"}]"

def renderRule (r : RuleResult) (verbose : Bool) : List String :=
  let head := s!"{r.status.label.toUpper} {r.id}" ++ assumptionTag r ++
    (if r.note.isEmpty then "" else s!" ({r.note})")
  let text := if verbose || r.status == .fail || r.status == .interpretation || r.status == .undetermined
    then [s!"    rule: {r.text}"] else []
  let readings := r.readings.flatMap fun rr =>
    [s!"    reading{if rr.entry.reading.isEmpty then "" else s!" '{rr.entry.reading}'"}: {rr.entry.statement} -> {triMsg rr.verdict}"] ++
    (if verbose || rr.verdict != .yes then rr.findings.filter (fun f => verbose || f.verdict != .yes) |>.map findingLine else [])
  let parts := r.parts.map fun (k, ns) =>
    let what := if k == "boxOnly" then "no real part, layout box read" else if k == "standIn" then "stand-in for the real part" else "simplified shape"
    s!"    parts, {what}: " ++ ", ".intercalate (ns.take 6) ++ (if ns.length > 6 then s!" and {ns.length - 6} more" else "")
  [head] ++ text ++ readings ++ parts

def counts (rs : List RuleResult) (st : RuleStatus) : Nat := (rs.filter (·.status == st)).length

def maxMoved2 (ms : List BendMove) : Rat := ms.foldl (fun acc b => if acc < b.moved2 then b.moved2 else acc) 0

def movesList (ms : List BendMove) : String :=
  ", ".intercalate (ms.map fun b => s!"{b.label} {fmtSqrtSci b.moved2} mm")

def frontLine (fm : FrontMove) : String :=
  s!"{fm.role.toString} {fm.points} point(s) moved onto x = {fmt3 fm.x} (at most {fmtSqrtSci fm.moved2} mm)"

/-- What the input assumptions did, for the top of the text report. -/
def levelLine (lm : LevelMove) : String :=
  s!"{lm.nodes} node(s) moved to z = {fmt3 lm.z} (at most {fmtSqrtSci lm.moved2} mm)"

def assumptionLines (run : Run) : List String :=
  let ms := run.moves
  let fs := run.frontMoves
  let ls := run.levelMoves
  if ms.isEmpty && fs.isEmpty && ls.isEmpty then [] else
    let ids := ", ".intercalate run.ids
    let plural := if run.ids.length > 1 then "s" else ""
    let k := (run.rules.filter (!·.assumptions.isEmpty)).length
    let front := if fs.isEmpty then [] else
      [s!"  {frontPlaneId}: " ++ "; ".intercalate (fs.map frontLine) ++
        " (every point of the hoop was within 1e-9 mm of that front-view plane)."]
    let level := if ls.isEmpty then [] else
      [s!"  {levelTubeId}: " ++ "; ".intercalate (ls.map levelLine) ++
        " (straight structural tubes whose ends were within 1e-9 mm in height)."]
    let lateral := if ms.isEmpty then [] else
      let n := ms.length
      let bends := if n == 1 then "1 bend is" else s!"{n} bends are"
      let its := if n == 1 then "its" else "their"
      [s!"  {lateralPlaneId}: {bends} within 1e-9 mm of a plane through {its} ends that contains the lateral " ++
        s!"direction (at most {fmtSqrtSci (maxMoved2 ms)} mm off): {movesList ms}."]
    let head :=
      if run.applied then
        s!"Assumption{plural} {ids} applied: {k} rule(s) change verdict and are marked [under ...]; every other " ++
        "result is for the design as exported. --strict turns this off."
      else if run.strict then s!"Strict mode: {ids} not applied; every result is for the design as exported."
      else s!"{ids} not applied: the moved design would be ill-formed ({"; ".intercalate run.rejected})."
    [head] ++ front ++ level ++ lateral ++ [""]

def noteLines (run : Run) : List String :=
  run.notes.flatMap fun (id, st) =>
    let k := (run.rules.filter (·.assumptions.contains id)).length
    if run.strict then [s!"Strict mode: {id} not applied; every result is for the input as given.", ""]
    else [s!"Assumption {id} applied: {k} rule(s) depend on it and are marked [under {id}]. --strict turns " ++
      "this off.", s!"  {id}: {st}.", ""]

def renderText (run : Run) (verbose : Bool) : String :=
  let rs := run.rules
  let order := [RuleStatus.fail, .interpretation, .undetermined, .warning, .pass, .needsEvidence,
    .notYetFormalised, .notApplicable, .information, .seeSubRules]
  let summary := s!"{rs.length} rules in {run.scope}: " ++
    ", ".intercalate (order.filterMap fun st =>
      let n := counts rs st
      if n == 0 then none else some s!"{n} {st.label}")
  let shown := if verbose then order else [.fail, .interpretation, .undetermined, .warning, .pass]
  let body := shown.flatMap fun st => (rs.filter (·.status == st)).flatMap fun r =>
    renderRule r (verbose || st != .pass)
  "\n".intercalate ([summary, ""] ++ assumptionLines run ++ noteLines run ++ body ++
    (if verbose then [] else ["", "(needs-evidence, not-yet-formalised and information rules hidden; use --all)"]))

/-! ## JSON -/

def floatJ (f : Float) : Json :=
  match JsonNumber.fromFloat? f with
  | .inr n => Json.num n
  | .inl _ => Json.null

def boundJ : Bound → Json
  | .atLeast l => Json.mkObj [("kind", Json.str "atLeast"), ("limit", floatJ l)]
  | .atMost l => Json.mkObj [("kind", Json.str "atMost"), ("limit", floatJ l)]
  | .below l => Json.mkObj [("kind", Json.str "below"), ("limit", floatJ l)]
  | .above l => Json.mkObj [("kind", Json.str "above"), ("limit", floatJ l)]
  | .within lo hi => Json.mkObj [("kind", Json.str "within"), ("lo", floatJ lo), ("hi", floatJ hi)]

/-- `value` is the measured quantity, `bound` the limit and which side passes,
`margin` the signed distance to it (positive: passes by that much). -/
def findingJ (f : Finding) : Json :=
  Json.mkObj ([("subject", Json.str f.subject), ("verdict", Json.str f.verdict.toString),
    ("detail", Json.str f.detail)] ++
    (match f.value with | some v => [("value", floatJ v)] | none => []) ++
    (match f.bound with | some b => [("bound", boundJ b)] | none => []) ++
    (match f.margin with | some m => [("margin", floatJ m)] | none => []) ++
    (if f.value.isSome then [("unit", Json.str f.unit)] else []))

def ruleJ (r : RuleResult) : Json :=
  Json.mkObj ([("id", Json.str r.id), ("status", Json.str r.status.key), ("note", Json.str r.note),
    ("text", Json.str r.text),
    ("assumptions", Json.arr (r.assumptions.map Json.str).toArray)] ++
    (match r.asExported with | some st => [("asExportedStatus", Json.str st.key)] | none => []) ++
    (if r.parts.isEmpty then [] else
      [("parts", Json.mkObj (r.parts.map fun (k, ns) => (k, Json.arr (ns.map Json.str).toArray)))]) ++ [
    ("readings", Json.arr (r.readings.map fun rr => Json.mkObj [
      ("reading", Json.str rr.entry.reading), ("modality", Json.str (if rr.entry.modality == .must then "must" else "should")),
      ("statement", Json.str rr.entry.statement), ("verdict", Json.str rr.verdict.toString),
      ("findings", Json.arr (rr.findings.map findingJ).toArray)]).toArray)])

/-- `√q` as a JSON number to four significant figures (rounded down). Written
from the exact rational, because `Float` → JSON loses values this small. -/
def sqrtJ (q : Rat) : Json :=
  if q ≤ 0 then Json.num 0 else
    let (s, k) := sqrtSci q 4
    if 0 ≤ k then Json.num ⟨(s : Int) * (10 ^ k.toNat : Nat), 0⟩ else Json.num ⟨s, (-k).toNat⟩

def moveJ (b : BendMove) : Json :=
  Json.mkObj [("member", Json.str b.member), ("segment", Json.num b.segment), ("from", Json.str b.fromNode),
    ("to", Json.str b.toNode), ("movedMm", sqrtJ b.moved2)]

def levelJ (lm : LevelMove) : Json :=
  Json.mkObj [("z", floatJ (ratF lm.z)), ("nodes", Json.num lm.nodes), ("maxMovedMm", sqrtJ lm.moved2)]

def frontJ (fm : FrontMove) : Json :=
  Json.mkObj [("role", Json.str fm.role.toString), ("x", floatJ (ratF fm.x)), ("points", Json.num fm.points),
    ("maxMovedMm", sqrtJ fm.moved2)]

/-- Assumptions that bear on this design: one entry for each assumption that
moves anything. `applied` says whether the reported results used them. -/
def assumptionsJ (run : Run) : Json :=
  let common (id st : String) : List (String × Json) :=
    [("id", Json.str id), ("statement", Json.str st), ("toleranceMm", Json.num ⟨1, 9⟩),
     ("applied", Json.bool run.applied), ("rejected", Json.arr (run.rejected.map Json.str).toArray)]
  Json.arr ((if run.frontMoves.isEmpty then [] else
      [Json.mkObj (common frontPlaneId frontPlaneStatement ++ [("hoops", Json.arr (run.frontMoves.map frontJ).toArray)])]) ++
    (if run.levelMoves.isEmpty then [] else
      [Json.mkObj (common levelTubeId levelTubeStatement ++ [("tubes", Json.arr (run.levelMoves.map levelJ).toArray)])]) ++
    (if run.moves.isEmpty then [] else
      [Json.mkObj (common lateralPlaneId lateralPlaneStatement ++ [("bends", Json.arr (run.moves.map moveJ).toArray)])]) ++
    run.notes.map (fun (id, st) => Json.mkObj [("id", Json.str id), ("statement", Json.str st),
      ("applied", Json.bool !run.strict), ("rejected", Json.arr #[])])).toArray

def reportFormatVersion : Nat := 2

def renderJson (run : Run) : Json :=
  let rs := run.rules
  Json.mkObj [("format", Json.str "fsae-chassis-check"), ("formatVersion", Json.num reportFormatVersion),
    ("mode", Json.str (if run.strict then "strict" else "default")), ("scope", Json.str run.scope),
    ("assumptions", assumptionsJ run),
    ("summary", Json.mkObj ([RuleStatus.pass, .fail, .interpretation, .undetermined, .warning, .needsEvidence,
      .notYetFormalised, .notApplicable, .information, .seeSubRules].map fun st => (st.key, Json.num (counts rs st)))),
    ("rules", Json.arr (rs.map ruleJ).toArray)]

end Fsae
