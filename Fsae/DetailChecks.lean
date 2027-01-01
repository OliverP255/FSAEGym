import Fsae.Report
import Fsae.Rules.Details.Frame
import Fsae.Rules.Details.FrontImpact
import Fsae.Rules.Details.Composite
import Fsae.Rules.Details.Cockpit
import Fsae.Rules.Details.Powertrain
import Fsae.Rules.Details.Enclosed
import Fsae.Rules.Details.RestFrame
import Fsae.Rules.Details.RestTechnical
import Fsae.Rules.Details.RestEquipment
import Fsae.Rules.Details.Texts
import Fsae.Rules.Details.RestTexts
import Fsae.Parse

/-!
# The checks of `details-check`, and the parser of `details.json`

The parser knows no field by name. The sections, the fields, their types and the words each may hold are read off the rules
(`Cond.uses`), so a field that no rule reads is refused, and a rule cannot read a field the file may not hold.
-/

open Lean

namespace Fsae

def DetailRule.entry (r : DetailRule) : CheckEntry where
  id := r.id
  modality := if r.should then .should else .must
  statement := r.reading
  decide d := r.cond.eval ⟨d, []⟩
  explain d := match r.cond.eval ⟨d, []⟩ with
    | .yes => [{ subject := "details", verdict := .yes, detail := "every condition holds" }]
    -- a part that would change nothing (a no under an undecided rule, say) is still shown, with its own answer
    | t => match r.cond.why ⟨d, []⟩ "details" with
      | [] => [{ subject := "details", verdict := t, detail := s!"needs {r.cond.text}" }]
      | l => l.eraseDups.map fun (s, v, m) => { subject := s, verdict := v, detail := m }

def detailRules : List DetailRule :=
  Detail.frameRules ++ Detail.frontImpactRules ++ Detail.compositeRules ++ Detail.cockpitRules ++ Detail.powertrainRules ++
    Detail.restFrameRules ++ Detail.restTechnicalRules ++ Detail.restEquipmentRules

def geometryDetailChecks : List CheckEntry := [Detail.V_2_1_2, Detail.T_1_3_1]
/-- Everything `details-check` runs. -/
def detailChecks : List CheckEntry := detailRules.map (·.entry) ++ geometryDetailChecks

/-- The yes or no fields a rule reads: a pass takes them at their word. -/
def DetailRule.flags (r : DetailRule) : List String :=
  ((r.cond.uses "").filterMap fun u => if u.kind == .flag then some s!"{u.sect}.{u.name}" else none).eraseDups

def declaredNote (id : String) : String := match (detailRules.find? (·.id == id)).map (·.flags) with
  | some (f :: fs) => "takes a declared yes or no at its word: " ++ ", ".intercalate (f :: fs)
  | _ => ""

def evaluateDetails (d : Design) (strict : Bool) : Run :=
  let rules := detailChecks.map fun c =>
    let rs : List ReadingResult := [{ entry := c, verdict := c.decide d, findings := c.explain d }]
    ({ id := c.id, text := ((detailTexts ++ restTexts).lookup c.id).getD "", status := combine rs, note := declaredNote c.id, readings := rs } : RuleResult)
  { strict, frontMoves := [], moves := [], applied := false, rejected := [], rules, scope := "the design details" }

/-! ## The schema -/

namespace DetailSchema

/-- Sections that only the geometry checks read a field of. -/
def extra : List FieldUse := [⟨"driverSizes", "hipWidthMm", .number⟩]

def uses : List FieldUse := (detailRules.flatMap fun r => r.cond.uses "") ++ extra
def sections : List String := (detailRules.flatMap fun r => r.cond.sections) ++ uses.map (·.sect) |>.eraseDups

def merge : FieldKind → FieldKind → FieldKind
  | .word a, .word b => .word (a ++ b).eraseDups
  | a, _ => a

/-- Every field once, with all the words any rule knows. -/
def fieldsOf (s : String) : List (String × FieldKind) :=
  (uses.filter (·.sect == s)).foldl (fun acc u =>
    if acc.any (·.1 == u.name) then acc.map fun (n, k) => if n == u.name then (n, merge k u.kind) else (n, k)
    else acc ++ [(u.name, u.kind)]) []

def schema : List (String × List (String × FieldKind)) := sections.map fun s => (s, fieldsOf s)

/-- Fields every item may have. None is read by a rule. -/
def notes : List String := ["id", "note", "source"]

/-- Numbers that are positions, or signed clearances and temperatures; every other number is refused when negative. -/
def signed (n : String) : Bool :=
  ["highestOtherNodeMm", "heightMm", "axisClearanceToDriverMm", "primaryStructureBottomMm", "primaryStructureTopMm", "rackMountsBottomMm", "rackMountsTopMm",
   "protectorTopMm", "protectorBottomMm", "mountAheadOfPlateMm", "tabAheadOfPlateMm", "zoneRearXMm", "mainHoopXMm", "frontHoopXMm", "zoneFrontXMm",
   "highestObstructionAheadMm", "eyeHeightMm", "legsTopMm", "tubesTopMm", "tubesBottomMm", "legsBottomMm", "sideImpactBottomMm", "armsLowestMm", "beltTopEdgeMm",
   "hipBoneMm", "thighTopMm", "bottomMm", "topMm", "greatestHeightMm", "surfaceC", "insulatedSurfaceC", "cylinderGreatestC", "cylinderRatedC", "sideViewGapToDriverMm",
   "leastDepthInsideFrameEnvelopeMm", "surfaceAtVentCorneringMm", "surfaceAtVentAcceleratingMm", "surfaceAtVentBrakingMm", "ventOpeningMm",
   "fluidAtOpeningTilted45LeftMm", "fluidAtOpeningTilted45RightMm",
   "frontAxleDropMm", "rearAxleDropMm", "xMm", "yMm", "leastTireGapMm", "gapToHoopLineMm", "gapToBraceLineMm", "behindMainHoopMm", "lengthwaysGapToTubeMm",
   "aboveSideImpactMm", "leanRearwardDeg", "beyondTubeCentrelineMm", "beyondTubeOutsideMm", "lowPlaneAboveSideImpactMm", "leastGapMm", "rearMm", "frontMm",
   "steeringColumnRearMm", "rearmostPedalFaceMm", "seatLowestMm", "lowestTubeTopMm", "driverHiddenUpToMm", "tallestDriversHelmetBottomMm", "greatestC", "sealRatedC",
   "aheadOfChestToGroinLineDeg", "rearwardOfVerticalDeg", "beltAboveFrameBottomMm", "leastGapOnTheWayMm", "gapMm", "helmetToRestraintMm", "beyondHelmetsReachMm",
   "startAboveWheelBottomMm", "endAboveWheelBottomMm", "behindFirewallMm", "belowShoulderMm", "keepsShapeToC", "shoulderBeltMountMm", "insideBodySideMm", "behindRearAxleMm",
   "bottomAboveTankMm", "hottestNeighbourC", "endOutsideBodyworkMm", "guardOutsideC", "gapToExhaustStreamMm", "throttleAlongIntakeMm", "intercoolerAlongIntakeMm",
   "restrictorAlongIntakeMm", "alongIntakeMm", "engineAlongIntakeMm", "joinsAlongIntakeMm", "clipLeastGapMm"].contains n

def kindText : FieldKind → String
  | .number => "number"
  | .flag => "true or false"
  | .word vs => "one of " ++ ", ".intercalate vs

end DetailSchema

/-! ## The parser -/

namespace DetailParse
open Parse

def formatName : String := "fsae-car-details"

def atom (path name : String) (k : FieldKind) (j : Json) : M Atom :=
  match k, j with
  | .number, .num n =>
    let q := jsonNumberToRat n
    if q < 0 && !DetailSchema.signed name then .error s!"{path}: must not be negative" else .ok (.num q)
  | .number, _ => .error s!"{path}: expected a number"
  | .flag, .bool b => .ok (.flag b)
  | .flag, _ => .error s!"{path}: expected true or false"
  | .word vs, .str s => if vs.contains s || s == "other" then .ok (.word s)
      else .error s!"{path}: unknown word {quote s} (allowed: {quoteAll (vs ++ if vs.contains "other" then [] else ["other"])})"
  | .word _, _ => .error s!"{path}: expected a string"

def item (known : List (String × FieldKind)) (path : String) (j : Json) : M Item := do
  let kvs ← Parse.fields path j
  expectKeys path kvs [] (known.map (·.1) ++ DetailSchema.notes)
  kvs.mapM fun (k, v) => do
    match known.lookup k with
    | some kind => return (k, ← atom s!"{path}.{k}" k kind v)
    | none => return (k, .word (← asString s!"{path}.{k}" v))

def details (j : Json) : M Details := do
  let kvs ← Parse.fields "$" j
  let schema := DetailSchema.schema
  expectKeys "$" kvs ["format", "formatVersion"] (schema.map (·.1) ++ ["note"])
  let f ← field "$" kvs "format" asString
  unless f == formatName do throw s!"$.format: expected {quote formatName}"
  let v ← field "$" kvs "formatVersion" asRat
  unless v == 1 do throw "$.formatVersion: expected 1"
  schema.filterMapM fun (s, known) => match kvs.lookup s with
    | none => return none
    | some (.arr xs) => return some (s, ← mapIdx s!"$.{s}" xs.toList (item known))
    | some (.obj o) => return some (s, [← item known s!"$.{s}" (.obj o)])
    | some _ => throw s!"$.{s}: expected an object or a list of objects"

def text (t : String) : Except (List String) Details := do
  match StrictJson.scan t with
  | .error e => throw [e]
  | .ok () => pure ()
  let j ← match Json.parse t with
    | .ok j => pure j
    | .error e => throw [s!"invalid JSON: {e}"]
  match details j with
  | .ok d => pure d
  | .error e => throw [e]

end DetailParse

/-! ## For the documentation -/

def kindJ : FieldKind → Json
  | .number => .str "number"
  | .flag => .str "flag"
  | .word vs => .arr (vs.map Json.str).toArray

def schemaJson : Json := .arr (DetailSchema.schema.map fun (s, fs) => .mkObj [("section", .str s),
  ("fields", .arr (fs.map fun (n, k) => .mkObj [("name", .str n), ("kind", kindJ k), ("signed", .bool (DetailSchema.signed n))]).toArray),
  ("rules", .arr ((detailRules.filter fun r => (r.cond.sections ++ (r.cond.uses "").map (·.sect)).contains s).map (Json.str ·.id)).toArray)]).toArray

def detailRulesJson : Json := .arr ((detailRules.map fun r => (r.entry, r.exempt)) ++ geometryDetailChecks.map (·, "") |>.map fun (c, x) =>
  -- `declared`: the yes or no fields a pass takes at their word
  .mkObj [("id", .str c.id), ("rule", .str (((detailTexts ++ restTexts).lookup c.id).getD "")), ("statement", .str c.statement), ("exempt", .str x),
    ("should", .bool (c.modality == .should)),
    ("declared", .arr (((detailRules.find? (·.id == c.id)).map (·.flags)).getD [] |>.map Json.str).toArray)]).toArray

end Fsae
