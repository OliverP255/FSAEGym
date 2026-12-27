import Fsae.Rules.Sizes
import Fsae.Rules.Geometry
import Fsae.Rules.Structure
import Fsae.Rules.Triangulation
import Fsae.Rules.Supports
import Fsae.Rules.Template
import Fsae.RuleText

/-!
# The rule catalogue

`allChecks` is every formal rule check the command runs. Each one has a proof
in `FsaeProofs` (`FsaeProofs/Verified.lean` checks the list matches).

`rows` gives a status for rules that are deliberately not checked here, with
the reason. Any rule id in scope that is in neither list is reported as
"not yet formalised".
-/

namespace Fsae

def allChecks : List CheckEntry := [
  -- A. tube sizes
  F_3_2_1, F_3_5_3_a, F_5_7_1, F_5_8_1, F_5_9_1_size, F_5_10_1_b, F_6_1, F_6_2_1, F_6_3_1, F_6_4_1,
  F_6_5_1_a, F_6_6_1,
  -- B. lengths and heights
  F_5_2_1, F_5_8_4, F_5_9_4, F_6_3_4, F_5_7_4, F_5_7_5, F_6_4_4_b, V_1_2_side, V_1_2_axle, V_1_3_2,
  V_1_4_2, V_1_4_2_should,
  -- C. angles
  F_5_8_3_a, F_5_8_3_b, F_5_7_6, F_5_9_5_3d, F_5_9_5_side,
  -- D. structure
  F_5_6_1, F_5_8_2, F_5_7_3, F_5_9_2, F_5_9_6, F_6_3_2, F_6_3_3, F_6_3_6, F_6_4_3, F_6_4_4_a, F_6_4_5,
  F_6_4_6_a, F_6_4_6_a_incl, F_6_2_3_count, F_6_5_1_b, F_6_6_2_a, F_6_6_2_b, F_5_10_1_a,
  -- triangulation (F.1.17)
  F_6_4_6_b, F_6_2_3_d, F_6_6_2, F_5_6_2, F_5_6_3, F_5_9_3, F_5_7_8,
  -- supports and straight members
  F_6_2_3_a, F_6_2_3_b, F_6_2_3_c, F_6_3_5, F_6_5_2, F_5_2_3,
  -- E. driver template
  F_5_6_5, F_5_6_4_a, F_5_6_4_b, F_5_6_4_c
]

inductive Status where
  | needsEvidence
  | notYetFormalised
  | notApplicable
  | information
  deriving DecidableEq, Repr, Inhabited

def Status.label : Status → String
  | .needsEvidence => "needs evidence"
  | .notYetFormalised => "not yet formalised"
  | .notApplicable => "not applicable"
  | .information => "information"

structure Row where
  /-- A rule id, or a prefix ending in "*" covering every id under it. -/
  pattern : String
  status : Status
  note : String

def Row.matches (r : Row) (id : String) : Bool :=
  if r.pattern.endsWith "*" then
    let p := String.ofList (r.pattern.toList.dropLast)
    id == p || id.startsWith (p ++ ".")
  else id == r.pattern

def rows : List Row := [
  -- definitions and general statements
  ⟨"F.1*", .information, "definition"⟩,
  ⟨"F.3.1", .information, "general statement"⟩,
  ⟨"F.3.3*", .information, "non-structural tubing (role nonStructural) is exempt from every check"⟩,
  ⟨"F.3.4.1", .information, "the size table; applied through F.3.2.1 and the role rules"⟩,
  ⟨"F.5.1*", .information, "the design format only describes steel or aluminium tube frames"⟩,
  ⟨"F.6.2.5", .information, "guidance"⟩,
  ⟨"F.6.6.2.d", .information, "guidance"⟩,
  ⟨"F.5.7.2", .information, "permission (multi-piece Front Hoop); its triangulation condition is not formalised"⟩,
  ⟨"F.6.2.4", .information, "permission"⟩,
  ⟨"F.6.6.2.c", .information, "permission"⟩,
  ⟨"F.6.4.2", .information, "permission (multi-piece side impact members)"⟩,
  ⟨"F.5.11.3*", .information, "permission"⟩,
  -- needs evidence: documentation, materials, manufacturing, strength
  ⟨"F.2*", .needsEvidence, "documentation (SES)"⟩,
  ⟨"F.3.4.2*", .needsEvidence, "material properties used in SES calculations"⟩,
  ⟨"F.3.4.3*", .needsEvidence, "welded reinforcement details"⟩,
  ⟨"F.3.4.4", .needsEvidence, "manufacturing (welds not changed after welding)"⟩,
  ⟨"F.3.5.1", .needsEvidence, "aluminium permission is checked in F.3.2.1"⟩,
  ⟨"F.3.5.2*", .needsEvidence, "SES documentation and equivalency calculations for aluminium"⟩,
  ⟨"F.3.5.3.b", .needsEvidence, "SES material properties"⟩,
  ⟨"F.3.5.3.c", .needsEvidence, "SES material properties"⟩,
  ⟨"F.3.5.3.d", .needsEvidence, "welding and heat treatment"⟩,
  ⟨"F.3.5.3.e", .needsEvidence, "heat treatment evidence"⟩,
  ⟨"F.5.2.2", .needsEvidence, "manufacturing quality of bends"⟩,
  ⟨"F.5.3*", .needsEvidence, "holes and end caps are not in the design format"⟩,
  ⟨"F.5.4*", .needsEvidence, "fasteners are not in the design format"⟩,
  ⟨"F.5.5*", .needsEvidence, "bonding is not in the design format"⟩,
  ⟨"F.5.7.7", .needsEvidence, "inspection hole for a non-steel Front Hoop"⟩,
  ⟨"F.5.9.7*", .needsEvidence, "strength and integration of the braces (structural analysis)"⟩,
  ⟨"F.5.11*", .needsEvidence, "external items are not in the design format"⟩,
  ⟨"F.5.12*", .needsEvidence, "mechanically attached bracing joints are not in the design format"⟩,
  ⟨"F.5.13*", .needsEvidence, "bracing attachment hardware is not in the design format"⟩,
  ⟨"F.5.14*", .needsEvidence, "steering rack protection is not in the design format"⟩,
  ⟨"F.5.15", .needsEvidence, "driver neck height is not in the design format"⟩,
  ⟨"F.5.16*", .needsEvidence, "applies where other rules require component protection"⟩,
  ⟨"F.6.2.2", .needsEvidence, "\"securely integrated\" is an engineering judgement"⟩,
  ⟨"F.6.5.3", .needsEvidence, "loads on the shoulder harness bar"⟩,
  ⟨"F.6.6.3", .needsEvidence, "mitred joint detail"⟩,
  ⟨"F.4*", .notApplicable, "composite materials: not used in a steel or aluminium tube frame"⟩,
  ⟨"F.7*", .notApplicable, "monocoque rules: the design format describes tube frames only"⟩,
  -- not yet formalised (next stages)
  ⟨"F.5.2.3.a", .information, "conditions on a bent tube's support; F.5.2.3 checks that no tube is bent"⟩,
  ⟨"F.5.2.3.b", .information, "conditions on a bent tube's support; F.5.2.3 checks that no tube is bent"⟩,
  ⟨"F.5.2.3.c", .information, "conditions on a bent tube's support; F.5.2.3 checks that no tube is bent"⟩,
  ⟨"F.5.2.4", .notYetFormalised, "multiple tubes in place of a bend"⟩,
  ⟨"F.5.6.3.a", .information, "the option checked under F.5.6.3"⟩,
  ⟨"F.5.6.3.b", .notApplicable, "Attachment points (F.7.8) join a monocoque to the frame; the design format describes tube frames"⟩,
  ⟨"F.5.6.4", .needsEvidence, "the team's own drivers are checked at inspection (IN.9.1); a, b and c check the 95th percentile template"⟩,
  ⟨"F.5.6.6", .needsEvidence, "the template's position (seat rearmost, pedals forward, hip centre at least 915 mm from the pedals, shoulders on the seat back, head within 25 mm of the head restraint) is taken from the design; the seat, pedals and head restraint are not in the model"⟩,
  ⟨"F.5.10.2", .notYetFormalised, "head restraint mounting is not in the design format"⟩,
  ⟨"F.6.3.3.a", .information, "the option checked under F.6.3.3"⟩,
  ⟨"F.6.3.3.b", .information, "the option checked under F.6.3.3"⟩,
  ⟨"V.1.3.1", .needsEvidence, "the centre of gravity is not in the design format; systems-check V.1.3.1 checks the tilt at 60°"⟩,
  ⟨"F.6.5.2.a", .information, "conditions on a bent bar; F.6.5.2 checks that no bar is bent"⟩,
  ⟨"F.6.5.2.b", .information, "conditions on a bent bar; F.6.5.2 checks that no bar is bent"⟩
]

def rowFor (id : String) : Option Row := rows.find? (·.matches id)

/-- Rule ids reported: every id from sections F.3, F.5, F.6 and V.1. -/
def inScope (id : String) : Bool :=
  id.startsWith "F.3." || id.startsWith "F.5." || id.startsWith "F.6." || id.startsWith "V.1."

def ruleText (id : String) : String := ((ruleTexts.find? (·.1 == id)).map (·.2)).getD ""

/-- Ids that have sub-rules in the extract (their own text is a lead-in). -/
def hasChildren (id : String) : Bool := ruleTexts.any fun (j, _) => j.startsWith (id ++ ".")

end Fsae
