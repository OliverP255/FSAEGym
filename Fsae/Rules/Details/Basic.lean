import Fsae.Details
import Fsae.Rules.Basic

/-! # Conditions and measurements that several detail rules share -/

namespace Fsae.Detail

abbrev w := Cond.word
def on (n : String) : Cond := .flag n true
def off (n : String) : Cond := .flag n false
def eq (a b : Expr) : Cond := a ≤. b &. b ≤. a
def within (lo x hi : Expr) : Cond := lo ≤. x &. x ≤. hi

/-- The section has exactly one item, and it meets `c`; an empty section is a no. -/
def tubeFrame : Cond := one "chassis" (w "type" ["tubeFrame"] ["monocoque", "hybrid"])
def noEtc : Cond := one "throttleControl" (w "type" ["mechanical"] ["electronic"])

/-- F.3.4.1: a steel tube's four minimums (mm⁴, mm², mm, mm). -/
def steelTube (inertia area od wall : Rat) : Cond :=
  w "material" ["steel"] ["aluminum", "composite", "titanium"] &. .q inertia ≤. "inertiaMm4" &. .q area ≤. "areaMm2" &.
    .q od ≤. "odMm" &. .q wall ≤. "wallMm"
def sizeB : Cond := steelTube 8509 114 25 (6/5)
def sizeC : Cond := steelTube 6695 91 25 (6/5)

/-- T.8.2.1 for one group of bolts: SAE Grade 5, metric class 8.8, or AN/MS. -/
def critical : Cond :=
  (w "boltStandard" ["metric"] ["SAE", "AN", "MS", "other"] &. .q (44/5) ≤. "boltGrade") |.
    (w "boltStandard" ["SAE"] ["metric", "AN", "MS", "other"] &. 5 ≤. "boltGrade") |. w "boltStandard" ["AN", "MS"] ["metric", "SAE", "other"]
/-- A metric bolt of at least `mm` and class `cls`, or an SAE bolt of at least `inch` (given in mm) and grade `g`. -/
def boltAtLeast (mm cls inch g : Rat) : Cond :=
  (w "boltStandard" ["metric"] ["SAE", "AN", "MS", "other"] &. .q mm ≤. "boltDiameterMm" &. .q cls ≤. "boltGrade") |.
    (w "boltStandard" ["SAE"] ["metric", "AN", "MS", "other"] &. .q inch ≤. "boltDiameterMm" &. .q g ≤. "boltGrade")
/-- 8 mm or 5/16 inch Critical Fasteners. -/
def critical8 : Cond := critical &. .q (127/16) ≤. "boltDiameterMm" &.
  (w "boltStandard" ["metric"] ["SAE", "AN", "MS", "other"] =>. 8 ≤. "boltDiameterMm")

/-- F.3.2.1: the steel tube each application is compared with: area (mm²), inertia (mm⁴), outside diameter (mm). -/
def baseline (area inertia od : Rat) : Cond :=
  .q (200000 * inertia) * "tubesReplaced" ≤. "bendingStiffnessNmm2" &.
  .q (305 * inertia / (od / 2)) * "tubesReplaced" ≤. "bendingYieldNmm" &.
  .q (365 * inertia / (od / 2)) * "tubesReplaced" ≤. "bendingUltimateNmm" &.
  .q (305 * area) * "tubesReplaced" ≤. "tensionYieldN" &.
  .q (365 * area) * "tubesReplaced" ≤. "tensionUltimateN"
def sizeAUses : List String := ["frontHoop", "mainHoop", "shoulderHarnessBar"]
def sizeBUses : List String := ["frontBulkhead", "frontHoopBrace", "sideImpact", "mainHoopBrace", "harnessAttachment"]
def sizeCUses : List String := ["frontBulkheadSupport", "mainHoopBraceSupport", "shoulderHarnessBarBrace", "componentProtection", "structural"]
def sizeDUses : List String := ["bentUpperSideImpact"]
/-- Equivalent to the steel tube of the same application (F.3.2.1, F.3.4.1, F.3.4.2) in bending stiffness (which also sets buckling),
yield and ultimate strength in bending and tension, and energy. -/
def equivalent : Cond :=
  1 ≤. "tubesReplaced" &.
  (w "application" sizeAUses (sizeBUses ++ sizeCUses ++ sizeDUses) =>. baseline 173 11320 25) &.
  (w "application" sizeBUses (sizeAUses ++ sizeCUses ++ sizeDUses) =>. baseline 114 8509 25) &.
  (w "application" sizeCUses (sizeAUses ++ sizeBUses ++ sizeDUses) =>. baseline 91 6695 25) &.
  (w "application" sizeDUses (sizeAUses ++ sizeBUses ++ sizeCUses) =>. baseline 126 18015 35) &.
  "steelEnergyJ" ≤. "energyJ"

/-! ## Measurements of the car -/

def least (l : List Rat) : Option Rat := match l with | [] => none | x :: xs => some (xs.foldl min x)
def most (l : List Rat) : Option Rat := match l with | [] => none | x :: xs => some (xs.foldl max x)
def boxes (d : Design) (r : PartRole) : List Part := d.parts.filter (·.role == r)
def carNum (label : String) (f : Design → List Rat) (pick : List Rat → Option Rat) : Expr := .car label fun d => pick (f d)
def carCount (label : String) (f : Design → Nat) : Expr := .car label fun d => some (f d : Rat)

/-- Ends of every segment of the members with a role. A bend can reach a little past its ends. -/
def ends (d : Design) (r : Role) : List Vec3 := (d.withRole r).flatMap fun m => m.segments.flatMap fun s => match s with
  | .line a b => [d.pos a, d.pos b]
  | .arc a _ b => [d.pos a, d.pos b]

end Fsae.Detail
