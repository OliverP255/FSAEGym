import Chassis.Design

/-!
# Well-formedness of a parsed design

`Design.WellFormed d` is the set of invariants every rule check may assume:
references resolve, ids are unique, each member is one smooth tube, numbers are
physically plausible (to catch unit mistakes), and so on. It is *not* a rulebook
check: a well-formed design can still break every FSAE rule.

`diagnose d` lists human-readable problems, and `diagnose_eq_nil_iff` proves it
returns `[]` exactly when `d.WellFormed` holds, so the error report can never
disagree with the gate.
-/

namespace Chassis

/-! ## Limits

These are plausibility bounds, not rules. They exist to catch unit errors
(for example a design exported in centimetres or metres) and corrupt input. -/
namespace Limits
/-- Every coordinate must lie in [-coord, coord] mm. -/
def coord : Rat := 10000
/-- Distinct nodes must be more than this far apart (mm). Equals the exporter's merge tolerance. -/
def mergeTol : Rat := 1 / 1000
def odMin : Rat := 5
def odMax : Rat := 150
def wallMin : Rat := 3 / 10
def wallMax : Rat := 25
def wheelRadiusMin : Rat := 100
def wheelRadiusMax : Rat := 600
def wheelWidthMin : Rat := 50
def wheelWidthMax : Rat := 600
def steeringRadiusMin : Rat := 50
def steeringRadiusMax : Rat := 300
def certValue : Rat := 1000000000
/-- Consecutive segments of a member must meet with a direction change whose
sine is at most `1 / smoothInvSin` (here 0.001, about 0.057°). -/
def smoothInvSin : Rat := 1000
end Limits

/-! ## Helpers -/

def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-' || c == '.'

/-- Ids: 1–64 characters from `A–Z a–z 0–9 _ - .`. -/
def validId (s : String) : Bool :=
  0 < s.length && s.length ≤ 64 && s.toList.all isIdChar

/-- Rulebook ids such as `F.8.8.2.a`, `T.1.1`, `IN.11.2.1`. -/
def validRuleId (s : String) : Bool :=
  match s.splitOn "." with
  | [] | [_] => false
  | head :: rest =>
    let headOk := 0 < head.length && head.length ≤ 2 && head.toList.all Char.isUpper
    let digits (p : String) := 0 < p.length && p.toList.all Char.isDigit
    let lastOk (p : String) := digits p || (p.length == 1 && p.toList.all Char.isLower)
    headOk && (rest.dropLast.all digits) && (match rest.getLast? with
      | some p => lastOk p
      | none => false)

/-- Consecutive pairs `[a, b, c] ↦ [(a, b), (b, c)]`. -/
def pairs : List α → List (α × α)
  | a :: b :: t => (a, b) :: pairs (b :: t)
  | _ => []

/-- All unordered pairs, each once. -/
def allPairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ allPairs xs

def InBounds (p : Vec3) : Prop :=
  -Limits.coord ≤ p.x ∧ p.x ≤ Limits.coord ∧
  -Limits.coord ≤ p.y ∧ p.y ≤ Limits.coord ∧
  -Limits.coord ≤ p.z ∧ p.z ≤ Limits.coord

instance (p : Vec3) : Decidable (InBounds p) := by unfold InBounds; infer_instance

def fmt (q : Rat) : String := toString (ratToFloat q)
def fmtVec (p : Vec3) : String := s!"({fmt p.x}, {fmt p.y}, {fmt p.z})"

/-! ## Geometry of a member's centreline -/

/-- The nodes a member's centreline passes through, in order. -/
def Member.nodeSeq (m : Member) : List Nat :=
  match m.segments with
  | [] => []
  | s :: _ => s.start :: m.segments.map Segment.stop

/-- Rotation axis of the arc a → v → b (right-hand rule gives the direction of travel). -/
def arcAxis (a v b : Vec3) : Vec3 := Vec3.cross (v - a) (b - a)

/-- Direction of travel at the start of a segment. -/
def startTangent (d : Design) : Segment → Vec3
  | .line a b => d.pos b - d.pos a
  | .arc a v b =>
    let pa := d.pos a
    let pb := d.pos b
    Vec3.cross (arcAxis pa v pb) (pa - circumcentre pa v pb)

/-- Direction of travel at the end of a segment. -/
def endTangent (d : Design) : Segment → Vec3
  | .line a b => d.pos b - d.pos a
  | .arc a v b =>
    let pa := d.pos a
    let pb := d.pos b
    Vec3.cross (arcAxis pa v pb) (pb - circumcentre pa v pb)

/-- Two consecutive segments join without a kink: same direction of travel,
within `Limits.smoothInvSin`. -/
def Smooth (d : Design) (s₁ s₂ : Segment) : Prop :=
  0 < Vec3.dot (endTangent d s₁) (startTangent d s₂) ∧
  (Vec3.cross (endTangent d s₁) (startTangent d s₂)).normSq * (Limits.smoothInvSin * Limits.smoothInvSin)
    ≤ (endTangent d s₁).normSq * (startTangent d s₂).normSq

instance (d : Design) (s₁ s₂ : Segment) : Decidable (Smooth d s₁ s₂) := by
  unfold Smooth; infer_instance

/-- Kink angle in degrees, approximate, for messages only. -/
def kinkDegrees (d : Design) (s₁ s₂ : Segment) : Float :=
  let t₁ := endTangent d s₁
  let t₂ := startTangent d s₂
  let c := Float.sqrt (ratToFloat (Vec3.cross t₁ t₂).normSq)
  Float.atan2 c (ratToFloat (Vec3.dot t₁ t₂)) * 180 / 3.141592653589793

def ArcOK (d : Design) : Segment → Prop
  | .line _ _ => True
  | .arc a v b => InBounds v ∧ arcAxis (d.pos a) v (d.pos b) ≠ Vec3.zero

instance (d : Design) (s : Segment) : Decidable (ArcOK d s) :=
  match s with
  | .line _ _ => instDecidableTrue
  | .arc _ _ _ => by unfold ArcOK; infer_instance

def RefsOK (d : Design) (s : Segment) : Prop := s.start < d.nodes.length ∧ s.stop < d.nodes.length

instance (d : Design) (s : Segment) : Decidable (RefsOK d s) := by unfold RefsOK; infer_instance

def SectionOK (s : Section) : Prop :=
  Limits.odMin ≤ s.od ∧ s.od ≤ Limits.odMax ∧
  Limits.wallMin ≤ s.wall ∧ s.wall ≤ Limits.wallMax ∧
  2 * s.wall < s.od

instance (s : Section) : Decidable (SectionOK s) := by unfold SectionOK; infer_instance

/-- A member is one smooth, open, non-self-intersecting-in-nodes chain of segments. -/
structure MemberOK (d : Design) (m : Member) : Prop where
  nonempty : m.segments ≠ []
  refs : ∀ s ∈ m.segments, RefsOK d s
  linked : ∀ p ∈ pairs m.segments, p.1.stop = p.2.start
  simplePath : m.nodeSeq.Nodup
  arcs : ∀ s ∈ m.segments, ArcOK d s
  smooth : ∀ p ∈ pairs m.segments, Smooth d p.1 p.2
  profile : SectionOK m.profile

theorem MemberOK.iff (d : Design) (m : Member) :
    MemberOK d m ↔
      (m.segments ≠ [] ∧ (∀ s ∈ m.segments, RefsOK d s) ∧
       (∀ p ∈ pairs m.segments, p.1.stop = p.2.start) ∧ m.nodeSeq.Nodup ∧
       (∀ s ∈ m.segments, ArcOK d s) ∧ (∀ p ∈ pairs m.segments, Smooth d p.1 p.2) ∧
       SectionOK m.profile) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
   fun ⟨a, b, c, e, f, g, k⟩ => ⟨a, b, c, e, f, g, k⟩⟩

instance (d : Design) (m : Member) : Decidable (MemberOK d m) :=
  decidable_of_iff _ (MemberOK.iff d m).symm

def SteeringOK (s : SteeringWheel) : Prop :=
  InBounds s.center ∧ s.normal ≠ Vec3.zero ∧
  Limits.steeringRadiusMin ≤ s.outerRadius ∧ s.outerRadius ≤ Limits.steeringRadiusMax

instance (s : SteeringWheel) : Decidable (SteeringOK s) := by unfold SteeringOK; infer_instance

/-- The template's circle centres are in range. Its F.5.6.5 dimensions are a
rule check (F.5.6.5), not part of the gate, so a mis-sized template does not
stop every other rule from being checked. -/
def TemplateOK (t : DriverTemplate) : Prop :=
  InBounds t.hip ∧ InBounds t.shoulder ∧ InBounds t.head

instance (t : DriverTemplate) : Decidable (TemplateOK t) := by unfold TemplateOK; infer_instance

def WheelOK (w : Wheel) : Prop :=
  InBounds w.center ∧ w.axis ≠ Vec3.zero ∧
  Limits.wheelRadiusMin ≤ w.radius ∧ w.radius ≤ Limits.wheelRadiusMax ∧
  Limits.wheelWidthMin ≤ w.width ∧ w.width ≤ Limits.wheelWidthMax

instance (w : Wheel) : Decidable (WheelOK w) := by unfold WheelOK; infer_instance

/-- Either no wheels are given, or exactly one of each of FL, FR, RL, RR. -/
def WheelSetOK (ws : List Wheel) : Prop :=
  ws = [] ∨ ((ws.map (·.position)).Nodup ∧ ws.length = 4)

instance (ws : List Wheel) : Decidable (WheelSetOK ws) := by unfold WheelSetOK; infer_instance

def CertOK (c : Certificate) : Prop :=
  validRuleId c.rule = true ∧ validId c.quantity = true ∧ c.source ≠ "" ∧
  (∀ s ∈ c.subject.toList, validId s = true) ∧
  -Limits.certValue ≤ c.value ∧ c.value ≤ Limits.certValue

instance (c : Certificate) : Decidable (CertOK c) := by unfold CertOK; infer_instance

/-- Distinct nodes are farther apart than the merge tolerance. -/
def Separated (a b : Node) : Prop :=
  Limits.mergeTol * Limits.mergeTol < (a.pos - b.pos).normSq

theorem rat_mul_self_nonneg (b : Rat) : 0 ≤ b * b := by
  rcases (Rat.le_total : (0 : Rat) ≤ b ∨ b ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -b := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- Exact test for `Separated` that usually stops after one coordinate:
if the x-gap alone exceeds the tolerance, the points are separated. -/
def separatedFast (a b : Node) : Bool :=
  let dx := a.pos.x - b.pos.x
  if Limits.mergeTol * Limits.mergeTol < dx * dx then true
  else decide (Limits.mergeTol * Limits.mergeTol < (a.pos - b.pos).normSq)

theorem separatedFast_iff (a b : Node) : separatedFast a b = true ↔ Separated a b := by
  unfold separatedFast Separated
  by_cases h : Limits.mergeTol * Limits.mergeTol < (a.pos.x - b.pos.x) * (a.pos.x - b.pos.x)
  · simp only [h, ite_true, true_iff]
    have hy := rat_mul_self_nonneg (a.pos.y - b.pos.y)
    have hz := rat_mul_self_nonneg (a.pos.z - b.pos.z)
    show _ < Vec3.dot _ _
    simp only [Vec3.dot, HSub.hSub, Sub.sub] at *
    grind
  · simp [h]

instance (a b : Node) : Decidable (Separated a b) :=
  decidable_of_iff _ (separatedFast_iff a b)

/-! ## The invariant -/

structure Design.WellFormed (d : Design) : Prop where
  nodeIds : ∀ n ∈ d.nodes, validId n.id = true
  nodeBounds : ∀ n ∈ d.nodes, InBounds n.pos
  nodeIdsUnique : (d.nodes.map (·.id)).Nodup
  nodesSeparated : ∀ p ∈ allPairs d.nodes, Separated p.1 p.2
  memberIds : ∀ m ∈ d.members, validId m.id = true
  memberIdsUnique : (d.members.map (·.id)).Nodup
  members : ∀ m ∈ d.members, MemberOK d m
  steering : ∀ s ∈ d.steeringWheel.toList, SteeringOK s
  wheels : ∀ w ∈ d.wheels, WheelOK w
  wheelSet : WheelSetOK d.wheels
  certificates : ∀ c ∈ d.certificates, CertOK c
  template : ∀ t ∈ d.driverTemplate.toList, TemplateOK t

theorem Design.WellFormed.iff (d : Design) :
    d.WellFormed ↔
      ((∀ n ∈ d.nodes, validId n.id = true) ∧ (∀ n ∈ d.nodes, InBounds n.pos) ∧
       (d.nodes.map (·.id)).Nodup ∧ (∀ p ∈ allPairs d.nodes, Separated p.1 p.2) ∧
       (∀ m ∈ d.members, validId m.id = true) ∧ (d.members.map (·.id)).Nodup ∧
       (∀ m ∈ d.members, MemberOK d m) ∧ (∀ s ∈ d.steeringWheel.toList, SteeringOK s) ∧
       (∀ w ∈ d.wheels, WheelOK w) ∧ WheelSetOK d.wheels ∧
       (∀ c ∈ d.certificates, CertOK c) ∧ (∀ t ∈ d.driverTemplate.toList, TemplateOK t)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩,
   fun ⟨a, b, c, e, f, g, k, l, n, o, q, r⟩ => ⟨a, b, c, e, f, g, k, l, n, o, q, r⟩⟩

instance (d : Design) : Decidable d.WellFormed :=
  decidable_of_iff _ (Design.WellFormed.iff d).symm

/-- A design that has passed the gate. Rule checks take this, so they can rely
on every invariant above. -/
def ValidDesign := { d : Design // d.WellFormed }

/-! ## Diagnostics -/

/-- `[]` if `p` holds, otherwise one message. -/
def check (p : Prop) [Decidable p] (msg : Unit → String) : List String :=
  if p then [] else [msg ()]

@[simp] theorem check_eq_nil (p : Prop) [Decidable p] (msg : Unit → String) :
    check p msg = [] ↔ p := by
  unfold check; split <;> simp_all

/-- Concatenate per-item messages, passing each item's index (for messages only). -/
def collectFrom (f : Nat → α → List String) : Nat → List α → List String
  | _, [] => []
  | i, x :: xs => f i x ++ collectFrom f (i + 1) xs

theorem collectFrom_eq_nil (f : Nat → α → List String) (P : α → Prop)
    (h : ∀ i x, f i x = [] ↔ P x) (i : Nat) (l : List α) :
    collectFrom f i l = [] ↔ ∀ x ∈ l, P x := by
  induction l generalizing i with
  | nil => simp [collectFrom]
  | cons x xs ih => simp [collectFrom, List.append_eq_nil_iff, h, ih]

/-- Ids that occur more than once, each reported once. -/
def duplicates (ids : List String) : List String :=
  (ids.filter (fun s => ids.count s > 1)).eraseDups

def quote (s : String) : String := "\"" ++ s ++ "\""

def idRule : String := "must be 1-64 characters from A-Z a-z 0-9 _ - ."

def nodeIdsDiag (d : Design) : List String :=
  collectFrom (fun i n => check (validId n.id = true)
    (fun _ => s!"nodes[{i}]: id {quote n.id} {idRule}")) 0 d.nodes

def nodeBoundsDiag (d : Design) : List String :=
  collectFrom (fun i n => check (InBounds n.pos)
    (fun _ => s!"nodes[{i}] ({quote n.id}): position {fmtVec n.pos} is outside ±{fmt Limits.coord} mm; design.json lengths are millimetres, so check the export units")) 0 d.nodes

def nodeIdsUniqueDiag (d : Design) : List String :=
  check (d.nodes.map (·.id)).Nodup
    (fun _ => s!"nodes: duplicate node ids {(duplicates (d.nodes.map (·.id))).map quote}")

def nodesSeparatedDiag (d : Design) : List String :=
  collectFrom (fun _ p => check (Separated p.1 p.2)
    (fun _ => s!"nodes {quote p.1.id} and {quote p.2.id} are within {fmt Limits.mergeTol} mm of each other; they should be one node")) 0 (allPairs d.nodes)

def memberIdsDiag (d : Design) : List String :=
  collectFrom (fun i m => check (validId m.id = true)
    (fun _ => s!"members[{i}]: id {quote m.id} {idRule}")) 0 d.members

def memberIdsUniqueDiag (d : Design) : List String :=
  check (d.members.map (·.id)).Nodup
    (fun _ => s!"members: duplicate member ids {(duplicates (d.members.map (·.id))).map quote}")

def segmentKind : Segment → String
  | .line _ _ => "line"
  | .arc _ _ _ => "arc"

def memberWhere (i : Nat) (m : Member) : String := s!"members[{i}] ({quote m.id})"

def segRefsDiag (d : Design) (i : Nat) (m : Member) : List String :=
  collectFrom (fun j s => check (RefsOK d s)
    (fun _ => s!"{memberWhere i m}.segments[{j}]: refers to a node that does not exist")) 0 m.segments

def linkedDiag (d : Design) (i : Nat) (m : Member) : List String :=
  collectFrom (fun j (p : Segment × Segment) => check (p.1.stop = p.2.start)
    (fun _ => s!"{memberWhere i m}: segment {j} ends at node {quote (d.nodeName p.1.stop)} but segment {j+1} starts at node {quote (d.nodeName p.2.start)}; segments must be listed in order along the tube")) 0 (pairs m.segments)

def arcsDiag (d : Design) (i : Nat) (m : Member) : List String :=
  collectFrom (fun j s => check (ArcOK d s)
    (fun _ => s!"{memberWhere i m}.segments[{j}]: arc start, via and end points are collinear or out of range, so they do not define a circular arc")) 0 m.segments

def smoothDiag (d : Design) (i : Nat) (m : Member) : List String :=
  collectFrom (fun j (p : Segment × Segment) => check (Smooth d p.1 p.2)
    (fun _ => s!"{memberWhere i m}: {segmentKind p.1} segment {j} and {segmentKind p.2} segment {j+1} meet at node {quote (d.nodeName p.1.stop)} with a kink of about {kinkDegrees d p.1 p.2}°; one member must be one smooth tube, so model a mitred joint as separate members")) 0 (pairs m.segments)

theorem segRefsDiag_eq_nil (d : Design) (i : Nat) (m : Member) :
    segRefsDiag d i m = [] ↔ ∀ s ∈ m.segments, RefsOK d s := by
  unfold segRefsDiag
  exact collectFrom_eq_nil _ (RefsOK d) (fun _ _ => check_eq_nil _ _) _ _

theorem linkedDiag_eq_nil (d : Design) (i : Nat) (m : Member) :
    linkedDiag d i m = [] ↔ ∀ p ∈ pairs m.segments, p.1.stop = p.2.start := by
  unfold linkedDiag
  exact collectFrom_eq_nil _ (fun (p : Segment × Segment) => p.1.stop = p.2.start)
    (fun _ _ => check_eq_nil _ _) _ _

theorem arcsDiag_eq_nil (d : Design) (i : Nat) (m : Member) :
    arcsDiag d i m = [] ↔ ∀ s ∈ m.segments, ArcOK d s := by
  unfold arcsDiag
  exact collectFrom_eq_nil _ (ArcOK d) (fun _ _ => check_eq_nil _ _) _ _

theorem smoothDiag_eq_nil (d : Design) (i : Nat) (m : Member) :
    smoothDiag d i m = [] ↔ ∀ p ∈ pairs m.segments, Smooth d p.1 p.2 := by
  unfold smoothDiag
  exact collectFrom_eq_nil _ (fun (p : Segment × Segment) => Smooth d p.1 p.2)
    (fun _ _ => check_eq_nil _ _) _ _

def memberDiag (d : Design) (i : Nat) (m : Member) : List String :=
  check (m.segments ≠ []) (fun _ => s!"{memberWhere i m}: has no segments") ++
  segRefsDiag d i m ++
  linkedDiag d i m ++
  check m.nodeSeq.Nodup
    (fun _ => s!"{memberWhere i m}: the centreline passes through node(s) {(duplicates (m.nodeSeq.map d.nodeName)).map quote} more than once; a member must be an open tube (no closed loops, no zero-length segments)") ++
  arcsDiag d i m ++
  smoothDiag d i m ++
  check (SectionOK m.profile)
    (fun _ => s!"{memberWhere i m}.section: od {fmt m.profile.od} mm, wall {fmt m.profile.wall} mm; need {fmt Limits.odMin} ≤ od ≤ {fmt Limits.odMax}, {fmt Limits.wallMin} ≤ wall ≤ {fmt Limits.wallMax}, and 2 × wall < od (check units: millimetres)")

theorem memberDiag_eq_nil (d : Design) (i : Nat) (m : Member) :
    memberDiag d i m = [] ↔ MemberOK d m := by
  rw [MemberOK.iff]
  simp only [memberDiag, List.append_eq_nil_iff, check_eq_nil, segRefsDiag_eq_nil,
    linkedDiag_eq_nil, arcsDiag_eq_nil, smoothDiag_eq_nil, and_assoc]

def membersDiag (d : Design) : List String :=
  collectFrom (memberDiag d) 0 d.members

def steeringDiag (d : Design) : List String :=
  collectFrom (fun _ s => check (SteeringOK s)
    (fun _ => s!"steeringWheel: need center within ±{fmt Limits.coord} mm, a non-zero normal, and {fmt Limits.steeringRadiusMin} ≤ outerRadius ≤ {fmt Limits.steeringRadiusMax} mm (got outerRadius {fmt s.outerRadius})")) 0 d.steeringWheel.toList

def wheelsDiag (d : Design) : List String :=
  collectFrom (fun i w => check (WheelOK w)
    (fun _ => s!"wheels[{i}] ({w.position.toString}): need center within ±{fmt Limits.coord} mm, a non-zero axis, {fmt Limits.wheelRadiusMin} ≤ radius ≤ {fmt Limits.wheelRadiusMax} mm and {fmt Limits.wheelWidthMin} ≤ width ≤ {fmt Limits.wheelWidthMax} mm (got radius {fmt w.radius}, width {fmt w.width})")) 0 d.wheels

def wheelSetDiag (d : Design) : List String :=
  check (WheelSetOK d.wheels)
    (fun _ => s!"wheels: give either no wheels or exactly one each of FL, FR, RL, RR (got {d.wheels.map (·.position.toString)})")

def certificatesDiag (d : Design) : List String :=
  collectFrom (fun i c => check (CertOK c)
    (fun _ => s!"certificates[{i}]: need a rule id like F.8.8.2.a (got {quote c.rule}), a quantity and optional subject {idRule}, a non-empty source, and |value| ≤ {fmt Limits.certValue}")) 0 d.certificates

def templateDiag (d : Design) : List String :=
  collectFrom (fun _ t => check (TemplateOK t)
    (fun _ => s!"driverTemplate: every centre must be within ±{fmt Limits.coord} mm (got hip {fmtVec t.hip}, shoulder {fmtVec t.shoulder}, head {fmtVec t.head})")) 0 d.driverTemplate.toList

/-- Every problem with a design, as messages naming the JSON location. -/
def diagnose (d : Design) : List String :=
  nodeIdsDiag d ++ nodeBoundsDiag d ++ nodeIdsUniqueDiag d ++ nodesSeparatedDiag d ++
  memberIdsDiag d ++ memberIdsUniqueDiag d ++ membersDiag d ++
  steeringDiag d ++ wheelsDiag d ++ wheelSetDiag d ++ certificatesDiag d ++ templateDiag d

theorem nodeIdsDiag_eq_nil (d : Design) :
    nodeIdsDiag d = [] ↔ ∀ n ∈ d.nodes, validId n.id = true := by
  unfold nodeIdsDiag
  exact collectFrom_eq_nil _ (fun (n : Node) => validId n.id = true) (fun _ _ => check_eq_nil _ _) _ _

theorem nodeBoundsDiag_eq_nil (d : Design) :
    nodeBoundsDiag d = [] ↔ ∀ n ∈ d.nodes, InBounds n.pos := by
  unfold nodeBoundsDiag
  exact collectFrom_eq_nil _ (fun (n : Node) => InBounds n.pos) (fun _ _ => check_eq_nil _ _) _ _

theorem nodesSeparatedDiag_eq_nil (d : Design) :
    nodesSeparatedDiag d = [] ↔ ∀ p ∈ allPairs d.nodes, Separated p.1 p.2 := by
  unfold nodesSeparatedDiag
  exact collectFrom_eq_nil _ (fun (p : Node × Node) => Separated p.1 p.2) (fun _ _ => check_eq_nil _ _) _ _

theorem memberIdsDiag_eq_nil (d : Design) :
    memberIdsDiag d = [] ↔ ∀ m ∈ d.members, validId m.id = true := by
  unfold memberIdsDiag
  exact collectFrom_eq_nil _ (fun (m : Member) => validId m.id = true) (fun _ _ => check_eq_nil _ _) _ _

theorem membersDiag_eq_nil (d : Design) :
    membersDiag d = [] ↔ ∀ m ∈ d.members, MemberOK d m := by
  unfold membersDiag
  exact collectFrom_eq_nil _ (MemberOK d) (memberDiag_eq_nil d) _ _

theorem steeringDiag_eq_nil (d : Design) :
    steeringDiag d = [] ↔ ∀ s ∈ d.steeringWheel.toList, SteeringOK s := by
  unfold steeringDiag
  exact collectFrom_eq_nil _ SteeringOK (fun _ _ => check_eq_nil _ _) _ _

theorem wheelsDiag_eq_nil (d : Design) :
    wheelsDiag d = [] ↔ ∀ w ∈ d.wheels, WheelOK w := by
  unfold wheelsDiag
  exact collectFrom_eq_nil _ WheelOK (fun _ _ => check_eq_nil _ _) _ _

theorem certificatesDiag_eq_nil (d : Design) :
    certificatesDiag d = [] ↔ ∀ c ∈ d.certificates, CertOK c := by
  unfold certificatesDiag
  exact collectFrom_eq_nil _ CertOK (fun _ _ => check_eq_nil _ _) _ _

theorem templateDiag_eq_nil (d : Design) :
    templateDiag d = [] ↔ ∀ t ∈ d.driverTemplate.toList, TemplateOK t := by
  unfold templateDiag
  exact collectFrom_eq_nil _ TemplateOK (fun _ _ => check_eq_nil _ _) _ _

/-- The diagnostics are empty exactly when the design is well-formed. -/
theorem diagnose_eq_nil_iff (d : Design) : diagnose d = [] ↔ d.WellFormed := by
  rw [Design.WellFormed.iff]
  simp only [diagnose, List.append_eq_nil_iff, nodeIdsUniqueDiag, memberIdsUniqueDiag,
    wheelSetDiag, check_eq_nil, nodeIdsDiag_eq_nil, nodeBoundsDiag_eq_nil,
    nodesSeparatedDiag_eq_nil, memberIdsDiag_eq_nil, membersDiag_eq_nil, steeringDiag_eq_nil,
    wheelsDiag_eq_nil, certificatesDiag_eq_nil, templateDiag_eq_nil, and_assoc]

end Chassis

namespace Chassis.Design.WellFormed

/-! ## Facts later rule checks can use directly -/

variable {d : Design} (h : d.WellFormed)
include h

theorem segment_start_lt {m : Member} (hm : m ∈ d.members) {s : Segment} (hs : s ∈ m.segments) :
    s.start < d.nodes.length :=
  ((h.members m hm).refs s hs).1

theorem segment_stop_lt {m : Member} (hm : m ∈ d.members) {s : Segment} (hs : s ∈ m.segments) :
    s.stop < d.nodes.length :=
  ((h.members m hm).refs s hs).2

theorem member_nonempty {m : Member} (hm : m ∈ d.members) : m.segments ≠ [] :=
  (h.members m hm).nonempty

theorem member_section {m : Member} (hm : m ∈ d.members) :
    Limits.odMin ≤ m.profile.od ∧ 2 * m.profile.wall < m.profile.od :=
  ⟨(h.members m hm).profile.1, (h.members m hm).profile.2.2.2.2⟩

end Chassis.Design.WellFormed
