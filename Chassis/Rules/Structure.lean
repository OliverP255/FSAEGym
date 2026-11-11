import Chassis.Rules.Frame

/-!
# Batch D: which tubes exist and how they join
-/

namespace Chassis

def sideF (sd : Side) (v : Tri) (detail : String) : Finding :=
  { subject := s!"{sd.toString} side", verdict := v, detail := detail }

/-! ## F.5.6.1 both hoops present -/

def F_5_6_1 : CheckEntry where
  id := "F.5.6.1"
  statement := "the frame has at least one Main Hoop member and at least one Front Hoop member"
  decide d := Tri.ofBool (!(d.withRole .mainHoop).isEmpty && !(d.withRole .frontHoop).isEmpty)
  explain d :=
    let ok := !(d.withRole .mainHoop).isEmpty && !(d.withRole .frontHoop).isEmpty
    [{ subject := "hoops", verdict := Tri.ofBool ok,
       detail := s!"{(d.withRole .mainHoop).length} Main Hoop and {(d.withRole .frontHoop).length} Front Hoop member(s)" }]

/-! ## F.5.8.2, F.5.7.3: hoops reach the lowest frame member on both sides -/

/-- On side `sd`, some end of a member with role `hoop` lies on a lower side impact member. -/
def hoopFootTri (d : Design) (hoop : Role) (sd : Side) : Tri :=
  Tri.any (d.withRole hoop) fun h => Tri.any (h.ends d) fun e =>
    (Tri.ofBool (sd.has e)).and (onRoleTri d e .sideImpactLower)

def hoopFeetFindings (d : Design) (hoop : Role) : List Finding :=
  Side.all.map fun sd =>
    { subject := s!"{hoop.toString}, {sd.toString} side", verdict := hoopFootTri d hoop sd,
      detail := "an end of the hoop lies on a lower side impact member on this side" }

def F_5_8_2 : CheckEntry where
  id := "F.5.8.2"
  reading := "ends on lower side impact members"
  statement := "on each side, an end of the Main Hoop lies on a lower side impact member (taken as the lowest " ++
    "Frame Member at the hoop)"
  decide d := Tri.all Side.all (hoopFootTri d .mainHoop)
  explain d := hoopFeetFindings d .mainHoop

def F_5_7_3 : CheckEntry where
  id := "F.5.7.3"
  reading := "ends on lower side impact members"
  statement := "on each side, an end of a Front Hoop member lies on a lower side impact member (taken as the " ++
    "lowest Frame Member at the hoop)"
  decide d := Tri.all Side.all (hoopFootTri d .frontHoop)
  explain d := hoopFeetFindings d .frontHoop

/-! ## Braces: F.5.9.2, F.5.9.6, F.6.3.2, F.6.3.3, F.6.3.6 -/

/-- On side `sd`, some brace (role `brace`) has an end `e` on the hoop with the
other end strictly ahead of (`forward`) or anywhere off (`¬forward`) e in x. -/
def braceOnSideTri (d : Design) (brace hoop : Role) (forward : Bool) (sd : Side) : Tri :=
  Tri.any (d.withRole brace) fun b =>
    match b.ends d with
    | [p, q] =>
      let ok (e o : Vec3) : Tri :=
        ((Tri.ofBool (sd.has e)).and (onRoleTri d e hoop)).and
          (Tri.ofBool (if forward then decide (e.x < o.x) else decide (e.x ≠ o.x)))
      (ok p q).or (ok q p)
    | _ => .no

def F_5_9_2 : CheckEntry where
  id := "F.5.9.2"
  statement := "on each side, a Main Hoop Brace has an end on the Main Hoop and extends forward or rearward " ++
    "(its other end has a different x)"
  decide d := Tri.all Side.all (braceOnSideTri d .mainHoopBrace .mainHoop false)
  explain d := Side.all.map fun sd => sideF sd (braceOnSideTri d .mainHoopBrace .mainHoop false sd)
    ("Main Hoop Brace attached on this side")

def F_6_3_2 : CheckEntry where
  id := "F.6.3.2"
  statement := "on each side, a Front Hoop Brace has an end on the Front Hoop and extends forward (its other end " ++
    "is further forward)"
  decide d := Tri.all Side.all (braceOnSideTri d .frontHoopBrace .frontHoop true)
  explain d := Side.all.map fun sd => sideF sd (braceOnSideTri d .frontHoopBrace .frontHoop true sd)
    ("forward Front Hoop Brace on this side")

def straightTri (m : Member) : Tri := Tri.ofBool (!m.hasArc)

def F_5_9_6 : CheckEntry where
  id := "F.5.9.6"
  statement := "every Main Hoop Brace is straight (its centreline has no arcs)"
  decide d := Tri.all (d.withRole .mainHoopBrace) straightTri
  explain d := (d.withRole .mainHoopBrace).map fun m =>
    { subject := m.id, verdict := straightTri m, detail := if m.hasArc then "has a bend" else "straight" }

def F_6_3_6 : CheckEntry where
  id := "F.6.3.6"
  statement := "every Front Hoop Brace is straight (its centreline has no arcs)"
  decide d := Tri.all (d.withRole .frontHoopBrace) straightTri
  explain d := (d.withRole .frontHoopBrace).map fun m =>
    { subject := m.id, verdict := straightTri m, detail := if m.hasArc then "has a bend" else "straight" }

/-- F.6.3.3: an end of every Front Hoop Brace lies on the Front Bulkhead. The
rule's alternative ("a triangulated structural node") is not formalised, so a
brace that does not reach the bulkhead is undetermined, never a failure. -/
def bulkheadEndTri (d : Design) (b : Member) : Tri :=
  match Tri.any (b.ends d) fun e => onRoleTri d e .frontBulkhead with
  | .yes => .yes
  | _ => .unknown

def F_6_3_3 : CheckEntry where
  id := "F.6.3.3"
  reading := "bulkhead branch only"
  statement := "every Front Hoop Brace has an end on the Front Bulkhead (the other allowed case, a triangulated " ++
    "node, is not formalised yet and reports undetermined)"
  decide d := Tri.all (d.withRole .frontHoopBrace) (bulkheadEndTri d)
  explain d := (d.withRole .frontHoopBrace).map fun b =>
    { subject := b.id, verdict := bulkheadEndTri d b,
      detail := if bulkheadEndTri d b == .yes then "reaches the Front Bulkhead"
        else "does not reach the Front Bulkhead; whether it ends at a triangulated node is not checked yet" }

/-! ## Side impact structure: F.6.4.3, F.6.4.4.a, F.6.4.5, F.6.4.6.a -/

def sisRoles : List Role := [.sideImpactUpper, .sideImpactLower, .sideImpactDiagonal]

def sisCount (d : Design) (sd : Side) : Nat :=
  (d.withRoles sisRoles).filter (Member.onSide d sd) |>.length

def F_6_4_3 : CheckEntry where
  id := "F.6.4.3"
  statement := "each side has at least three side impact members (upper, lower or diagonal; side taken from the " ++
    "member's first node)"
  decide d := Tri.ofBool (Side.all.all fun sd => decide (3 ≤ sisCount d sd))
  explain d := Side.all.map fun sd => sideF sd (Tri.ofBool (decide (3 ≤ sisCount d sd)))
    (s!"{sisCount d sd} side impact member(s) (min 3)")

/-- On side `sd`, some member with role `r` joins the two roles: one end on `x`, the other on `y`. -/
def connectsTri (d : Design) (r : Role) (sd : Side) (onX onY : Vec3 → Tri) : Tri :=
  Tri.any (d.withRoleOn r sd) fun u =>
    match u.ends d with
    | [p, q] => ((onX p).and (onY q)).or ((onX q).and (onY p))
    | _ => .no

def F_6_4_4_a : CheckEntry where
  id := "F.6.4.4.a"
  statement := "on each side, an upper side impact member has one end on the Main Hoop and the other on the " ++
    "Front Hoop"
  decide d := Tri.all Side.all fun sd =>
    match connectsTri d .sideImpactUpper sd (onRoleTri d · .mainHoop) (onRoleTri d · .frontHoop) with
    | .no => if (d.withRoleOn .sideImpactUpper sd).length > 1 then .unknown else .no
    | t => t
  explain d := Side.all.map fun sd =>
    sideF sd (connectsTri d .sideImpactUpper sd (onRoleTri d · .mainHoop) (onRoleTri d · .frontHoop))
      ("upper side impact member from Main Hoop to Front Hoop (a member split into several pieces is " ++
       "undetermined, not failed)")

/-- `p` is within `onTol` of an end node of a member with role `r` (the bottom of a hoop). -/
def nearEndTri (d : Design) (r : Role) (p : Vec3) : Tri :=
  Tri.any (d.withRole r) fun h => Tri.any (h.ends d) fun e =>
    Tri.ofBool (decide ((p - e).normSq ≤ onTol * onTol))

def F_6_4_5 : CheckEntry where
  id := "F.6.4.5"
  statement := "on each side, a lower side impact member runs from an end of the Main Hoop (its bottom) to an " ++
    "end of a Front Hoop member (its bottom)"
  decide d := Tri.all Side.all fun sd =>
    connectsTri d .sideImpactLower sd (nearEndTri d .mainHoop) (nearEndTri d .frontHoop)
  explain d := Side.all.map fun sd =>
    sideF sd (connectsTri d .sideImpactLower sd (nearEndTri d .mainHoop) (nearEndTri d .frontHoop))
      "lower side impact member from the bottom of the Main Hoop to the bottom of the Front Hoop"

/-- Largest x of a member's nodes. -/
def maxNodeX (d : Design) (ms : List Member) : Rat :=
  (ms.flatMap fun m => m.segments.flatMap fun s => [(s.a d).x, (s.b d).x]).foldl max (-10000)

def minNodeX (d : Design) (ms : List Member) : Rat :=
  (ms.flatMap fun m => m.segments.flatMap fun s => [(s.a d).x, (s.b d).x]).foldl min 10000

/-- A diagonal joins an upper and a lower side impact member, with both ends
between the Main Hoop and the Front Hoop in x: strictly (`strict`) or allowing
the ends to sit at the hoops' nodes. -/
def diagonalTri (d : Design) (strict : Bool) (g : Member) : Tri :=
  let xm := maxNodeX d (d.withRole .mainHoop)
  let xf := minNodeX d (d.withRole .frontHoop)
  match g.ends d with
  | [p, q] =>
    let joins := ((onRoleTri d p .sideImpactUpper).and (onRoleTri d q .sideImpactLower)).or
      ((onRoleTri d q .sideImpactUpper).and (onRoleTri d p .sideImpactLower))
    let between (x : Rat) : Bool := if strict then decide (xm < x ∧ x < xf) else decide (xm ≤ x ∧ x ≤ xf)
    joins.and (Tri.ofBool (between p.x && between q.x))
  | _ => .no

def diagonalFindings (d : Design) (strict : Bool) : List Finding :=
  (d.withRole .sideImpactDiagonal).map fun g =>
    { subject := g.id, verdict := diagonalTri d strict g,
      detail := match g.ends d with
        | [p, q] => s!"ends {pointStr p} and {pointStr q}: on upper member {triMsg ((onRoleTri d p .sideImpactUpper).or (onRoleTri d q .sideImpactUpper))}, " ++
            s!"on lower member {triMsg ((onRoleTri d p .sideImpactLower).or (onRoleTri d q .sideImpactLower))}; " ++
            s!"Main Hoop nodes up to x = {fmt3 (maxNodeX d (d.withRole .mainHoop))}, Front Hoop nodes from x = {fmt3 (minNodeX d (d.withRole .frontHoop))}"
        | _ => "no segments" }

def F_6_4_6_a : CheckEntry where
  id := "F.6.4.6.a"
  reading := "strictly between the hoops"
  statement := "there is a side impact diagonal, and every one has one end on an upper and the other on a lower " ++
    "side impact member, with both ends strictly forward of every Main Hoop node and rearward of every Front " ++
    "Hoop node"
  decide d := (Tri.ofBool (!(d.withRole .sideImpactDiagonal).isEmpty)).and
    (Tri.all (d.withRole .sideImpactDiagonal) (diagonalTri d true))
  explain d := diagonalFindings d true

def F_6_4_6_a_incl : CheckEntry where
  id := "F.6.4.6.a"
  reading := "at or between the hoops"
  statement := "there is a side impact diagonal, and every one has one end on an upper and the other on a lower " ++
    "side impact member, with both ends at or forward of the Main Hoop nodes and at or rearward of the Front " ++
    "Hoop nodes (a diagonal ending at a hoop node counts)"
  decide d := (Tri.ofBool (!(d.withRole .sideImpactDiagonal).isEmpty)).and
    (Tri.all (d.withRole .sideImpactDiagonal) (diagonalTri d false))
  explain d := diagonalFindings d false

/-! ## F.6.2.3: three bulkhead supports per side -/

def F_6_2_3_count : CheckEntry where
  id := "F.6.2.3"
  reading := "three members each side"
  statement := "each side has at least three Front Bulkhead Support members (side from the member's first node); " ++
    "their arrangement (upper, lower, diagonal; triangulation) is not formalised yet"
  decide d := Tri.ofBool (Side.all.all fun sd => decide (3 ≤ (d.withRoleOn .frontBulkheadSupport sd).length))
  explain d := Side.all.map fun sd =>
    sideF sd (Tri.ofBool (decide (3 ≤ (d.withRoleOn .frontBulkheadSupport sd).length)))
      s!"{(d.withRoleOn .frontBulkheadSupport sd).length} support member(s) (min 3)"

/-! ## F.6.5.1.b shoulder harness bar on the Main Hoop, both sides -/

def shbTri (d : Design) (m : Member) : Tri :=
  match m.ends d with
  | [p, q] => ((onRoleTri d p .mainHoop).and (onRoleTri d q .mainHoop)).and
      (Tri.ofBool (decide (p.y * q.y < 0)))
  | _ => .no

def F_6_5_1_b : CheckEntry where
  id := "F.6.5.1.b"
  statement := "every Shoulder Harness Mounting Bar has both ends on the Main Hoop, one on each side"
  decide d := (Tri.ofBool (!(d.withRole .shoulderHarnessBar).isEmpty)).and
    (Tri.all (d.withRole .shoulderHarnessBar) (shbTri d))
  explain d := (d.withRole .shoulderHarnessBar).map fun m =>
    { subject := m.id, verdict := shbTri d m, detail := "both ends on the Main Hoop, on opposite sides" }

/-! ## F.6.6.2.a/b: brace supports at the side impact nodes -/

/-- On side `sd`: some Main Hoop Bracing Support member has an end within
`onTol` of a point where a member with role `r` has an end on the Main Hoop. -/
def supportAtNodeTri (d : Design) (r : Role) (sd : Side) : Tri :=
  Tri.any (d.withRole .mainHoopBraceSupport) fun s => Tri.any (s.ends d) fun e =>
    (Tri.ofBool (sd.has e)).and (Tri.any (d.withRole r) fun u => Tri.any (u.ends d) fun f =>
      (onRoleTri d f .mainHoop).and (Tri.ofBool (decide ((e - f).normSq ≤ onTol * onTol))))

def F_6_6_2_a : CheckEntry where
  id := "F.6.6.2.a"
  statement := "on each side, a Main Hoop Bracing Support member ends where an upper side impact member meets " ++
    "the Main Hoop"
  decide d := Tri.all Side.all (supportAtNodeTri d .sideImpactUpper)
  explain d := Side.all.map fun sd => sideF sd (supportAtNodeTri d .sideImpactUpper sd)
    ("upper support at the upper side impact node")

def F_6_6_2_b : CheckEntry where
  id := "F.6.6.2.b"
  statement := "on each side, a Main Hoop Bracing Support member ends where a lower side impact member meets " ++
    "the Main Hoop"
  decide d := Tri.all Side.all (supportAtNodeTri d .sideImpactLower)
  explain d := Side.all.map fun sd => sideF sd (supportAtNodeTri d .sideImpactLower sd)
    ("lower support at the lower side impact node")

/-! ## F.5.10.1.a head restraint protection at the brace nodes -/

def hrpTri (d : Design) (m : Member) : Tri :=
  Tri.all (m.ends d) fun e => Tri.any (d.withRole .mainHoopBrace) fun b => Tri.any (b.ends d) fun f =>
    (onRoleTri d f .mainHoop).and (Tri.ofBool (decide ((e - f).normSq ≤ onTol * onTol)))

def F_5_10_1_a : CheckEntry where
  id := "F.5.10.1.a"
  statement := "every end of a Head Restraint Protection member (if any) is where a Main Hoop Brace meets the " ++
    "Main Hoop"
  decide d := Tri.all (d.withRole .headRestraintProtection) (hrpTri d)
  explain d := (d.withRole .headRestraintProtection).map fun m =>
    { subject := m.id, verdict := hrpTri d m, detail := "ends at the brace nodes" }

end Chassis
