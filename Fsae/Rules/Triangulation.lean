import Chassis.Rules.Structure

/-!
# Triangulation (F.1.17): F.6.4.6.b, F.6.2.3.d, F.6.6.2, F.5.6.2, F.5.6.3, F.5.9.3

A *bay* is read in side view (x, z) as a polygon of frame nodes. Two points are
*joined* when both lie, within `onTol` (the exporter's merge tolerance), on one
straight segment of a structural member. A bay is *triangulated* when it splits,
along joined chords, into triangles whose sides are chains of joined points,
every triangle wound the same way in side view and thicker than `onTol` (no corner
within `onTol` of the line through the other two). A node in
the middle of a triangle's side (within `onTol` of it in side view) is a
straight-through node, not a corner. Only passes are claimed.
-/

namespace Chassis

/-! ## Joined points and triangles -/

/-- Twice the signed area of the triangle a b c in side view. -/
def orientS (a b c : Vec3) : Rat := (b.x - a.x) * (c.z - a.z) - (b.z - a.z) * (c.x - a.x)

/-- Squared side-view length of a b. -/
def sideLen2 (a b : Vec3) : Rat := (b.x - a.x) * (b.x - a.x) + (b.z - a.z) * (b.z - a.z)

/-- In side view, no corner of a b c lies within `onTol` of the line through the other two
(each height of the triangle exceeds `onTol`). -/
def ThickP (a b c : Vec3) : Prop :=
  onTol * onTol * sideLen2 a b < orientS a b c * orientS a b c ∧
    onTol * onTol * sideLen2 b c < orientS a b c * orientS a b c ∧
    onTol * onTol * sideLen2 c a < orientS a b c * orientS a b c

instance (a b c : Vec3) : Decidable (ThickP a b c) := by unfold ThickP; infer_instance

/-- The side view of a point, as a point in the y = 0 plane. -/
def flatS (p : Vec3) : Vec3 := ⟨p.x, 0, p.z⟩

/-- In side view, `v` lies on the segment a b (within `onTol`). -/
def nearSide (a b v : Vec3) : Bool := decide (lineDist2 (flatS v) (flatS a) (flatS b) ≤ onTol * onTol)

/-- Does `p` lie on the straight segment `s` (within `onTol`)? Arcs never count. -/
def onLine (d : Design) (p : Vec3) : Segment → Bool
  | s@(.line ..) => onPieceTri d p s == .yes
  | .arc .. => false

/-- The straight segments of structural members that `p` lies on. -/
def segsAt (d : Design) (p : Vec3) : List Segment :=
  (d.members.filter (·.isStructural)).flatMap fun m => m.segments.filter (onLine d p)

/-- `p` and `q` both lie on one straight segment of a structural member. -/
def joined (d : Design) (p q : Vec3) : Bool := (segsAt d p).any (onLine d q)

/-- The joined pairs among the points of `P` (computed once per bay; the search looks them up). -/
def joinedPairs (d : Design) (P : List Vec3) : List (Vec3 × Vec3) :=
  P.flatMap fun a => let sa := segsAt d a; (P.filter fun b => sa.any (onLine d b)).map (a, ·)

/-- The polygon read from its `r`-th point. -/
def rotL (P : List Vec3) (r : Nat) : List Vec3 := P.drop r ++ P.take r

/-- Every side of the polygon (consecutive points, cyclically) is joined. -/
def edgesOK (J : List (Vec3 × Vec3)) (P : List Vec3) : Bool := (P.zip (rotL P 1)).all fun e => J.contains e

/-- Ways to pick one element of a list: (before, it, after). -/
def picks {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (picks xs).map fun (l, y, r) => (x :: l, y, r)

/-- Read from its first point, `P` is a triangle a b c (wound as `σ` says) with any other points
on its sides; all its sides are joined. -/
def triangleOK (J : List (Vec3 × Vec3)) (σ : Rat) (P : List Vec3) : Bool :=
  match P with
  | [] => false
  | a :: rest => ((picks rest).any fun (ab, b, rest2) => (picks rest2).any fun (bc, c, ca) =>
      decide (0 < σ * orientS a b c) && decide (ThickP a b c) && ab.all (nearSide a b) && bc.all (nearSide b c) && ca.all (nearSide c a)) &&
    edgesOK J P

/-- Twice the signed area of the polygon in side view (its winding). -/
def areaS (P : List Vec3) : Rat := ((P.zip (rotL P 1)).map fun e => e.1.x * e.2.z - e.2.x * e.1.z).foldl (· + ·) 0

/-- Search for a split of `P` into triangles along joined chords (`n` levels deep). -/
def triangulatedOK (J : List (Vec3 × Vec3)) (σ : Rat) : Nat → List Vec3 → Bool
  | 0, _ => false
  | n + 1, P => (List.range P.length).any fun r =>
    triangleOK J σ (rotL P r) ||
    match rotL P r with
    | [] => false
    | a :: rest => (picks rest).any fun (l1, b, l2) =>
        !l1.isEmpty && !l2.isEmpty && J.contains (a, b) &&
        -- only chords leaving both halves wound like the whole (prunes chords along a side)
        decide (0 < σ * areaS (a :: l1 ++ [b])) && decide (0 < σ * areaS (b :: l2 ++ [a])) &&
        triangulatedOK J σ n (a :: l1 ++ [b]) && triangulatedOK J σ n (b :: l2 ++ [a])

/-- Searched with the polygon's own winding. -/
def bayTriangulated (d : Design) (P : List Vec3) : Bool :=
  if 0 < areaS P then triangulatedOK (joinedPairs d P) 1 P.length P
  else if areaS P < 0 then triangulatedOK (joinedPairs d P) (-1) P.length P
  else false

/-! ## Bays -/

/-- The end nodes of every segment of every structural member, without repeats. -/
def frameNodes (d : Design) : List Vec3 :=
  ((d.members.filter (·.isStructural)).flatMap fun m =>
    m.segments.flatMap fun s => [d.pos s.start, d.pos s.stop]).eraseDups

/-- Frame nodes on the segment a b (within `onTol`) other than its ends, in order from a. -/
def sideNodes (d : Design) (a b : Vec3) : List Vec3 :=
  let inner := (frameNodes d).filter fun p =>
    decide (lineDist2 p a b ≤ onTol * onTol) && decide (onTol * onTol < (p - a).normSq) &&
      decide (onTol * onTol < (p - b).normSq)
  inner.mergeSort fun p q => decide (Vec3.dot (p - a) (b - a) ≤ Vec3.dot (q - a) (b - a))

/-- Corners with a corner closer than `onTol` to the next one dropped. -/
def mergeCorners (cs : List Vec3) : List Vec3 :=
  ((cs.zip (rotL cs 1)).filter fun (a, b) => decide (onTol * onTol < (a - b).normSq)).map (·.1)

/-- The bay polygon with these corners: each corner, then the frame nodes on the way to the next. -/
def bayPoly (d : Design) (cs : List Vec3) : List Vec3 :=
  ((mergeCorners cs).zip (rotL (mergeCorners cs) 1)).flatMap fun (a, b) => a :: sideNodes d a b

/-- A member's two end nodes, rear (smaller x) first. -/
def rearFront (d : Design) (m : Member) : Option (Vec3 × Vec3) :=
  match m.ends d with
  | [a, b] => if a.x ≤ b.x then some (a, b) else some (b, a)
  | _ => none

/-- The bay between a lower and an upper member: lower rear, lower front, upper front, upper rear
(corners closer than `onTol` merged), closed by whatever joins their ends. -/
def bayBetween (d : Design) (lower upper : Member) : Option (List Vec3) :=
  match rearFront d lower, rearFront d upper with
  | some (lr, lf), some (ur, uf) => some (bayPoly d [lr, lf, uf, ur])
  | _, _ => none

def membersOn (d : Design) (r : Role) (sd : Side) : List Member := (d.withRole r).filter (Member.onSide d sd)

/-- The side impact bay: between the side's one upper and one lower side impact member. -/
def siBay (d : Design) (sd : Side) : Option (List Vec3) :=
  match membersOn d .sideImpactLower sd, membersOn d .sideImpactUpper sd with
  | [l], [u] => bayBetween d l u
  | _, _ => none

/-- Height of a member for ordering supports: the sum of its end heights. -/
def endsZ (d : Design) (m : Member) : Rat := ((m.ends d).map (·.z)).foldl (· + ·) 0

def lowestBy (d : Design) : List Member → Option Member
  | [] => none
  | m :: ms => some (ms.foldl (fun a b => if endsZ d b < endsZ d a then b else a) m)

def highestBy (d : Design) : List Member → Option Member
  | [] => none
  | m :: ms => some (ms.foldl (fun a b => if endsZ d a < endsZ d b then b else a) m)

/-- The bay between a side's lowest and highest members with role `r` (by the sum of their end
heights): the upper and lower support members. -/
def supportBay (d : Design) (r : Role) (sd : Side) : Option (List Vec3) :=
  match lowestBy d (membersOn d r sd), highestBy d (membersOn d r sd) with
  | some l, some u => if l.id == u.id then none else bayBetween d l u
  | _, _ => none

/-- Every side's bay exists and is triangulated. -/
def baysTri (bay : Side → Option (List Vec3)) (d : Design) : Tri :=
  if Side.all.all fun sd => match bay sd with
    | some P => bayTriangulated d P
    | none => false
  then .yes else .unknown

def showS (p : Vec3) : String := s!"({fmt3 p.x}, {fmt3 p.z})"

def bayFindings (name : String) (bay : Side → Option (List Vec3)) (d : Design) : List Finding :=
  Side.all.map fun sd => match bay sd with
    | none => sideF sd .unknown s!"no {name} bay: the members that bound it are not found"
    | some P =>
      let ok := bayTriangulated d P
      sideF sd (if ok then .yes else .unknown)
        (s!"{name} bay, side view (x, z): " ++ ", ".intercalate (P.map showS) ++
          (if ok then "; split into triangles of joined straight member pieces"
           else if !edgesOK (joinedPairs d P) P then "; some side of the bay is not one straight piece of a structural member"
           else "; no split into triangles of joined straight member pieces was found"))

def triStatement (bay : String) : String :=
  s!"on each side, {bay} is triangulated in side view: it splits, along straight pieces of structural members, " ++
    "into triangles whose sides are straight pieces of structural members (points within onTol of one straight " ++
    "segment), all wound the same way and each thicker than onTol (no corner within onTol of the line through the other " ++
    "two); a node within onTol of a triangle's side in side " ++
    "view is straight-through, not a corner"

def F_6_4_6_b : CheckEntry where
  id := "F.6.4.6.b"
  statement := triStatement "the bay between its upper and lower side impact members (one of each; corners at " ++
    "their ends, closed by whatever joins the ends)"
  decide d := baysTri (siBay d) d
  explain d := bayFindings "side impact" (siBay d) d

def F_6_2_3_d : CheckEntry where
  id := "F.6.2.3.d"
  statement := triStatement "the bay between its upper and lower Front Bulkhead Support members (the side's " ++
    "frontBulkheadSupport members with the highest and lowest sums of end heights; corners at their ends)"
  decide d := baysTri (supportBay d .frontBulkheadSupport) d
  explain d := bayFindings "front bulkhead support" (supportBay d .frontBulkheadSupport) d

def F_6_6_2 : CheckEntry where
  id := "F.6.6.2"
  reading := "triangulation"
  statement := triStatement "the bay between its upper and lower Main Hoop Brace Support members (the side's " ++
    "mainHoopBraceSupport members with the highest and lowest sums of end heights; corners at their ends, " ++
    "a shared end counted once)"
  decide d := baysTri (supportBay d .mainHoopBraceSupport) d
  explain d := bayFindings "main hoop brace support" (supportBay d .mainHoopBraceSupport) d

/-! ## F.5.6.2 hoops triangulated into the Primary Structure -/

def F_5_6_2 : CheckEntry where
  id := "F.5.6.2"
  statement := "each hoop, on each side, bounds triangulated bays fore and aft: the side impact bay (both hoops), " ++
    "the front bulkhead support bay (Front Hoop) and the main hoop brace support bay (Main Hoop), each " ++
    "triangulated as F.6.4.6.b, F.6.2.3.d and F.6.6.2 read it"
  decide d :=
    if baysTri (siBay d) d == .yes && baysTri (supportBay d .frontBulkheadSupport) d == .yes &&
      baysTri (supportBay d .mainHoopBraceSupport) d == .yes then .yes else .unknown
  explain d := bayFindings "side impact" (siBay d) d ++
    bayFindings "front bulkhead support" (supportBay d .frontBulkheadSupport) d ++
    bayFindings "main hoop brace support" (supportBay d .mainHoopBraceSupport) d

/-! ## F.5.6.3 hoop bends below the braces

A bend is an arc of a hoop, or a node where two straight segments of a hoop meet
at an angle. It is below the braces if some point of it is lower than the
highest end of any of that hoop's braces. It is triangulated at a side view
node if a frame node lies on it (within `onTol`) and is a corner of a triangle
of joined points thicker than `onTol` in side view. (b), 25 mm from an
Attachment point (F.7.8), concerns monocoque attachments. -/

inductive Bend where
  | arc (i : Nat) (v : Vec3) (j : Nat)
  | kink (p : Vec3)

def show3 (p : Vec3) : String := s!"({fmt3 p.x}, {fmt3 p.y}, {fmt3 p.z})"

def Bend.show (d : Design) : Bend → String
  | .arc i _ j => s!"arc from {show3 (d.pos i)} to {show3 (d.pos j)}"
  | .kink p => s!"kink at {show3 p}"

def arcOf : Segment → Option Bend
  | .arc i v j => some (.arc i v j)
  | .line .. => none

/-- Two straight segments meeting at an angle. -/
def kinkAt (d : Design) : Segment × Segment → Option Bend
  | (.line i j, .line k l) =>
    if Vec3.cross (d.pos j - d.pos i) (d.pos l - d.pos k) == Vec3.zero then none else some (.kink (d.pos j))
  | _ => none

def hoopBends (d : Design) (m : Member) : List Bend :=
  m.segments.filterMap arcOf ++ (m.segments.zip m.segments.tail).filterMap (kinkAt d)

/-- On an arc, `f(p) = g·p + h ≥ 0` for each of: the tangent line at either end
(`(p − c)·(A − c) ≤ R²`, and the same at B with R² replaced by the mean of the two
radii squared), and the chord side; the plane `(p − c)·n = 0` holds with equality.
Writing `e_z = a·g_i + b·g_j + k·n` with `a, b ≥ 0` (Cramer's rule, then checked)
gives `p.z ≥ −(a·h_i + b·h_j + k·h_n)`. -/
def certCheck (gi gj n : Vec3) (hi hj hn a b k : Rat) : Option Rat :=
  if 0 ≤ a ∧ 0 ≤ b ∧ Vec3.smul a gi + Vec3.smul b gj + Vec3.smul k n = ⟨0, 0, 1⟩ then
    some (-(a * hi + b * hj + k * hn))
  else none

def certLow (gi gj n : Vec3) (hi hj hn : Rat) : Option Rat :=
  let ez : Vec3 := ⟨0, 0, 1⟩
  let det := Vec3.dot gi (Vec3.cross gj n)
  if det = 0 then none else
    certCheck gi gj n hi hj hn (Vec3.dot ez (Vec3.cross gj n) / det) (Vec3.dot gi (Vec3.cross ez n) / det)
      (Vec3.dot gi (Vec3.cross gj ez) / det)

/-- A lower bound on the height of the arc from `A` through `v` to `B`: the best of the circle's
lowest point and the tangent and chord certificates, and no higher than either end. -/
def arcLow (d : Design) (i : Nat) (v : Vec3) (j : Nat) : Rat :=
  let A := d.pos i
  let B := d.pos j
  let c := circumcentre A v B
  let n := arcAxis A v B
  let R2 := (A - c).normSq
  let RB2 := (B - c).normSq
  let m := Vec3.cross n (B - A)
  let g1 := c - A
  let h1 := R2 + Vec3.dot c (A - c)
  let g2 := c - B
  let h2 := (R2 + RB2) / 2 + Vec3.dot c (B - c)
  let g3 := Vec3.smul (-1) m
  let h3 := Vec3.dot A m
  let hn := -Vec3.dot c n
  let certs := [certLow g1 g2 n h1 h2 hn, certLow g1 g3 n h1 h3 hn, certLow g2 g3 n h2 h3 hn].filterMap id
  min (min A.z B.z) (certs.foldl max (-(pairsSupI d Dir.down [(0, .arc i v j)]).hi))

/-- A lower bound on the height of every point of the bend. -/
def bendLow (d : Design) : Bend → Rat
  | .arc i v j => arcLow d i v j
  | .kink p => p.z

def optMaxQ : List Rat → Option Rat
  | [] => none
  | x :: xs => some (xs.foldl max x)

/-- The highest end of any member with role `r`. -/
def braceTop (d : Design) (r : Role) : Option Rat := optMaxQ (((d.withRole r).flatMap (·.ends d)).map (·.z))

/-- `n` lies on the bend (within `onTol`). -/
def nearBend (d : Design) (n : Vec3) : Bend → Bool
  | .arc i v j => onPieceTri d n (.arc i v j) == .yes
  | .kink p => decide ((n - p).normSq ≤ onTol * onTol)

/-- Some frame node on the bend is a corner of a triangle of joined points, thicker than `onTol` in side view. -/
def triAt (d : Design) (b : Bend) : Bool :=
  let ns := frameNodes d
  ns.any fun n => nearBend d n b && (let sn := segsAt d n
    ns.any fun p => sn.any (onLine d p) && (let sp := segsAt d p
      ns.any fun q => sp.any (onLine d q) && sn.any (onLine d q) && decide (ThickP n p q)))

def bendOK (d : Design) (h : Rat) (b : Bend) : Bool := !decide (bendLow d b < h) || triAt d b

def hoopBendsTri (d : Design) (hoop brace : Role) : Tri :=
  match braceTop d brace with
  | none => .unknown
  | some h =>
    if !(d.withRole hoop).isEmpty && (d.withRole hoop).all fun m => (hoopBends d m).all (bendOK d h)
    then .yes else .unknown

def F_5_6_3 : CheckEntry where
  id := "F.5.6.3"
  statement := "every bend of a hoop (an arc, or two straight segments meeting at an angle) with a point lower than " ++
    "the highest end of that hoop's braces is triangulated at a side view node: a frame node on the bend (within " ++
    "onTol) is a corner of a triangle of straight member pieces thicker than onTol in side view; (b) is about " ++
    "monocoque attachment points (F.7.8), so it is not used for a tube frame"
  decide d := if hoopBendsTri d .mainHoop .mainHoopBrace == .yes && hoopBendsTri d .frontHoop .frontHoopBrace == .yes
    then .yes else .unknown
  explain d := [(Role.mainHoop, Role.mainHoopBrace, "Main Hoop"), (Role.frontHoop, Role.frontHoopBrace, "Front Hoop")].flatMap
    fun (hoop, brace, name) => match braceTop d brace with
    | none => [{ subject := name, verdict := .unknown, detail := "the hoop has no braces" }]
    | some h =>
      let bs := (d.withRole hoop).flatMap (hoopBends d)
      if bs.isEmpty then
        [({ subject := name, verdict := hoopBendsTri d hoop brace, detail := "the hoop has no bends" } : Finding)]
      else bs.map fun b =>
        { subject := s!"{name} {b.show d}",
          verdict := if bendOK d h b then .yes else .unknown,
          detail := if !decide (bendLow d b < h) then
              s!"at least {fmt3 (bendLow d b)} high, not below the highest brace end at {fmt3 h}"
            else if triAt d b then "below the braces; a frame node on it is a corner of a member triangle"
            else s!"may reach below the highest brace end at {fmt3 h}; no frame node on it is a corner of a " ++
              "member triangle thicker than onTol in side view" }

/-! ## F.5.9.3 brace direction against hoop lean

On each side, the Main Hoop's lean is the x of its highest node minus the x of
its lowest node (segment ends on that side). A brace is forward of the hoop
when its lower end is on the forward side, in side view, of the line from the
hoop's lowest to its highest node. -/

def mhNodesOn (d : Design) (sd : Side) : List Vec3 :=
  ((d.withRole .mainHoop).flatMap fun m => m.segments.flatMap fun s => [d.pos s.start, d.pos s.stop]).filter sd.has

def lowestPt : List Vec3 → Option Vec3
  | [] => none
  | p :: ps => some (ps.foldl (fun a b => if b.z < a.z then b else a) p)

def highestPt : List Vec3 → Option Vec3
  | [] => none
  | p :: ps => some (ps.foldl (fun a b => if a.z < b.z then b else a) p)

/-- The Main Hoop's lowest and highest nodes on a side. -/
def mhLine (d : Design) (sd : Side) : Option (Vec3 × Vec3) :=
  match lowestPt (mhNodesOn d sd), highestPt (mhNodesOn d sd) with
  | some b, some t => if b.z < t.z then some (b, t) else none
  | _, _ => none

/-- The lower end of a brace. -/
def braceLow (d : Design) (m : Member) : Option Vec3 := lowestPt (m.ends d)

def leanOf (bt : Vec3 × Vec3) : Rat := bt.2.x - bt.1.x

/-- Positive: `p` is forward of the line from the hoop's lowest to its highest node. -/
def fwdOf (bt : Vec3 × Vec3) (p : Vec3) : Rat :=
  (p.x - bt.1.x) * (bt.2.z - bt.1.z) - (p.z - bt.1.z) * (bt.2.x - bt.1.x)

def leanOK (bt : Vec3 × Vec3) (p : Vec3) : Bool :=
  (!decide (0 < leanOf bt) || decide (0 < fwdOf bt p)) && (!decide (leanOf bt < 0) || decide (fwdOf bt p < 0))

def leanReady (d : Design) : Bool :=
  Side.all.all fun sd => (mhLine d sd).isSome && (membersOn d .mainHoopBrace sd).all fun m => (braceLow d m).isSome

def leanAll (d : Design) : Bool :=
  Side.all.all fun sd => match mhLine d sd with
    | some bt => (membersOn d .mainHoopBrace sd).all fun m => match braceLow d m with
      | some p => leanOK bt p
      | none => false
    | none => false

def F_5_9_3 : CheckEntry where
  id := "F.5.9.3"
  statement := "on each side, in side view: if the Main Hoop leans forward (its highest node, among its segment " ++
    "ends on that side, is forward of its lowest) every Main Hoop Brace's lower end is forward of the line " ++
    "between them; if it leans rearward, rearward of it; if it is vertical, either"
  decide d := if leanReady d then Tri.ofBool (leanAll d) else .unknown
  explain d := Side.all.flatMap fun sd => match mhLine d sd with
    | none => [sideF sd .unknown "the Main Hoop has no rising pair of nodes on this side"]
    | some bt =>
      let lean := if 0 < leanOf bt then "leans forward" else if leanOf bt < 0 then "leans rearward" else "is vertical"
      (membersOn d .mainHoopBrace sd).map fun m => match braceLow d m with
        | none => { subject := m.id, verdict := .unknown, detail := "the brace has no ends" }
        | some p =>
          { subject := m.id, verdict := Tri.ofBool (leanOK bt p),
            detail := s!"the Main Hoop {lean} ({fmt3 (leanOf bt)} mm over its height); the brace's lower end " ++
              s!"{showS p} is " ++ (if 0 < fwdOf bt p then "forward of" else if fwdOf bt p < 0 then "rearward of"
                else "on") ++ " the hoop line" }

/-! ## F.6.3.3 Front Hoop Braces to the bulkhead or a triangulated node

A *triangulated structural node* is read as a frame node that is a corner of two
triangles of joined points, each thicker than `onTol` in 3D, that are not in one
plane: some corner of the second lies more than `onTol` off the first's plane.
The node is then held by triangles in two planes. The brace must reach it with
its forward end (larger x; Front Hoop Braces extend forward, F.6.3.2). -/

/-- Each height of the triangle a b c (3D) exceeds `onTol`. -/
def Thick3 (a b c : Vec3) : Prop :=
  let A := (Vec3.cross (b - a) (c - a)).normSq
  onTol * onTol * (b - a).normSq < A ∧ onTol * onTol * (c - b).normSq < A ∧ onTol * onTol * (a - c).normSq < A

instance (a b c : Vec3) : Decidable (Thick3 a b c) := by unfold Thick3; infer_instance

/-- `r` lies more than `onTol` off the plane of the triangle n p q. -/
def OffPlane (n p q r : Vec3) : Prop :=
  let N := Vec3.cross (p - n) (q - n)
  onTol * onTol * N.normSq < Vec3.dot N (r - n) * Vec3.dot N (r - n)

instance (n p q r : Vec3) : Decidable (OffPlane n p q r) := by unfold OffPlane; infer_instance

/-- Frame nodes joined to `n`. -/
def nbrs (d : Design) (n : Vec3) : List Vec3 := (frameNodes d).filter (joined d n)

/-- Thick triangles of joined frame nodes with a corner at `n`. -/
def trisAt (d : Design) (n : Vec3) : List (Vec3 × Vec3) :=
  (nbrs d n).flatMap fun p => ((nbrs d n).filter fun q => joined d p q && decide (Thick3 n p q)).map (p, ·)

/-- Some frame node within `onTol` of `e` is a corner of two member triangles not in one plane. -/
def triNodeAt (d : Design) (e : Vec3) : Bool :=
  (frameNodes d).any fun n => decide ((n - e).normSq ≤ onTol * onTol) &&
    let ts := trisAt d n
    ts.any fun t => ts.any fun u => decide (OffPlane n t.1 t.2 u.1) || decide (OffPlane n t.1 t.2 u.2)

/-- The brace's forward end (larger x). -/
def braceFwd (d : Design) (b : Member) : Option Vec3 :=
  match b.ends d with
  | [p, q] => some (if p.x ≤ q.x then q else p)
  | _ => none

def fwdTriNode (d : Design) (b : Member) : Bool :=
  match braceFwd d b with
  | some e => triNodeAt d e
  | none => false

def fhbTri (d : Design) (b : Member) : Tri :=
  if bulkheadEndTri d b == .yes || fwdTriNode d b then .yes else .unknown

def F_6_3_3 : CheckEntry where
  id := "F.6.3.3"
  statement := "every Front Hoop Brace (a) has an end on the Front Bulkhead, or (b) has its forward end (larger x) " ++
    "within onTol of a triangulated structural node: a frame node that is a corner of two triangles of straight " ++
    "structural member pieces, each thicker than onTol, not in one plane (a corner of one more than onTol off the " ++
    "other's plane)"
  decide d := Tri.all (d.withRole .frontHoopBrace) (fhbTri d)
  explain d := (d.withRole .frontHoopBrace).map fun b =>
    { subject := b.id, verdict := fhbTri d b,
      detail := if bulkheadEndTri d b == .yes then "(a) reaches the Front Bulkhead"
        else if fwdTriNode d b then "(b) its forward end is a node held by member triangles in two planes"
        else "does not reach the Front Bulkhead, and its forward end is not shown to be a node held by member " ++
          "triangles in two planes" }

/-! ## F.5.7.8 no concave sections across the Front Hoop top (should)

Read in front view (y, z), on the whole Front Hoop centreline in segment order
(stronger than "across the top"). With a turning sign σ and a side s, both ±1:
the segments chain; every arc lies in a front-view plane (its axis along x),
turns as σ says and is less than a half turn; at every node the tangent turns as
σ says or not at all; and every tangent (at each segment's ends) is nonzero in
front view with s·y ≥ 0. Under A-TURN-TOL, a wrong-way turn or wrong-sign y of
under 1e-9 rad counts as none. The tangent angle then rises monotonically within a
half turn, so the front-view centreline is convex. Only passes are claimed. -/

def fvCross (u v : Vec3) : Rat := u.y * v.z - u.z * v.y
def fvDot (u v : Vec3) : Rat := u.y * v.y + u.z * v.z

/-- A-TURN-TOL: a turn the wrong way, or a tangent's y of the wrong sign, of less than 1e-9 rad counts as
none (exported arcs pass through rounded via points, so their end tangents miss the straight pieces
by ~1e-13 rad). -/
def turnTol : Rat := 1 / 1000000000

/-- `a` is at least `−turnTol · len` (`len² = l2`): nonnegative up to A-TURN-TOL. -/
def NonnegTol (a l2 : Rat) : Prop := 0 ≤ a ∨ a * a ≤ turnTol * turnTol * l2

instance (a l2 : Rat) : Decidable (NonnegTol a l2) := by unfold NonnegTol; infer_instance

def tIn (d : Design) (s : Segment) : Vec3 := s.tangentAt d (s.a d)
def tOut (d : Design) (s : Segment) : Vec3 := s.tangentAt d (s.b d)

/-- The segment's own conditions. -/
def SegConvex (d : Design) (σ sg : Rat) (s : Segment) : Prop :=
  (NonnegTol (sg * (tIn d s).y) (fvDot (tIn d s) (tIn d s)) ∧ fvDot (tIn d s) (tIn d s) ≠ 0) ∧
  (NonnegTol (sg * (tOut d s).y) (fvDot (tOut d s) (tOut d s)) ∧ fvDot (tOut d s) (tOut d s) ≠ 0) ∧
  match s with
  | .line _ _ => True
  | .arc _ _ _ => (s.axisN d).y = 0 ∧ (s.axisN d).z = 0 ∧ 0 < σ * (s.axisN d).x ∧ 0 < Vec3.dot (tIn d s) (s.b d - s.a d)

instance (d : Design) (σ sg : Rat) (s : Segment) : Decidable (SegConvex d σ sg s) := by
  unfold SegConvex; cases s <;> infer_instance

/-- The turn from one segment into the next. -/
def JoinConvex (d : Design) (σ : Rat) (p : Segment × Segment) : Prop :=
  p.1.stop = p.2.start ∧
    (0 < σ * fvCross (tOut d p.1) (tIn d p.2) ∨
      (NonnegTol (σ * fvCross (tOut d p.1) (tIn d p.2))
        (fvDot (tOut d p.1) (tOut d p.1) * fvDot (tIn d p.2) (tIn d p.2)) ∧ 0 < fvDot (tOut d p.1) (tIn d p.2)))

instance (d : Design) (σ : Rat) (p : Segment × Segment) : Decidable (JoinConvex d σ p) := by
  unfold JoinConvex; infer_instance

def hoopConvexWith (d : Design) (m : Member) (σ sg : Rat) : Bool :=
  !m.segments.isEmpty && m.segments.all (fun s => decide (SegConvex d σ sg s)) &&
    (m.segments.zip m.segments.tail).all fun p => decide (JoinConvex d σ p)

def signs : List (Rat × Rat) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]

def hoopConvex (d : Design) (m : Member) : Bool := signs.any fun (σ, sg) => hoopConvexWith d m σ sg

def F_5_7_8 : CheckEntry where
  id := "F.5.7.8"
  modality := .should
  statement := "in front view (y, z) the Front Hoop centreline turns one way only and within a half turn: its " ++
    "segments chain; each arc lies in a front-view plane, turns that way and is under a half turn; at each node " ++
    "the tangent turns that way or not at all; every tangent is nonzero in front view with y of one sign; so " ++
    "the whole hoop (and with it the top) has no concave section; A-TURN-TOL: a wrong-way turn or wrong-sign " ++
    "tangent y under 1e-9 rad counts as none (exported arcs pass through rounded via points)"
  decide d := if !(d.withRole .frontHoop).isEmpty && (d.withRole .frontHoop).all (hoopConvex d) then .yes else .unknown
  explain d := if (d.withRole .frontHoop).isEmpty then
      [({ subject := "Front Hoop", verdict := .unknown, detail := "no member is tagged frontHoop" } : Finding)]
    else (d.withRole .frontHoop).map fun m =>
      { subject := m.id, verdict := if hoopConvex d m then .yes else .unknown,
        detail := if hoopConvex d m then "the front view centreline turns one way only, within a half turn: convex"
          else "the front view centreline is not shown to turn one way only within a half turn" }

end Chassis
