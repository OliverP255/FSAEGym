import Chassis.Rules.Triangulation
import Chassis.Rules.Geometry

/-!
# Front bulkhead supports (F.6.2.3.a–c), F.6.3.5, F.6.5.2, F.5.2.3

The upper and lower Front Bulkhead Support members of a side are its
frontBulkheadSupport members with the highest and lowest sums of end heights
(as for F.6.2.3.d). A support is measured when it is one straight segment: its
rear end (smaller x) is where it meets the Front Hoop, its front end where it
meets the bulkhead. "The top of" a member at an end is the top of its cross
section there (the circle of its radius normal to its axis).
-/

namespace Chassis

def upperFBS (d : Design) (sd : Side) : Option Member := highestBy d (membersOn d .frontBulkheadSupport sd)
def lowerFBS (d : Design) (sd : Side) : Option Member := lowestBy d (membersOn d .frontBulkheadSupport sd)

/-- A member that is one straight segment: its (rear, front) ends. -/
def straightRF (d : Design) (m : Member) : Option (Vec3 × Vec3) :=
  match m.segments with
  | [.line i j] => some (if (d.pos i).x ≤ (d.pos j).x then (d.pos i, d.pos j) else (d.pos j, d.pos i))
  | _ => none

/-- The top of `m`'s cross section at `p`, its axis along `t`. -/
def topAt (m : Member) (p t : Vec3) : Interval := edgeI .up m.r p t

/-- Front Bulkhead top surface minus the support's top at its front end. -/
def fbGapI (d : Design) (m : Member) (rf : Vec3 × Vec3) : Interval :=
  Interval.sub (topI d (d.withRole .frontBulkhead)) (topAt m rf.2 (rf.2 - rf.1))

/-- The side's upper side impact top surface minus the support's top at its rear end. -/
def siuGapI (d : Design) (sd : Side) (m : Member) (rf : Vec3 × Vec3) : Interval :=
  Interval.sub (topI d (d.withRoleOn .sideImpactUpper sd)) (topAt m rf.1 (rf.2 - rf.1))

/-- `f` on the side's member chosen by `pick`, when it is one straight segment and the side has an
upper side impact member. -/
def onSupport (d : Design) (pick : Design → Side → Option Member) (f : Member → Vec3 × Vec3 → Tri)
    (sd : Side) : Tri :=
  match pick d sd with
  | none => .unknown
  | some m => match straightRF d m with
    | none => .unknown
    | some rf => if (d.withRoleOn .sideImpactUpper sd).isEmpty then .unknown else f m rf

def aTri (d : Design) (sd : Side) : Tri :=
  onSupport d upperFBS (fun m rf =>
    ((Interval.geTri (fbGapI d m rf) (-50)).and (Interval.leTri (fbGapI d m rf) 50)).and
      (Interval.leTri (siuGapI d sd m rf) 50)) sd

def bTri (d : Design) (sd : Side) : Tri :=
  onSupport d upperFBS (fun m rf => (Interval.geTri (siuGapI d sd m rf) (-100)).onlyYes) sd

def supportFindings (d : Design) (pick : Design → Side → Option Member) (tri : Design → Side → Tri)
    (what : Member → Vec3 × Vec3 → String) : List Finding :=
  Side.all.map fun sd => match pick d sd with
    | none => sideF sd .unknown "no Front Bulkhead Support member on this side"
    | some m => match straightRF d m with
      | none => sideF sd .unknown s!"{m.id} is not one straight segment"
      | some rf => sideF sd (tri d sd) s!"{m.id}: {what m rf}"

def F_6_2_3_a : CheckEntry where
  id := "F.6.2.3.a"
  statement := "on each side, the upper support member (the frontBulkheadSupport member with the highest sum of " ++
    "end heights, one straight segment) has the top of its cross section at its front end within 50 mm, up or " ++
    "down, of the Front Bulkhead's top surface (its highest point), and at its rear end (where it meets the " ++
    "Front Hoop) at most 50 mm below the top surface of that side's upper side impact member(s)"
  decide d := Tri.all Side.all (aTri d)
  explain d := supportFindings d upperFBS aTri fun m rf =>
    s!"bulkhead top minus its top at the front end {fmtI (fbGapI d m rf)} mm (within ±50); side impact top " ++
      s!"minus its top at the rear end {fmtI (siuGapI d (if rf.1.y < 0 then .right else .left) m rf)} mm (at most 50)"

def F_6_2_3_b : CheckEntry where
  id := "F.6.2.3.b"
  statement := "on each side, the upper support member's top at its rear end is no more than 100 mm above the top " ++
    "surface of that side's upper side impact member(s), so the extra triangulated bracing to the Main Hoop is " ++
    "not required (when it is more than 100 mm above, whether that bracing is there is not formalised: " ++
    "undetermined)"
  decide d := Tri.all Side.all (bTri d)
  explain d := supportFindings d upperFBS bTri fun m rf =>
    s!"side impact top minus its top at the rear end {fmtI (siuGapI d (if rf.1.y < 0 then .right else .left) m rf)} " ++
      "mm (at least -100)"

/-! ## F.6.2.3.c lower support at the bases

The base of the Front Bulkhead is the height of its lowest node (segment end of a
frontBulkhead member); the base of the Front Hoop likewise. The lower support's
front end must lie on a frontBulkhead member at the bulkhead's base height, and
its rear end on a frontHoop member at the hoop's base height, both within
`onTol`. -/

def optMinQ : List Rat → Option Rat
  | [] => none
  | x :: xs => some (xs.foldl min x)

def roleBase (d : Design) (r : Role) : Option Rat :=
  optMinQ ((d.withRole r).flatMap fun m => m.segments.flatMap fun s => [(d.pos s.start).z, (d.pos s.stop).z])

def atZ (p : Vec3) (z : Rat) : Bool := decide ((p.z - z) * (p.z - z) ≤ onTol * onTol)

def cTri (d : Design) (sd : Side) : Tri :=
  match lowerFBS d sd, roleBase d .frontBulkhead, roleBase d .frontHoop with
  | some m, some zb, some zh => match straightRF d m with
    | some rf => ((onRoleTri d rf.2 .frontBulkhead).and (Tri.ofBool (atZ rf.2 zb))).and
        ((onRoleTri d rf.1 .frontHoop).and (Tri.ofBool (atZ rf.1 zh)))
    | none => .unknown
  | _, _, _ => .unknown

def F_6_2_3_c : CheckEntry where
  id := "F.6.2.3.c"
  statement := "on each side, the lower support member (the frontBulkheadSupport member with the lowest sum of end " ++
    "heights, one straight segment) has its front end on a Front Bulkhead member at the bulkhead's base (the " ++
    "height of its lowest node) and its rear end on the Front Hoop at the hoop's base (the height of its lowest " ++
    "node), each within onTol"
  decide d := Tri.all Side.all (cTri d)
  explain d := Side.all.map fun sd => match lowerFBS d sd, roleBase d .frontBulkhead, roleBase d .frontHoop with
    | some m, some zb, some zh => match straightRF d m with
      | some rf => sideF sd (cTri d sd) (s!"{m.id}: front end {show3 rf.2} (bulkhead base z {fmt3 zb}), rear end " ++
          s!"{show3 rf.1} (Front Hoop base z {fmt3 zh})")
      | none => sideF sd .unknown s!"{m.id} is not one straight segment"
    | _, _, _ => sideF sd .unknown "no lower support member, Front Bulkhead or Front Hoop"

/-! ## F.6.3.5 Front Hoop leaning rearward above the side impact structure -/

def F_6_3_5 : CheckEntry where
  id := "F.6.3.5"
  statement := "in side view, every part of the Front Hoop above any point where an upper side impact member " ++
    "attaches to it is inclined less than 10° from vertical, so it does not lean rearward by more than 10° and " ++
    "no extra braces are required (otherwise undetermined: the extra braces are not formalised)"
  decide d := (Tri.all (d.withRole .frontHoop) (hoopAboveAttachTri d .sideImpactUpper (aboveTri d within10))).onlyYes
  explain d := hoopAngleFindings d .frontHoop .sideImpactUpper (aboveTri d within10) (aboveMeasure 10 d)

/-! ## Straight members: F.6.5.2 and F.5.2.3 -/

/-- Every piece is straight and every node lies on the line through the first piece's ends. -/
def straightMember (d : Design) (m : Member) : Bool :=
  match m.segments with
  | [] => false
  | s :: _ =>
    let a := d.pos s.start
    let b := d.pos s.stop
    a != b && m.segments.all fun t => match t with
      | .line i j => Vec3.cross (d.pos i - a) (b - a) == Vec3.zero && Vec3.cross (d.pos j - a) (b - a) == Vec3.zero
      | .arc .. => false

def F_6_5_2 : CheckEntry where
  id := "F.6.5.2"
  statement := "there is a Shoulder Harness Mounting Bar and every one is straight (straight pieces with all nodes " ++
    "on one line), so none is a bent bar and a and b do not apply (a bent bar is undetermined: a and b are not " ++
    "formalised)"
  decide d := if !(d.withRole .shoulderHarnessBar).isEmpty && (d.withRole .shoulderHarnessBar).all (straightMember d)
    then .yes else .unknown
  explain d := (d.withRole .shoulderHarnessBar).map fun m =>
    { subject := m.id, verdict := if straightMember d m then .yes else .unknown,
      detail := if straightMember d m then "straight" else "bent, or not shown straight" }

def notHoop (m : Member) : Bool := m.role != .mainHoop && m.role != .frontHoop

def F_5_2_3 : CheckEntry where
  id := "F.5.2.3"
  statement := "every structural member other than the Roll Hoops is straight (straight pieces with all nodes on " ++
    "one line), so no bent tube needs a support tube (a member is a member of the design; a bent one is " ++
    "undetermined: the support tube conditions a to c are not formalised)"
  decide d := if ((d.members.filter (·.isStructural)).filter notHoop).all (straightMember d) then .yes else .unknown
  explain d :=
    let bent := ((d.members.filter (·.isStructural)).filter notHoop).filter (!straightMember d ·)
    if bent.isEmpty then
      [({ subject := "frame", verdict := .yes, detail := "every structural member other than the Roll Hoops is straight" } : Finding)]
    else bent.map fun m => { subject := m.id, verdict := .unknown, detail := "bent, or not shown straight" }

end Chassis
