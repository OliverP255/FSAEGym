import Chassis.Rules.Basic
import Chassis.Exact.Section

/-!
# Batch A: tube sizes (F.3.2.1, F.3.4.1, F.3.5.3.a and the role rules that cite them)
-/

namespace Chassis

/-- The F.3.2.1 row for a member: its role's row, except that an upper side
impact member with a bend falls under row f ("Bent Upper Side Impact Member"). -/
def Member.f321Row (m : Member) : Option Char :=
  if m.role == .sideImpactUpper && m.hasArc then some 'f' else m.role.f321Row

/-- Steel: meets the row's size. Aluminium: the row permits aluminium (its
equivalence to the steel size is an SES calculation, F.3.5.2, reported as
needing evidence). Members without a row (non-structural) pass. -/
def roleSizeTri (m : Member) : Tri :=
  match m.f321Row with
  | none => .yes
  | some row =>
    match m.material with
    | .steel =>
      match f321Size row with
      | some z => meetsSizeTri m.profile z
      | none => .yes
    | .aluminum => Tri.ofBool (f321Aluminum row)

def roleSizeFinding (m : Member) : Finding :=
  let s := m.profile
  let sizeTxt := match m.f321Row.bind f321Size with
    | some z => s!"needs Size {z.toString}"
    | none => "no size required"
  { subject := m.id, verdict := roleSizeTri m,
    detail := s!"{m.role.toString}, {m.material.toString} {s.shape.toString} {fmt3 s.od} x {fmt3 s.wall} mm: " ++
      s!"I = {fmtI s.secondMoment} mm⁴, A = {fmtI s.area} mm²; {sizeTxt}" ++
      (if m.material == .aluminum then
        (if m.f321Row.map f321Aluminum == some false then "; aluminium not permitted for this application"
         else "; aluminium permitted (equivalence to steel needs an SES calculation, F.3.5.2)") else "") }

/-- A rule of the form "members with these roles must meet F.3.2.1". -/
def roleSizeCheck (id statement : String) (roles : List Role) : CheckEntry where
  id := id
  statement := statement
  decide d := Tri.all (d.withRoles roles) roleSizeTri
  explain d := (d.withRoles roles).map roleSizeFinding

/-- Every structural member meets the F.3.2.1 row for its role. -/
def F_3_2_1 : CheckEntry where
  id := "F.3.2.1"
  statement := "every member with a regulated role meets its F.3.2.1 row: steel tube of the row's size " ++
    "(F.3.4.1, all four minimums), or aluminium where the row permits it; a bent upper side impact " ++
    "member falls under row f (Size D)"
  decide d := Tri.all d.members roleSizeTri
  explain d := (d.members.filter (·.isStructural)).map roleSizeFinding

def F_5_7_1 := roleSizeCheck "F.5.7.1"
  "every Front Hoop member is closed-section metal tube meeting F.3.2.1.c" [.frontHoop]
def F_5_9_1_size := roleSizeCheck "F.5.9.1"
  "every Main Hoop Brace meets F.3.2.1.h (steel, Size B)" [.mainHoopBrace]
def F_6_1 := roleSizeCheck "F.6.1"
  "every Front Bulkhead member meets F.3.2.1.a" [.frontBulkhead]
def F_6_2_1 := roleSizeCheck "F.6.2.1"
  "every Front Bulkhead Support member meets F.3.2.1.b" [.frontBulkheadSupport]
def F_6_3_1 := roleSizeCheck "F.6.3.1"
  "every Front Hoop Brace meets F.3.2.1.d" [.frontHoopBrace]
def F_6_4_1 := roleSizeCheck "F.6.4.1"
  "every Side Impact Structure member meets F.3.2.1.e, or F.3.2.1.f if it is a bent upper member"
  [.sideImpactUpper, .sideImpactLower, .sideImpactDiagonal]
def F_6_6_1 := roleSizeCheck "F.6.6.1"
  "every Main Hoop Bracing Support member meets F.3.2.1.i" [.mainHoopBraceSupport]

/-- Steel and the given size. -/
def steelSizeTri (z : Size) (m : Member) : Tri :=
  (Tri.ofBool (m.material == .steel)).and (meetsSizeTri m.profile z)

def steelSizeFinding (z : Size) (m : Member) : Finding :=
  let f := roleSizeFinding m
  { f with verdict := steelSizeTri z m,
           detail := f.detail ++ (if m.material == .steel then "" else "; must be steel") }

/-- F.5.8.1: exactly one Main Hoop member (a member is one uncut piece by
construction), steel, Size A. -/
def F_5_8_1 : CheckEntry where
  id := "F.5.8.1"
  statement := "exactly one member has role mainHoop, and it is steel tube meeting Size A " ++
    "(one member is one uncut, continuous piece by construction)"
  decide d := (Tri.ofBool ((d.withRole .mainHoop).length == 1)).and
    (Tri.all (d.withRole .mainHoop) (steelSizeTri .A))
  explain d :=
    let ms := d.withRole .mainHoop
    (if ms.length == 1 then [] else
      [{ subject := "Main Hoop", verdict := .no,
         detail := s!"{ms.length} members have role mainHoop; exactly one is required" }]) ++
    ms.map (steelSizeFinding .A)

def F_5_10_1_b : CheckEntry where
  id := "F.5.10.1.b"
  statement := "every Head Restraint Protection member (if any) is steel tube meeting Size B " ++
    "(one member is one uncut, continuous piece by construction)"
  decide d := Tri.all (d.withRole .headRestraintProtection) (steelSizeTri .B)
  explain d := (d.withRole .headRestraintProtection).map (steelSizeFinding .B)

def F_6_5_1_a : CheckEntry where
  id := "F.6.5.1.a"
  statement := "every Shoulder Harness Mounting Bar member is steel tube meeting Size A " ++
    "(one member is one uncut, continuous piece by construction)"
  decide d := Tri.all (d.withRole .shoulderHarnessBar) (steelSizeTri .A)
  explain d := (d.withRole .shoulderHarnessBar).map (steelSizeFinding .A)

/-- F.3.5.3.a, non-welded reading: aluminium wall at least 2.0 mm. The welded
minimum (3.0 mm) depends on how the frame is built and is reported separately. -/
def alWallTri (m : Member) : Tri :=
  Tri.ofBool (m.material != .aluminum || m.role == .nonStructural || decide (2 ≤ m.profile.wall))

def F_3_5_3_a : CheckEntry where
  id := "F.3.5.3.a"
  reading := "non-welded"
  statement := "every structural aluminium member has wall ≥ 2.0 mm (the non-welded minimum; " ++
    "the welded minimum of 3.0 mm needs evidence of how the frame is built)"
  decide d := Tri.all d.members alWallTri
  explain d := (d.members.filter (fun m => m.material == .aluminum && m.isStructural)).map fun m =>
    { subject := m.id, verdict := alWallTri m, detail := s!"aluminium wall {fmt3 m.profile.wall} mm",
      value := some (ratF m.profile.wall), bound := some (.atLeast 2), unit := "mm" }

end Chassis
