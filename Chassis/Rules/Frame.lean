import Chassis.Rules.Basic
import Chassis.Exact.Geometry

/-!
# Frame helpers: member ends, sides, attachment

A member's *ends* are the first and last nodes of its centreline. "End `e`
lies on member `m`" means the centreline of `m` passes within `onTol`
(0.001 mm, the exporter's merge tolerance) of `e`.
-/

namespace Chassis

/-- The two end points of a member's centreline (empty if it has no segments). -/
def Member.ends (d : Design) (m : Member) : List Vec3 :=
  match m.segments with
  | [] => []
  | s :: rest => [d.pos s.start, d.pos ((s :: rest).getLast (by simp)).stop]

/-- Does `p` lie on some member with role `r`? -/
def onRoleTri (d : Design) (p : Vec3) (r : Role) : Tri :=
  Tri.any (d.withRole r) (onMemberTri d p)

/-- Which side of the car a point is on: y < 0 right, y > 0 left. -/
inductive Side where
  | right | left
  deriving DecidableEq, Repr, Inhabited

def Side.all : List Side := [.right, .left]

def Side.has (sd : Side) (p : Vec3) : Bool :=
  match sd with
  | .right => decide (p.y < 0)
  | .left => decide (0 < p.y)

def Side.toString : Side → String
  | .right => "right" | .left => "left"

/-- A member is on a side if its first node is. -/
def Member.onSide (d : Design) (sd : Side) (m : Member) : Bool :=
  match m.segments with
  | [] => false
  | s :: _ => sd.has (d.pos s.start)

def Design.withRoleOn (d : Design) (r : Role) (sd : Side) : List Member :=
  (d.withRole r).filter (Member.onSide d sd)

/-- Highest surface point over all members of a role (e.g. the whole Front Hoop). -/
def roleTopI (d : Design) (r : Role) : Interval := topI d (d.withRole r)

def triMsg : Tri → String
  | .yes => "ok" | .no => "FAILS" | .unknown => "undetermined"

def pointStr (p : Vec3) : String := s!"({fmt3 p.x}, {fmt3 p.y}, {fmt3 p.z})"

/-- Distance (mm) from `p` to one centreline piece, for messages. On a line it
is exact up to float rounding. On a bend it is the distance to the bend's whole
circle, which is never more than the distance to the bend; the flag says so. -/
def pieceDist (d : Design) (p : Vec3) (s : Segment) : Float × Bool :=
  match s with
  | .line _ _ => (Float.sqrt (ratF (lineDist2 p (s.a d) (s.b d))), false)
  | .arc _ _ _ =>
    (Float.abs (Float.sqrt (ratF (p - s.center d).normSq) - Float.sqrt (ratF (s.radius2 d))), true)

/-- Distance from the nearer of `ps` to the nearest centreline of a member with
role `r`, as a message ("2.500 mm", or "at least 2.500 mm" when the nearest
piece is a bend). -/
def nearestStr (d : Design) (ps : List Vec3) (r : Role) : String :=
  let ds := ps.flatMap fun p => (d.withRole r).flatMap fun m => m.segments.map (pieceDist d p)
  match ds with
  | [] => s!"there is no {r.toString} member"
  | x :: xs =>
    let (v, lb) := xs.foldl (fun acc y => if y.1 < acc.1 then y else acc) x
    s!"the nearest {r.toString} centreline is {if lb then "at least " else ""}{fmtF3 v} mm away; " ++
      s!"a joint must be within {fmt3 onTol} mm"

end Chassis
