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

end Chassis
