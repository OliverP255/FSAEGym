/-!
# Exact 3D vectors

All geometry is over `Rat`, so every comparison made by the checker is exact.
Lengths are millimetres. Vehicle axes: x forward, y left, z up, ground at z = 0.
-/

namespace Chassis

structure Vec3 where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr, Inhabited

namespace Vec3

def zero : Vec3 := ⟨0, 0, 0⟩

instance : Add Vec3 := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Sub Vec3 := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩

def smul (k : Rat) (a : Vec3) : Vec3 := ⟨k * a.x, k * a.y, k * a.z⟩

def dot (a b : Vec3) : Rat := a.x * b.x + a.y * b.y + a.z * b.z

def cross (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

def normSq (a : Vec3) : Rat := dot a a

end Vec3

/-- Circumcentre of three points. Exact when the points are not collinear
(when they are, `Rat` division by zero makes this return `a`). -/
def circumcentre (a b c : Vec3) : Vec3 :=
  let u := b - a
  let v := c - a
  let w := Vec3.cross u v
  a + Vec3.smul (1 / (2 * w.normSq))
        (Vec3.smul u.normSq (Vec3.cross v w) + Vec3.smul v.normSq (Vec3.cross w u))

/-- Approximate conversion for human-readable messages only. Never used in a check. -/
def ratToFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

end Chassis
