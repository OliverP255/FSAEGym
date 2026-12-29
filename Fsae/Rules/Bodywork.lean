import Fsae.Rules.Fuel

/-!
# V.1.1.a/b open wheels from above and the side; F.8.6.1 objects ahead of the plate

Readings (recommended; drawn items only, like V.1.1.c):

* V.1.1.a: no drawn part or point reaches into a tyre's open plan-view rectangle
  (its diameter in x by its width in y) above the wheel centre.
* V.1.1.b: no drawn part or point outboard of a tyre's outer plane overlaps the
  tyre's open side-view disc. The test is exact: a box's side-view rectangle
  meets the open disc exactly when its closest point to the centre is nearer
  than the radius.
* F.8.6.1: every drawn part or point reaching forward of the Anti Intrusion
  Plate's front face is the impact attenuator or bodywork. Fastener heads and
  frame members are not drawn as parts and need evidence.
-/

namespace Fsae

/-! ## V.1.1.a -/

/-- The box has a point in the tyre's open plan rectangle above the wheel centre. -/
def overTyre (b : Box) (w : Wheel) : Bool :=
  meets b.lo.x b.hi.x (w.center.x - w.radius) (w.center.x + w.radius) &&
  meets b.lo.y b.hi.y (w.center.y - w.width / 2) (w.center.y + w.width / 2) &&
  decide (b.lo.z ≤ b.hi.z ∧ w.center.z < b.hi.z)

def V_1_1_a : CheckEntry where
  id := "V.1.1.a"
  statement := "no drawn part or point reaches into any tyre's plan-view rectangle (diameter × width) above " ++
    "the wheel centre (drawn items only)"
  decide d := if d.wheels.isEmpty then .unknown
    else Tri.ofBool (d.boxes.all fun b => d.wheels.all fun w => !overTyre b w)
  explain d := d.wheels.map fun w =>
    let hits := d.boxes.filter (overTyre · w)
    { subject := s!"tyre {w.position.toString}", verdict := Tri.ofBool hits.isEmpty,
      detail := if hits.isEmpty then "nothing above it" else "above it: " ++ ", ".intercalate (hits.map (·.name)).eraseDups }

/-! ## V.1.1.b -/

/-- Outboard of the tyre's outer plane: beyond it in y, on the tyre's side of the car. -/
def outboardOf (b : Box) (w : Wheel) : Bool :=
  if 0 ≤ w.center.y then decide (b.lo.y ≤ b.hi.y ∧ w.center.y + w.width / 2 < b.hi.y)
  else decide (b.lo.y ≤ b.hi.y ∧ b.lo.y < w.center.y - w.width / 2)

/-- The box's side-view rectangle meets the tyre's open side-view disc. -/
def sideOverlap (b : Box) (w : Wheel) : Bool :=
  decide (b.lo.x ≤ b.hi.x ∧ b.lo.z ≤ b.hi.z ∧
    gap b.lo.x b.hi.x w.center.x w.center.x ^ 2 + gap b.lo.z b.hi.z w.center.z w.center.z ^ 2 < w.radius ^ 2)

def V_1_1_b : CheckEntry where
  id := "V.1.1.b"
  statement := "no drawn part or point outboard of a tyre's outer plane overlaps that tyre's side-view disc " ++
    "(drawn items only)"
  decide d := if d.wheels.isEmpty then .unknown
    else Tri.ofBool (d.boxes.all fun b => d.wheels.all fun w => !(outboardOf b w && sideOverlap b w))
  explain d := d.wheels.map fun w =>
    let hits := d.boxes.filter fun b => outboardOf b w && sideOverlap b w
    { subject := s!"tyre {w.position.toString}", verdict := Tri.ofBool hits.isEmpty,
      detail := if hits.isEmpty then "nothing outboard covers it in side view"
        else "covered from the side by: " ++ ", ".intercalate (hits.map (·.name)).eraseDups }

/-! ## F.8.6.1 -/

def allowedAhead (d : Design) (name : String) : Bool :=
  d.parts.any fun p => p.name == name && (p.role == .impactAttenuator || p.role == .bodywork)

def aheadOf (front : Rat) (b : Box) : Bool := decide (b.lo.x ≤ b.hi.x ∧ front < b.hi.x)

def F_8_6_1 : CheckEntry where
  id := "F.8.6.1"
  statement := "every drawn part or point reaching forward of the Anti Intrusion Plate's front face is the " ++
    "impact attenuator or bodywork (fastener heads and frame members need evidence)"
  decide d := match d.part? .antiIntrusionPlate with
    | some pl => Tri.ofBool ((d.parts.filter fun p => p.role != .impactAttenuator && p.role != .bodywork &&
        p.role != .antiIntrusionPlate).all fun p => !aheadOf pl.max.x ⟨p.name, p.min, p.max⟩) |>.and
        (Tri.ofBool (d.points.all fun q => !aheadOf pl.max.x ⟨q.name, q.at_, q.at_⟩))
    | none => .unknown
  explain d := match d.part? .antiIntrusionPlate with
    | some pl =>
      let bad := (d.parts.filter fun p => p.role != .impactAttenuator && p.role != .bodywork &&
          p.role != .antiIntrusionPlate && aheadOf pl.max.x ⟨p.name, p.min, p.max⟩).map (·.name) ++
        (d.points.filter fun q => aheadOf pl.max.x ⟨q.name, q.at_, q.at_⟩).map (·.name)
      [{ subject := "ahead of the plate", verdict := Tri.ofBool bad.isEmpty,
         detail := if bad.isEmpty then s!"only the attenuator and bodywork reach forward of x = {fmt3 pl.max.x}"
           else "forward of the plate and not attenuator or bodywork: " ++ ", ".intercalate bad.eraseDups }]
    | none => [{ subject := "plate", verdict := .unknown, detail := "no part tagged antiIntrusionPlate" }]

end Fsae
