import ChassisProofs.Bridge.Interval

/-!
# The frame over ℝ

Real 3-vectors, the point sets of centreline pieces, and the quantities the
rules talk about. These definitions are the formal model a reviewer should
read (see `docs/formal-model.md`):

* A line segment is every point a + t(b − a), 0 ≤ t ≤ 1.
* An arc a → v → b is every point on the circle through a, v, b that lies on
  v's side of the chord ab (plus a and b).
* A point lies on a tube if it is within `onTol` = 0.001 mm of a point of the
  tube's centreline.
* The tube surface is the union of the cross-section circles (radius od/2,
  centred on the centreline, normal to its tangent). The extreme of such a
  circle in an axis direction e is e·p + r·√(1 − (t·e)²/|t|²).
-/

namespace Chassis

@[ext] structure RV where
  x : ℝ
  y : ℝ
  z : ℝ

namespace RV

instance : Add RV := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Sub RV := ⟨fun a b => ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩⟩

@[simp] theorem add_x (a b : RV) : (a + b).x = a.x + b.x := rfl
@[simp] theorem add_y (a b : RV) : (a + b).y = a.y + b.y := rfl
@[simp] theorem add_z (a b : RV) : (a + b).z = a.z + b.z := rfl
@[simp] theorem sub_x (a b : RV) : (a - b).x = a.x - b.x := rfl
@[simp] theorem sub_y (a b : RV) : (a - b).y = a.y - b.y := rfl
@[simp] theorem sub_z (a b : RV) : (a - b).z = a.z - b.z := rfl

def smul (k : ℝ) (a : RV) : RV := ⟨k * a.x, k * a.y, k * a.z⟩
def dot (a b : RV) : ℝ := a.x * b.x + a.y * b.y + a.z * b.z
def cross (a b : RV) : RV := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def normSq (a : RV) : ℝ := dot a a

@[simp] theorem smul_x (k : ℝ) (a : RV) : (smul k a).x = k * a.x := rfl
@[simp] theorem smul_y (k : ℝ) (a : RV) : (smul k a).y = k * a.y := rfl
@[simp] theorem smul_z (k : ℝ) (a : RV) : (smul k a).z = k * a.z := rfl
@[simp] theorem cross_x (a b : RV) : (cross a b).x = a.y * b.z - a.z * b.y := rfl
@[simp] theorem cross_y (a b : RV) : (cross a b).y = a.z * b.x - a.x * b.z := rfl
@[simp] theorem cross_z (a b : RV) : (cross a b).z = a.x * b.y - a.y * b.x := rfl

theorem normSq_eq (a : RV) : normSq a = a.x ^ 2 + a.y ^ 2 + a.z ^ 2 := by
  simp [normSq, dot]; ring

theorem normSq_nonneg (a : RV) : 0 ≤ normSq a := by rw [normSq_eq]; positivity

/-- Cauchy–Schwarz, via Lagrange's identity. -/
theorem dot_sq_le (a b : RV) : (dot a b) ^ 2 ≤ normSq a * normSq b := by
  have h : normSq a * normSq b - (dot a b) ^ 2 = normSq (cross a b) := by
    simp [normSq, dot, cross]; ring
  have := normSq_nonneg (cross a b)
  linarith

/-- |‖x‖ − ‖y‖| ≤ ‖x − y‖. -/
theorem abs_sqrt_sub_le (a b : RV) :
    |Real.sqrt (normSq a) - Real.sqrt (normSq b)| ≤ Real.sqrt (normSq (a - b)) := by
  set A := Real.sqrt (normSq a)
  set B := Real.sqrt (normSq b)
  have hA : A ^ 2 = normSq a := Real.sq_sqrt (normSq_nonneg a)
  have hB : B ^ 2 = normSq b := Real.sq_sqrt (normSq_nonneg b)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hcs : dot a b ≤ A * B := by
    have h1 : (dot a b) ^ 2 ≤ (A * B) ^ 2 := by rw [mul_pow, hA, hB]; exact dot_sq_le a b
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have hsub : normSq (a - b) = normSq a + normSq b - 2 * dot a b := by
    simp [normSq, dot]; ring
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith

end RV

/-! ## From the checker's rationals -/

def Vec3.toR (v : Vec3) : RV := ⟨v.x, v.y, v.z⟩

@[simp] theorem Vec3.toR_x (v : Vec3) : v.toR.x = v.x := rfl
@[simp] theorem Vec3.toR_y (v : Vec3) : v.toR.y = v.y := rfl
@[simp] theorem Vec3.toR_z (v : Vec3) : v.toR.z = v.z := rfl

@[simp] theorem Vec3.sub_x' (a b : Vec3) : (a - b).x = a.x - b.x := rfl
@[simp] theorem Vec3.sub_y' (a b : Vec3) : (a - b).y = a.y - b.y := rfl
@[simp] theorem Vec3.sub_z' (a b : Vec3) : (a - b).z = a.z - b.z := rfl
@[simp] theorem Vec3.add_x' (a b : Vec3) : (a + b).x = a.x + b.x := rfl
@[simp] theorem Vec3.add_y' (a b : Vec3) : (a + b).y = a.y + b.y := rfl
@[simp] theorem Vec3.add_z' (a b : Vec3) : (a + b).z = a.z + b.z := rfl

theorem Vec3.toR_sub (a b : Vec3) : (a - b).toR = a.toR - b.toR := by
  ext <;> simp [Vec3.toR]

theorem Vec3.toR_add (a b : Vec3) : (a + b).toR = a.toR + b.toR := by
  ext <;> simp [Vec3.toR]

theorem Vec3.toR_smul (k : ℚ) (a : Vec3) : (Vec3.smul k a).toR = RV.smul k a.toR := by
  ext <;> simp [Vec3.toR, Vec3.smul, RV.smul]

theorem Vec3.toR_cross (a b : Vec3) : (Vec3.cross a b).toR = RV.cross a.toR b.toR := by
  ext <;> simp [Vec3.toR, Vec3.cross, RV.cross]

theorem Vec3.cast_dot (a b : Vec3) : ((Vec3.dot a b : ℚ) : ℝ) = RV.dot a.toR b.toR := by
  simp [Vec3.dot, RV.dot, Vec3.toR]

theorem Vec3.cast_normSq (a : Vec3) : ((a.normSq : ℚ) : ℝ) = RV.normSq a.toR := by
  simp [Vec3.normSq, RV.normSq, Vec3.cast_dot]

theorem Vec3.toR_zero : Vec3.zero.toR = ⟨0, 0, 0⟩ := by ext <;> simp [Vec3.toR, Vec3.zero]

/-! ## Centreline pieces -/

/-- The segment from a to b. -/
def lineSet (a b : RV) : Set RV := {p | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = a + RV.smul t (b - a)}

/-- The circular arc that starts at a, passes through v and ends at b: a, b,
and every point of the circle through a, v, b on v's side of the chord ab. -/
def arcSet (a v b : Vec3) : Set RV :=
  let A := a.toR
  let B := b.toR
  let c := (circumcentre a v b).toR
  let n := (arcAxis a v b).toR
  {p | p = A ∨ p = B ∨
    (RV.normSq (p - c) = RV.normSq (A - c) ∧ RV.dot (p - c) n = 0 ∧ RV.dot (RV.cross (B - A) (p - A)) n < 0)}

/-- Points of a centreline segment. -/
def pieceSet (d : Design) (s : Segment) : Set RV :=
  match s with
  | .line _ _ => lineSet (s.a d).toR (s.b d).toR
  | .arc _ v _ => arcSet (s.a d) v (s.b d)

/-- Tangent direction of a segment at a point: b − a on a line; n × (p − c) on an arc. -/
def tangentR (d : Design) (s : Segment) (p : RV) : RV :=
  match s with
  | .line _ _ => (s.b d - s.a d).toR
  | .arc _ _ _ => RV.cross (s.axisN d).toR (p - (s.center d).toR)

theorem tangentR_toR (d : Design) (s : Segment) (p : Vec3) :
    tangentR d s p.toR = (s.tangentAt d p).toR := by
  cases s <;> simp [tangentR, Segment.tangentAt, Vec3.toR_cross, Vec3.toR_sub]

theorem a_mem_pieceSet (d : Design) (s : Segment) : (s.a d).toR ∈ pieceSet d s := by
  cases s with
  | line i j => exact ⟨0, le_refl 0, zero_le_one, by ext <;> simp [RV.smul]⟩
  | arc i v j => exact Or.inl rfl

theorem b_mem_pieceSet (d : Design) (s : Segment) : (s.b d).toR ∈ pieceSet d s := by
  cases s with
  | line i j => exact ⟨1, zero_le_one, le_refl 1, by ext <;> simp [RV.smul]⟩
  | arc i v j => exact Or.inr (Or.inl rfl)

/-! ## Lying on a tube -/

/-- `p` lies on piece `s`: within `onTol` of one of its points. -/
def OnPiece (d : Design) (p : RV) (s : Segment) : Prop :=
  ∃ q ∈ pieceSet d s, RV.normSq (p - q) ≤ (onTol : ℝ) ^ 2

/-- `p` lies on member `m`'s centreline (within `onTol`). -/
def OnMember (d : Design) (p : RV) (m : Member) : Prop := ∃ s ∈ m.segments, OnPiece d p s

/-- `p` lies on some member with role `r`. -/
def OnRole (d : Design) (p : RV) (r : Role) : Prop := ∃ m ∈ d.withRole r, OnMember d p m

/-! ## Surface extremes -/

def Dir.dotR (e : Dir) (v : RV) : ℝ :=
  let c := match e.axis with | .x => v.x | .y => v.y | .z => v.z
  if e.neg then -c else c

theorem Dir.cast_dot (e : Dir) (v : Vec3) : ((e.dot v : ℚ) : ℝ) = e.dotR v.toR := by
  cases e with
  | mk ax ng => cases ax <;> cases ng <;> simp [Dir.dot, Dir.dotR, Vec3.get]

/-- How far, as a fraction of the radius, the circle normal to `t` reaches in
direction `e`: √(1 − (t·e)²/|t|²). -/
noncomputable def kR (e : Dir) (t : RV) : ℝ := Real.sqrt (1 - (e.dotR t) ^ 2 / RV.normSq t)

/-- The extreme in direction `e` of the circle with radius `ρ`, centre `p`, normal `t`. -/
noncomputable def edgeR (e : Dir) (ρ : ℝ) (p t : RV) : ℝ := e.dotR p + ρ * kR e t

/-- All values `e·p + ρ·k` for `(ρ, s)` in `l` and `p` on piece `s`. -/
def pairsVals (d : Design) (e : Dir) (l : List (ℚ × Segment)) : Set ℝ :=
  {v | ∃ x ∈ l, ∃ p ∈ pieceSet d x.2, v = edgeR e x.1 p (tangentR d x.2 p)}

/-- The extreme in direction `e` over all the listed pieces. -/
noncomputable def supOver (d : Design) (e : Dir) (l : List (ℚ × Segment)) : ℝ := sSup (pairsVals d e l)

/-- Highest point of the surfaces of the members `ms` (mm). -/
noncomputable def topR (d : Design) (ms : List Member) : ℝ := supOver d .up (membersPairs 1 ms)

/-- Lowest point of the surfaces of `ms` (mm). -/
noncomputable def bottomR (d : Design) (ms : List Member) : ℝ := -supOver d .down (membersPairs 1 ms)

/-- Lowest point of the top edges of `ms` (mm). -/
noncomputable def topEdgeMinR (d : Design) (ms : List Member) : ℝ := -supOver d .down (membersPairs (-1) ms)

/-- Top of a steering wheel's outer circle. -/
noncomputable def SteeringWheel.topR (sw : SteeringWheel) : ℝ :=
  edgeR .up sw.outerRadius sw.center.toR sw.normal.toR

/-- Forward-most point of a steering wheel's outer circle. -/
noncomputable def SteeringWheel.frontR (sw : SteeringWheel) : ℝ :=
  edgeR .fwd sw.outerRadius sw.center.toR sw.normal.toR

end Chassis
