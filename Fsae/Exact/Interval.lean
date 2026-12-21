import Chassis.Exact.Tri

/-!
# Certified rational intervals

An `Interval` is a pair of rationals `lo ≤ hi`. The checker uses them for
quantities that are not rational (anything with π or a square root): it
computes an interval that provably contains the real value, then compares the
whole interval with a limit. If the interval straddles the limit the answer is
`unknown`.

Every constructor here has a lemma in `ChassisProofs/Bridge/Interval.lean`
saying it contains the real value it stands for.
-/

namespace Chassis

structure Interval where
  lo : Rat
  hi : Rat
  deriving DecidableEq, Repr, Inhabited

namespace Interval

def exact (q : Rat) : Interval := ⟨q, q⟩

def add (a b : Interval) : Interval := ⟨a.lo + b.lo, a.hi + b.hi⟩

def sub (a b : Interval) : Interval := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Multiply by a rational constant of either sign. -/
def scale (k : Rat) (a : Interval) : Interval :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

def max (a b : Interval) : Interval := ⟨Max.max a.lo b.lo, Max.max a.hi b.hi⟩

def min (a b : Interval) : Interval := ⟨Min.min a.lo b.lo, Min.min a.hi b.hi⟩

/-- Multiply two intervals whose lower ends are non-negative. -/
def mulNonneg (a b : Interval) : Interval := ⟨a.lo * b.lo, a.hi * b.hi⟩

/-- Decides `c ≤ x`. -/
def geTri (a : Interval) (c : Rat) : Tri :=
  if c ≤ a.lo then .yes else if a.hi < c then .no else .unknown

/-- Decides `x ≤ c`. -/
def leTri (a : Interval) (c : Rat) : Tri :=
  if a.hi ≤ c then .yes else if c < a.lo then .no else .unknown

/-- Decides `c < x`. -/
def gtTri (a : Interval) (c : Rat) : Tri :=
  if c < a.lo then .yes else if a.hi ≤ c then .no else .unknown

/-- Decides `x < c`. -/
def ltTri (a : Interval) (c : Rat) : Tri :=
  if a.hi < c then .yes else if c ≤ a.lo then .no else .unknown

/-- Decides `x ≤ y` for two interval-enclosed values. -/
def leI (a b : Interval) : Tri :=
  if a.hi ≤ b.lo then .yes else if b.hi < a.lo then .no else .unknown

/-- Midpoint, for messages only. -/
def mid (a : Interval) : Rat := (a.lo + a.hi) / 2

/-- π, from Mathlib's twenty-digit bounds `Real.pi_gt_d20` and `Real.pi_lt_d20`. -/
def pi : Interval :=
  ⟨314159265358979323846 / 100000000000000000000, 314159265358979323847 / 100000000000000000000⟩

/-- Candidate bounds for √x to about 15 decimal places (unchecked). -/
def sqrtApprox (x : Rat) : Rat × Rat :=
  if x ≤ 0 then (0, 0) else
    let p := x.num.toNat
    let q := x.den
    let scale := (10 : Nat) ^ 15
    let s := Nat.sqrt (p * q * scale * scale)
    (((s : Nat) : Rat) / ((q * scale : Nat) : Rat), (((s + 1 : Nat)) : Rat) / ((q * scale : Nat) : Rat))

/-- An interval containing √x (with √x = 0 for x ≤ 0, as in Mathlib). The
candidate bounds are re-checked here, so soundness never depends on how they
were computed; if the check fails the result is the wide but valid [0, max 1 x]. -/
def sqrt (x : Rat) : Interval :=
  let c := sqrtApprox x
  if 0 ≤ c.1 ∧ c.1 * c.1 ≤ x ∧ 0 ≤ c.2 ∧ x ≤ c.2 * c.2 then ⟨c.1, c.2⟩ else ⟨0, Max.max 1 x⟩

end Interval

end Chassis
