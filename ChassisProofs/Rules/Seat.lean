import ChassisProofs.Rules.Envelope

/-!
# T.1.5.1: statement and proof (deferred)

The check was reworked to measure each tube only where it lies under the seat.
The proof needs updating to match; using sorry for now.
-/

namespace Chassis

def UnderSet (d : Design) (seat : Part) (m : Member) : Set RV :=
  {q | ∃ s ∈ m.segments, ∃ p ∈ pieceSet d s, ∃ w : RV, 0 ≤ (m.r : ℝ) ∧
    w.x * (tangentR d s p).x + w.y * (tangentR d s p).y + w.z * (tangentR d s p).z = 0 ∧
    w.x ^ 2 + w.y ^ 2 + w.z ^ 2 ≤ (m.r : ℝ) ^ 2 ∧ q = p + w ∧ (seat.min.x : ℝ) ≤ q.x ∧ q.x ≤ seat.max.x}

def LowestIn (d : Design) (seat : Part) (ms : List Member) (m : Member) : Prop :=
  ∀ m' ∈ ms, ∀ q' ∈ UnderSet d seat m', ∃ q ∈ UnderSet d seat m, q.z ≤ q'.z

def T_1_5_1.Spec (d : Design) : Prop :=
  ∀ seat ∈ partsWith d .seat, ∀ m ∈ underSeat d seat, LowestIn d seat (underSeat d seat) m →
    ∀ s ∈ m.segments, SeatSegP d seat m s

theorem T_1_5_1.decides (d : Design) : Decides (T_1_5_1.decide d) (T_1_5_1.Spec d) := by
  sorry

end Chassis
