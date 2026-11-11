import ChassisProofs.Bridge.Interval

/-!
# Tube section properties over ℝ

The F.3.4.1 quantities as engineers write them, with the real π.
-/

namespace Chassis

open Interval

/-- Second moment of area (mm⁴) of a tube with outside diameter/width `od` and
wall `wall`: π/64·(od⁴ − id⁴) for a round tube, (od⁴ − id⁴)/12 for a square one,
where id = od − 2·wall. -/
noncomputable def Section.realI (s : Section) : ℝ :=
  let od : ℝ := s.od
  let id : ℝ := (s.od : ℝ) - 2 * s.wall
  match s.shape with
  | .round => Real.pi / 64 * (od ^ 4 - id ^ 4)
  | .square => (od ^ 4 - id ^ 4) / 12

/-- Cross-section area (mm²): π/4·(od² − id²) round, od² − id² square. -/
noncomputable def Section.realArea (s : Section) : ℝ :=
  let od : ℝ := s.od
  let id : ℝ := (s.od : ℝ) - 2 * s.wall
  match s.shape with
  | .round => Real.pi / 4 * (od ^ 2 - id ^ 2)
  | .square => od ^ 2 - id ^ 2

/-- F.3.4.1: a tube meets a size if it has all four minimums. -/
def MeetsSize (s : Section) (z : Size) : Prop :=
  (z.minI : ℝ) ≤ s.realI ∧ (z.minArea : ℝ) ≤ s.realArea ∧ z.minOD ≤ s.od ∧ z.minWall ≤ s.wall

theorem holds_secondMoment (s : Section) : Holds s.secondMoment s.realI := by
  unfold Section.secondMoment Section.realI
  cases h : s.shape
  · have := holds_scale (s.quartic / 64) holds_pi
    convert this using 1
    simp only [Section.quartic, Section.inner]; push_cast; ring
  · simp only
    convert holds_exact (s.quartic / 12) using 1
    simp only [Section.quartic, Section.inner]; push_cast; ring

theorem holds_area (s : Section) : Holds s.area s.realArea := by
  unfold Section.area Section.realArea
  cases h : s.shape
  · have := holds_scale (s.quadratic / 4) holds_pi
    convert this using 1
    simp only [Section.quadratic, Section.inner]; push_cast; ring
  · simp only
    convert holds_exact s.quadratic using 1
    simp only [Section.quadratic, Section.inner]; push_cast; ring

theorem decides_meetsSize (s : Section) (z : Size) : Decides (meetsSizeTri s z) (MeetsSize s z) := by
  unfold meetsSizeTri MeetsSize
  have h1 := decides_ge (holds_secondMoment s) z.minI
  have h2 := decides_ge (holds_area s) z.minArea
  have h3 := Decides.ofDecide (z.minOD ≤ s.od)
  have h4 := Decides.ofDecide (z.minWall ≤ s.wall)
  exact ((h1.and h2).and (h3.and h4)).congr (by tauto)

end Chassis
