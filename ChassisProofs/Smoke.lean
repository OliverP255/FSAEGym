import ChassisProofs.Prelude

/-! Smoke test: the proof library sees both Mathlib and the executable checker,
and a checker coordinate (a `Rat`) casts to ℝ. -/

open Chassis

example (v : Vec3) : ((v.x + v.y : ℚ) : ℝ) = (v.x : ℝ) + (v.y : ℝ) := by push_cast; rfl
