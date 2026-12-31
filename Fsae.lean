import Fsae.Vec3
import Fsae.Design
import Fsae.WellFormed
import Fsae.StrictJson
import Fsae.Parse
import Fsae.Canonical
import Fsae.Exact.Tri
import Fsae.Exact.Interval
import Fsae.Exact.Section
import Fsae.Rules.Basic
import Fsae.Rules.Sizes
import Fsae.Exact.Geometry
import Fsae.Idealise
import Fsae.Rules.Frame
import Fsae.Rules.Geometry
import Fsae.Rules.Structure
import Fsae.Rules.Template
import Fsae.RuleText
import Fsae.Catalogue
import Fsae.Report
import Fsae.Rules.Layout
import Fsae.Layout
import Fsae.Rules.Harness
import Fsae.Rules.Brakes
import Fsae.Rules.Fuel
import Fsae.Rules.Bodywork
import Fsae.Rules.Jacking
import Fsae.Rules.LapPosition
import Fsae.Rules.CockpitTemplates
import Fsae.Rules.Steering
import Fsae.Rules.Hollow
import Fsae.Rules.Intake
import Fsae.Rules.Ground
import Fsae.Rules.Triangulation
import Fsae.Rules.Supports
import Fsae.Rules.Aero
import Fsae.Rules.Shutdown
import Fsae.Rules.Fluids
import Fsae.Rules.Exhaust
import Fsae.Rules.Drivetrain
import Fsae.Rules.Floor
import Fsae.Rules.Lines
import Fsae.Rules.Fasteners
import Fsae.Rules.BrakeSystem
import Fsae.Rules.DriverSystems
import Fsae.Rules.PowertrainSystems
import Fsae.Rules.SightLines
import Fsae.Rules.Stability
import Fsae.Rules.IdentificationSystems
import Fsae.RealParts
import Fsae.RealPartsParse
import Fsae.DetailChecks

/-!
# Fsae: the checker

What runs: the strict JSON parsers for the frame (`design.json`) and the car layout
(`layout.json`), exact geometry over ℚ, every rule check, the rule catalogue with the
verbatim rule text, and the report. No Mathlib. `FsaeProofs` proves each check right.
-/
