import FsaeProofs.Smoke
import FsaeProofs.Decides
import FsaeProofs.Bridge.Interval
import FsaeProofs.Bridge.Angle
import FsaeProofs.Bridge.Geometry
import FsaeProofs.Bridge.Surface
import FsaeProofs.Real.Section
import FsaeProofs.Real.Geometry
import FsaeProofs.Rules.Common
import FsaeProofs.Rules.Sizes
import FsaeProofs.Rules.Geometry
import FsaeProofs.Rules.Structure
import FsaeProofs.Rules.Template
import FsaeProofs.Rules.Layout
import FsaeProofs.Rules.LayoutFrame
import FsaeProofs.Rules.Cockpit
import FsaeProofs.Rules.Envelope
import FsaeProofs.Rules.Seat
import FsaeProofs.Rules.Packaging
import FsaeProofs.Rules.Harness
import FsaeProofs.Rules.Brakes
import FsaeProofs.Rules.Fuel
import FsaeProofs.Rules.Bodywork
import FsaeProofs.Rules.Jacking
import FsaeProofs.Rules.LapPosition
import FsaeProofs.Rules.CockpitTemplates
import FsaeProofs.Rules.Steering
import FsaeProofs.Rules.Hollow
import FsaeProofs.Rules.Intake
import FsaeProofs.Rules.Ground
import FsaeProofs.Rules.Triangulation
import FsaeProofs.Rules.Supports
import FsaeProofs.Rules.Aero
import FsaeProofs.Rules.Shutdown
import FsaeProofs.Rules.Fluids
import FsaeProofs.Rules.Exhaust
import FsaeProofs.Rules.Drivetrain
import FsaeProofs.Rules.Floor
import FsaeProofs.Rules.Lines
import FsaeProofs.Rules.Fasteners
import FsaeProofs.Rules.BrakeSystem
import FsaeProofs.Rules.DriverSystems
import FsaeProofs.Rules.PowertrainSystems
import FsaeProofs.Rules.IdentificationSystems
import FsaeProofs.Rules.SightLines
import FsaeProofs.Rules.Stability
import FsaeProofs.Details
import FsaeProofs.Rules.Enclosed
import FsaeProofs.Idealise
import FsaeProofs.Verified
import FsaeProofs.RealParts

/-!
# FsaeProofs: every check decides its rule

For each check in `Fsae`, the rule as a statement over ℝ (`Spec`) and a proof that the
check decides it (`Decides`): `yes` implies the statement, `no` its negation.
`FsaeProofs.Verified` ties the proved list to the lists the commands run, by `rfl`.
-/
