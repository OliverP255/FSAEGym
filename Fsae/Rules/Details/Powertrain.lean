import Fsae.Rules.Details.Basic

/-!
# Electronic throttle, compressed gas, hydraulics, engine, fuel and exhaust details: T.4, T.6 and IC

A car with a mechanical throttle (`throttleControl.type`) meets T.4 and IC.4 because they do not apply to it. Documents and approvals
(the ETC Notice of Intent and Systems Form) are not about the design.
-/

namespace Fsae.Detail

def etc (c : Cond) : Cond := noEtc |. c
def analogue : Cond := w "signal" ["analogue"] ["digitalBus", "viaOtherModule"]
def digital : Cond := w "signal" ["digitalBus"] ["analogue", "viaOtherModule"]
/-- An open or short circuit reads outside the range the controller accepts, through a pull-up or pull-down resistor. -/
def openCircuitSeen : Cond := w "pullResistor" ["pullUp", "pullDown"] ["none"] &.
  (.f "openCircuitV" <. "validFromV" |. .f "validToV" <. "openCircuitV") &. (.f "shortCircuitV" <. "validFromV" |. .f "validToV" <. "shortCircuitV")
def checkable : Cond := w "inspectionAccess" ["ownConnector", "breakoutBox"] ["none", "sharedConnector"]
def lossDetected : Cond := on "detectsSensorFailure" &. on "detectsOutOfRange" &. on "detectsCorruptMessage" &. on "detectsLostMessage" &. 0 <. "timeoutMs"

/-! ## T.4.2 accelerator pedal sensors: `pedalSensors` -/

def T_4_1 : DetailRule := ⟨"T.4.1", "whether the car has an electronic throttle is declared, so that T.4 is applied to one that has",
  one "throttleControl" (w "type" ["mechanical", "electronic"] []), "", false⟩
def pedal (c : Cond) : Cond := etc (one "acceleratorPedal" c)
def apps (c : Cond) : Cond := etc (some_ "pedalSensors" c)
def T_4_2_1 : DetailRule := ⟨"T.4.2.1", "the accelerator pedal works the sensors, and has at least two return springs, not those in the sensors, each able to return it to 0% alone",
  pedal (on "worksSensors" &. 2 ≤. "returnSprings" &. off "countsSensorSprings" &. .f "greatestReturnForceNeededN" <. "weakestSpringForceN"), "", false⟩
def T_4_2_2 : DetailRule := ⟨"T.4.2.2", "there are at least two pedal sensors, electrically separate from each other",
  etc (2 ≤. .count "pedalSensors" &. .all "pedalSensors" (w "supply" ["own"] ["shared"] &. w "ground" ["own"] ["shared"])), "", false⟩
def T_4_2_3 : DetailRule := ⟨"T.4.2.3", "every pair of pedal sensors has transfer functions that differ in slope or offset, and differs by at least 10% wherever the pedal is above 10%; an open circuit reads as 0% by a pull-up or pull-down resistor",
  etc (some_ "pedalSensorPairs" ((0 <. "slopeDifference" |. 0 <. "offsetDifferenceV") &. 10 ≤. "leastDifferenceAbove10Percent")) &.
    apps (w "pullResistor" ["pullUp", "pullDown"] ["none"] &. eq "openCircuitReadsPercent" 0), "", false⟩
def plaus (c : Cond) : Cond := etc (one "throttlePlausibility" c)
def T_4_2_4 : DetailRule := ⟨"T.4.2.4", "the controller calls the pedal sensors implausible when they differ by more than 10% of pedal travel, or less", plaus (.f "pedalSensorLimitPercent" ≤. 10), "the approval of a larger value", false⟩
def T_4_2_5 : DetailRule := ⟨"T.4.2.5", "when the pedal sensors stay implausible for 100 ms the power to the electronic throttle is stopped completely",
  plaus (.f "pedalSensorDelayMs" ≤. 100 &. w "pedalSensorAction" ["throttlePowerOff"] ["reducedPower", "warningOnly", "none"]), "", false⟩
def T_4_2_6 : DetailRule := ⟨"T.4.2.6", "a third pedal sensor is used to outvote a failed one only when the other two agree within 10%",
  etc (.count "pedalSensors" ≤. 2 |. one "throttlePlausibility" (off "votesWithTwoPedalSensors" |. .f "pedalVoteLimitPercent" ≤. 10)), "", false⟩
def T_4_2_7 : DetailRule := ⟨"T.4.2.7", "every pedal sensor has its own detachable connector, or an inline switchable breakout box", apps checkable, "the check at inspection", false⟩
def T_4_2_8 : DetailRule := ⟨"T.4.2.8", "every pedal sensor's signal goes straight to a controller, analogue or by a data bus", apps (analogue |. digital), "", false⟩
def T_4_2_9 : DetailRule := ⟨"T.4.2.9", "the controller detects every failure of a pedal sensor or its wiring and treats it as an implausibility",
  apps ((analogue &. openCircuitSeen) |. (digital &. lossDetected)) &. plaus (on "sensorFailureTreatedAsImplausible"), "", false⟩
def T_4_2_10 : DetailRule := ⟨"T.4.2.10", "with an analogue signal, an open or short circuit of a pedal sensor reads outside the accepted range, by pull-up or pull-down resistors", apps (digital |. openCircuitSeen), "", false⟩
def T_4_2_11 : DetailRule := ⟨"T.4.2.11", "with a digital signal, the controller detects a failed pedal sensor, an out of range signal, corrupted messages and lost messages, with a time out", apps (analogue |. lossDetected), "a: the description in the ETC Systems Form", false⟩
def T_4_2_12 : DetailRule := ⟨"T.4.2.12", "the torque command is checked at every stage from the pedal to the throttle: each stage detects a corrupted or lost command",
  etc (some_ "torqueCommandStages" (on "detectsCorruptMessage" &. on "detectsLostMessage")), "", false⟩

/-! ## T.4.3 brake sensor: `brakeSensors` -/

def bse (c : Cond) : Cond := etc (some_ "brakeSensors" c)
def T_4_3_1 : DetailRule := ⟨"T.4.3.1", "a sensor or switch measures the brake pedal's position or the brake pressure", bse (w "measures" ["pedalPosition", "brakePressure"] ["pedalForce", "wheelSpeed", "other"]), "", false⟩
def T_4_3_2 : DetailRule := ⟨"T.4.3.2", "every brake sensor signal has its own detachable connector or an inline switchable breakout box, and disconnecting it affects nothing else", bse (checkable &. eq "otherConnectionsAffected" 0), "the check at inspection", false⟩
def T_4_3_3 : DetailRule := ⟨"T.4.3.3", "every brake sensor's signal goes straight to a controller, which detects a failure that lasts 100 ms and stops the electronic throttle's power completely",
  bse ((analogue &. openCircuitSeen |. digital &. lossDetected) &. .f "failureDelayMs" ≤. 100 &. w "failureAction" ["throttlePowerOff"] ["reducedPower", "warningOnly", "none"]), "", false⟩
def T_4_3_4 : DetailRule := ⟨"T.4.3.4", "with an analogue signal, an open or short circuit of a brake sensor reads outside the accepted range, by pull-up or pull-down resistors", bse (digital |. openCircuitSeen), "", false⟩
def T_4_3_5 : DetailRule := ⟨"T.4.3.5", "with a digital signal, the controller detects a failed brake sensor, an out of range signal, corrupted messages and lost messages, and a sensor failure stops the power at once",
  bse (analogue |. (lossDetected &. w "failureAction" ["throttlePowerOff"] ["reducedPower", "warningOnly", "none"])), "a: the description in the ETC Systems Form", false⟩

/-! ## IC.4 -/

def body (c : Cond) : Cond := etc (one "electronicThrottle" c)
def IC_4_1_1 : DetailRule := ⟨"IC.4.1.1", "without power the electronic throttle goes back to idle", body (.f "unpoweredOpeningPercent" ≤. "idleOpeningPercent"), "", false⟩
def IC_4_1_2 : DetailRule := ⟨"IC.4.1.2", "at least two sources of energy can return the throttle to idle; at least one is a return spring, not one in the position sensor, that can do it alone when the actuator has no power",
  body (2 ≤. "returnEnergySources" &. 1 ≤. "returnSprings" &. off "countsSensorSprings" &. .f "greatestReturnTorqueNeededNm" <. "weakestSpringTorqueNm"), "", false⟩
def IC_4_1_3 : DetailRule := ⟨"IC.4.1.3", "the throttle is not blipped on downshifts, or each blip needs a downshift request, is limited in time and opening, and is cut by the plausibility checks",
  body (off "blipsOnDownshift" |. (on "blipNeedsDownshift" &. .f "blipMs" ≤. 1000 &. 0 <. "blipMs" &. .f "blipOpeningPercent" <. 100 &. on "plausibilityChecksCutBlip")), "the analysis in the ETC Systems Form", false⟩
def tps (c : Cond) : Cond := etc (some_ "throttleSensors" c)
def IC_4_4_1 : DetailRule := ⟨"IC.4.4.1", "every throttle sensor measures the throttle or its actuator, scaled from 0% fully closed to 100% wide open",
  tps (w "measures" ["throttle", "actuator"] ["pedal", "airflow", "other"] &. eq "readsClosedPercent" 0 &. eq "readsWideOpenPercent" 100), "", false⟩
def IC_4_4_2 : DetailRule := ⟨"IC.4.4.2", "there are at least two separate throttle sensors, and they share supply or reference lines only if an offset of those lines is detected",
  etc (2 ≤. .count "throttleSensors" &. .all "throttleSensors" (on "separateSensor" &. ((w "supply" ["own"] ["shared"] &. w "ground" ["own"] ["shared"]) |. on "detectsSupplyOffset"))), "", false⟩
def IC_4_4_3 : DetailRule := ⟨"IC.4.4.3", "the controller calls the throttle sensors implausible when they differ by more than 10% of throttle position, or less", plaus (.f "throttleSensorLimitPercent" ≤. 10), "the approval of a larger value", false⟩
def IC_4_4_4 : DetailRule := ⟨"IC.4.4.4", "when the throttle sensors stay implausible for 100 ms the power to the electronic throttle is shut down",
  plaus (.f "throttleSensorDelayMs" ≤. 100 &. w "throttleSensorAction" ["throttlePowerOff"] ["reducedPower", "warningOnly", "none"]), "", false⟩
def IC_4_4_5 : DetailRule := ⟨"IC.4.4.5", "a third throttle sensor is used to outvote a failed one only when the other two agree within 10%",
  etc (.count "throttleSensors" ≤. 2 |. one "throttlePlausibility" (off "votesWithTwoThrottleSensors" |. .f "throttleVoteLimitPercent" ≤. 10)), "", false⟩
def IC_4_4_6 : DetailRule := ⟨"IC.4.4.6", "every throttle sensor signal has its own detachable connector or an inline switchable breakout box, and disconnecting it affects nothing else", tps (checkable &. eq "otherConnectionsAffected" 0), "the check at inspection", false⟩
def IC_4_4_7 : DetailRule := ⟨"IC.4.4.7", "every throttle sensor's signal goes straight to the throttle controller, which detects its failures and treats them as an implausibility",
  tps ((analogue &. openCircuitSeen) |. (digital &. lossDetected)) &. plaus (on "sensorFailureTreatedAsImplausible"), "", false⟩
def IC_4_4_8 : DetailRule := ⟨"IC.4.4.8", "with an analogue signal, an open or short circuit of a throttle sensor reads outside the accepted range, by pull-up or pull-down resistors", tps (digital |. openCircuitSeen), "", false⟩
def IC_4_4_9 : DetailRule := ⟨"IC.4.4.9", "with a digital signal, the controller detects a failed throttle sensor, an out of range signal, corrupted messages and lost messages, with a time out", tps (analogue |. lossDetected), "a: the description in the ETC Systems Form", false⟩
def IC_4_7_1 : DetailRule := ⟨"IC.4.7.1", "when the brakes are on and the throttle is open by more than the permitted amount for one second, the throttle's power is shut down; if it has not closed one second later, fuel and ignition are cut",
  plaus (0 ≤. "brakingThrottleLimitPercent" &. .f "brakingThrottleLimitPercent" <. 100 &. .f "brakingThrottleDelayMs" ≤. 1000 &. w "brakingThrottleAction" ["throttlePowerOff"] ["reducedPower", "warningOnly", "none"] &.
    .f "brakingFuelCutDelayMs" ≤. 1000 &. on "brakingCutsFuelAndIgnition"), "the demonstration at inspection", false⟩
def IC_4_7_2 : DetailRule := ⟨"IC.4.7.2", "when the throttle is more than 10% from its target for one second, its power is shut down; if the difference is not under 10% one second later, fuel and ignition are cut. The car has a way to set such an error to show it",
  plaus (.f "targetLimitPercent" ≤. 10 &. .f "targetDelayMs" ≤. 1000 &. w "targetAction" ["throttlePowerOff"] ["reducedPower", "warningOnly", "none"] &. .f "targetFuelCutDelayMs" ≤. 1000 &. on "targetCutsFuelAndIgnition" &. on "errorCanBeSimulated"), "c: the demonstration at inspection", false⟩
def IC_4_7_3 : DetailRule := ⟨"IC.4.7.3", "a shutdown stays until the throttle sensors show the unpowered default position, or less, for at least one second",
  plaus (1000 ≤. "shutdownHeldMs" &. .f "shutdownReleasedAtPercent" ≤. .at_ "electronicThrottle" "unpoweredOpeningPercent"), "", false⟩

/-- The conditions of a list of rules, all together. -/
def allOf (rs : List DetailRule) : Cond := rs.foldr (fun r c => r.cond &. c) (0 ≤. 0)
def IC_4_5 : DetailRule := ⟨"IC.4.5", "the accelerator pedal sensors meet every check of T.4.2", allOf [T_4_2_1, T_4_2_2, T_4_2_3, T_4_2_4, T_4_2_5, T_4_2_6, T_4_2_7, T_4_2_8, T_4_2_9, T_4_2_10, T_4_2_11, T_4_2_12], "", false⟩
def IC_4_6 : DetailRule := ⟨"IC.4.6", "the brake sensors meet every check of T.4.3", allOf [T_4_3_1, T_4_3_2, T_4_3_3, T_4_3_4, T_4_3_5], "", false⟩

/-! ### IC.4.8 the BSPD: `brakePlausibilityDevice` -/

def bspd (c : Cond) : Cond := etc (one "brakePlausibilityDevice" c)
def IC_4_8_1 : DetailRule := ⟨"IC.4.8.1", "a standalone BSPD circuit watches the electronic throttle, apart from the controller that makes the IC.4.7 checks", bspd (w "circuit" ["standalone"] ["insideController", "sharedBoard"] &. on "besidesThePlausibilityChecks"), "", false⟩
def IC_4_8_2 : DetailRule := ⟨"IC.4.8.2", "the BSPD has no programmable part", bspd (eq "programmableParts" 0), "", false⟩
def IC_4_8_3 : DetailRule := ⟨"IC.4.8.3", "every sensor signal goes straight to the BSPD, not through another module", bspd (w "sensorSignals" ["direct"] ["viaOtherModule"]), "", false⟩
def IC_4_8_4 : DetailRule := ⟨"IC.4.8.4", "the BSPD trips on hard braking with the throttle more than 10% open for one second, and on the loss of a braking or a throttle signal for 100 ms",
  bspd (on "watchesHardBraking" &. .f "throttleLimitPercent" ≤. 10 &. .f "bothDelayMs" ≤. 1000 &. .f "brakeSignalLossMs" ≤. 100 &. .f "throttleSignalLossMs" ≤. 100), "", false⟩
def IC_4_8_5 : DetailRule := ⟨"IC.4.8.5", "each condition of IC.4.8.4 makes the BSPD open the Shutdown Circuit", bspd (w "whenTripped" ["opensShutdownCircuit"] ["cutsThrottleOnly", "warningOnly", "none"]), "", false⟩
def IC_4_8_6 : DetailRule := ⟨"IC.4.8.6", "a tripped BSPD is reset only by turning the Primary Master Switch off and on", bspd (w "resetBy" ["primaryMasterSwitch"] ["automatic", "cockpitMainSwitch", "button"]), "", false⟩
def IC_4_8_7 : DetailRule := ⟨"IC.4.8.7", "the BSPD keeps its power, and so stays tripped, when the Cockpit Main Switch is off", bspd (w "suppliedFrom" ["primaryMasterSwitchOnly"] ["afterCockpitMainSwitch", "battery"]), "", false⟩
def IC_4_8_8 : DetailRule := ⟨"IC.4.8.8", "without power the BSPD's contact in the Shutdown Circuit is open", bspd (w "contactWithoutPower" ["open"] ["closed"]), "", false⟩
def IC_4_8_9 : DetailRule := ⟨"IC.4.8.9", "the brake signal, the throttle signal and the power of the BSPD alone can each be disconnected, by detachable connectors or an inline switchable breakout box",
  bspd (checkable &. on "brakeSignalSeparable" &. on "throttleSignalSeparable" &. on "powerSeparable"), "the check at inspection", false⟩

/-! ## T.6.1 compressed gas: `gasSystems`, empty when the car has none -/

def gas (c : Cond) : Cond := .all "gasSystems" c
def metalShield : Cond := w "shieldMaterial" ["steel", "aluminum"] ["none", "plastic", "composite"] &. 1 ≤. "shieldThicknessMm"
def T_6_1_1 : DetailRule := ⟨"T.6.1.1", "the gas of every compressed gas actuator is not flammable", gas (w "gas" ["air", "nitrogen", "carbonDioxide", "argon", "helium"] ["hydrogen", "propane", "butane", "acetylene", "oxygen"]), "", false⟩
def T_6_1_2 : DetailRule := ⟨"T.6.1.2", "every gas cylinder is a commercial one, rated for at least the pressure used, certified by an accredited laboratory of its country, and labelled or stamped",
  gas (w "cylinderMadeBy" ["commercial"] ["team", "modified"] &. .f "greatestPressureBar" ≤. "cylinderRatedBar" &. w "certifiedBy" ["accreditedLaboratory"] ["maker", "none"] &. w "marking" ["label", "stamp"] ["none"]), "", false⟩
def T_6_1_3 : DetailRule := ⟨"T.6.1.3", "the pressure regulator is mounted directly on the cylinder", gas (w "regulatorMountedOn" ["cylinder"] ["line", "chassis", "none"]), "", false⟩
def T_6_1_4 : DetailRule := ⟨"T.6.1.4", "a relief valve that cannot be adjusted opens below the cylinder's rated pressure", gas (0 <. "reliefPressureBar" &. .f "reliefPressureBar" <. "cylinderRatedBar" &. off "reliefAdjustable"), "", false⟩
def T_6_1_5 : DetailRule := ⟨"T.6.1.5", "the lines and fittings are rated for at least the greatest pressure the system can reach", gas (.f "greatestPressureBar" ≤. "lineRatedBar" &. .f "greatestPressureBar" ≤. "fittingRatedBar"), "", false⟩
def T_6_1_6 : DetailRule := ⟨"T.6.1.6", "at every heat source the cylinder is insulated or shielded, so that it stays within its rated temperature", gas (w "heatProtection" ["insulated", "heatShield", "noHeatSourceNear"] ["none"] &. .f "cylinderGreatestC" ≤. "cylinderRatedC"), "", false⟩
def T_6_1_7 : DetailRule := ⟨"T.6.1.7", "a cylinder within 150 mm of the exhaust is metal, or has the thermal protection of T.1.6.3: no contact, or 8 mm of insulation; a 25 mm air gap; and a metal shield of 0.4 mm, or foil with the insulation",
  gas (150 <. "gapToExhaustMm" |. w "cylinderMaterial" ["steel", "aluminum"] ["composite", "plastic"] |.
    (25 ≤. "gapToExhaustMm" &. (.q (2/5) ≤. "exhaustShieldMm" |. (on "reflectiveFoil" &. 8 ≤. "exhaustInsulationMm")))), "", false⟩
def shoulderMount : Expr := carNum "lowest shoulder belt anchor" (fun d => (d.points.filter (·.role == .shoulderBeltAnchor)).map (·.at_.z)) least
def T_6_1_8 : DetailRule := ⟨"T.6.1.8", "the cylinder, regulator and relief valve are bolted to the chassis, do not overlap the driver in side view, are below the shoulder belt mounts, and the cylinder's axis does not point at the driver",
  gas (w "mounting" ["boltedBracket", "boltedBand"] ["tie", "tape", "hookAndLoop", "none"] &. 0 <. "sideViewGapToDriverMm" &. .f "topMm" <. shoulderMount &. 0 <. "axisClearanceToDriverMm"), "", false⟩
def T_6_1_9 : DetailRule := ⟨"T.6.1.9", "the cylinder and lines are inside the frame's envelope, which guards them in a rollover or a collision from any side, and out of the plane of rotating parts or behind a scatter shield",
  gas (0 ≤. "leastDepthInsideFrameEnvelopeMm" &. (off "inPlaneOfRotatingParts" |. w "drivetrainShield" ["scatterShield"] ["none", "bodywork", "plastic"])), "", false⟩
def T_6_1_10 : DetailRule := ⟨"T.6.1.10", "a steel or aluminum shield of at least 1 mm is between the driver and the pressurized system, 25 mm or more from it", gas (metalShield &. 25 ≤. "shieldGapMm"), "", false⟩

/-- `highPressureHydraulics`: pumps and lines at 2100 kPa or more, but for brakes and hydraulic clutches; empty when there are none. -/
def T_6_2_1 : DetailRule := ⟨"T.6.2.1", "a shield is between every hydraulic pump or line at 2100 kPa or more and the driver, and between it and a person beside the car. An empty list means there is none",
  .all "hydraulicPartsNotBrakes" (.f "pressureKPa" <. 2100 |. (eq "lineOfSightToDriverMm" 0 &. eq "lineOfSightToOutsideMm" 0)), "", false⟩
def T_6_2_2 : DetailRule := ⟨"T.6.2.2", "each of those shields is steel or aluminum of at least 1 mm", .all "hydraulicPartsNotBrakes" (.f "pressureKPa" <. 2100 |. metalShield), "", false⟩

/-! ## IC.1 to IC.9 -/

def IC_1_1_1 : DetailRule := ⟨"IC.1.1.1", "every engine is a four stroke piston engine, and all together displace 710 cc or less",
  some_ "engines" (w "kind" ["piston"] ["rotary", "turbine", "other"] &. eq "strokes" 4 &. 0 <. "displacementCc" &. .at_ "powertrain" "totalDisplacementCc" ≤. 710 &. .f "displacementCc" * .count "engines" ≤. .at_ "powertrain" "totalDisplacementCc"), "", false⟩
def IC_1_1_2 : DetailRule := ⟨"IC.1.1.2", "nothing but the engine drives the wheels: no electric motor or other device puts stored energy into the drivetrain", one "powertrain" (eq "otherDriveMotors" 0), "", false⟩
def IC_2_4_4 : DetailRule := ⟨"IC.2.4.4", "a gauge as wide as the restrictor reaches it in a straight line once the parts that come off with hand tools are off",
  one "restrictorAccess" (.f "restrictorMm" ≤. "clearPathMm" &. w "partsRemovedWith" ["nothing", "handTools"] ["cutting", "engineRemoval"]), "", false⟩
def IC_5_1_3 : DetailRule := ⟨"IC.5.1.3", "nothing but the fuel and air is fed to the engine: no nitrous oxide, water, methanol or other agent. An empty list means there is none", none_ "otherAgentsToEngine", "", false⟩
def IC_5_3_5 : DetailRule := ⟨"IC.5.3.5", "the tank can be emptied without taking it out, by a drain or a line that reaches its lowest point",
  one "tankDrain" (w "by" ["drainValve", "drainPlug", "pumpLine", "siphonThroughFiller"] ["none", "tankRemoval"] &. .f "fuelLeftL" ≤. .q (1/5)), "", false⟩
def IC_5_4_8 : DetailRule := ⟨"IC.5.4.8", "the fuel cap locks against turning or lifting, and holds more pressure than the fuel puts on it with the car upside down and a full tank. The rule gives no number; ten times that head is asked, for the shock of a rollover",
  one "fuelCap" (w "lock" ["threaded", "cam", "latched"] ["pushOn", "none"] &. 0 <. "invertedHeadKPa" &. 10 * "invertedHeadKPa" ≤. "holdsKPa"), "", false⟩
def IC_5_6_1 : DetailRule := ⟨"IC.5.6.1", "with a full tank, at the car's greatest sideways and lengthways acceleration, the fuel's surface stays below every vent opening, or a valve closes the vent",
  some_ "fuelVents" (w "valve" ["floatValve", "rolloverValve"] ["none", "checkValveOnly"] |. (.f "surfaceAtVentCorneringMm" <. "ventOpeningMm" &. .f "surfaceAtVentAcceleratingMm" <. "ventOpeningMm" &. .f "surfaceAtVentBrakingMm" <. "ventOpeningMm")), "", false⟩
def IC_5_7_1 : DetailRule := ⟨"IC.5.7.1", "every fuel line is clipped or bracketed to the vehicle or engine, near both ends and between, with no free length over 300 mm. The rule gives no number; 300 mm is this page's reading",
  some_ "fuelLineRuns" (w "heldBy" ["clamp", "bracket", "bulkheadFitting"] ["tie", "tape", "nothing"] &. w "heldTo" ["frame", "engine", "firewall"] ["bodywork", "exhaust", "nothing"] &. .f "longestFreeLengthMm" ≤. 300), "", false⟩
def IC_5_7_2 : DetailRule := ⟨"IC.5.7.2", "every fuel line is out of the plane of rotating parts or behind a scatter shield, and is inside the frame or behind a metal shield",
  some_ "fuelLineRuns" ((off "inPlaneOfRotatingParts" |. w "drivetrainShield" ["scatterShield"] ["none", "bodywork", "plastic"]) &. w "collisionProtection" ["insideFrame", "metalShield"] ["none", "bodywork"]), "", false⟩

/-- `fuelInjection.pressureBar` is the greatest fuel pressure; IC.6.2 applies from 10 bar or with direct injection. -/
def lowPressure : Cond := .all "fuelInjection" (.f "pressureBar" <. 10 &. w "into" ["port"] ["cylinder"])
def high (c : Cond) : Cond := lowPressure |. c
def IC_6_2_1 : DetailRule := ⟨"IC.6.2.1", "every fuel line is classed by the rule's own definition: high pressure at 10 bar or more or between the boost pump and the injectors, else low",
  some_ "fuelLineRuns" ((w "class" ["high"] ["low"] &. (10 ≤. "linePressureBar" |. on "afterBoostPump")) |. (w "class" ["low"] ["high"] &. .f "linePressureBar" <. 10 &. off "afterBoostPump")), "", false⟩
def lines (cls : String) (c : Cond) : Cond := .all "fuelLineRuns" (w "class" (["high", "low"].filter (· != cls)) [cls] |. c)
def IC_6_2_2 : DetailRule := ⟨"IC.6.2.2", "every high pressure fuel line is stainless steel rigid line or Aeroquip FC807 hose, has no elastomeric seal, and is rigidly fastened to structural engine parts every 100 mm",
  high (lines "high" (w "construction" ["stainlessRigid", "aeroquipFC807"] ["stainlessBraidedPtfe", "metalBraidedHose", "rubberHose", "reinforcedRubberHose", "plasticTube"] &. eq "elastomericSeals" 0 &. .f "greatestFasteningPitchMm" ≤. 100 &. w "heldTo" ["engine"] ["frame", "firewall", "bodywork", "exhaust", "nothing"])), "a: the approval of an equivalent product", false⟩
def IC_6_2_3 : DetailRule := ⟨"IC.6.2.3", "with high pressure or direct injection, every low pressure flexible fuel line is metal braided hose with threaded fittings, or reinforced rubber hose with abrasion protection",
  high (lines "low" (w "construction" ["stainlessRigid"] ["metalBraidedHose", "reinforcedRubberHose", "rubberHose", "plasticTube", "stainlessBraidedPtfe", "aeroquipFC807"] |.
    (w "construction" ["metalBraidedHose", "stainlessBraidedPtfe", "aeroquipFC807"] ["reinforcedRubberHose", "rubberHose", "plasticTube", "stainlessRigid"] &. w "fittings" ["threaded"] ["barbed", "clamped"]) |.
    (w "construction" ["reinforcedRubberHose"] ["metalBraidedHose", "rubberHose", "plasticTube", "stainlessRigid", "stainlessBraidedPtfe", "aeroquipFC807"] &. on "abrasionProtected"))), "", false⟩
def inj (c : Cond) : Cond := high (one "highPressureFuel" c)
def IC_6_2_4 : DetailRule := ⟨"IC.6.2.4", "the high pressure fuel rail is held to the block or head by brackets and Critical Fasteners that hold it at the greatest regulated pressure with no help from cylinder pressure",
  inj (w "railHeldTo" ["cylinderHead", "engineBlock"] ["frame", "intake", "other"] &. w "railHeldBy" ["bracketAndBolts"] ["hoseClamp", "tie", "safetyWire"] &. critical &. 0 <. "railLoadN" &. .f "railLoadN" ≤. "railStrengthN"), "", false⟩
def IC_6_2_5 : DetailRule := ⟨"IC.6.2.5", "the high pressure fuel pump is rigidly mounted to the cylinder head or block", inj (w "pumpHeldTo" ["cylinderHead", "engineBlock"] ["frame", "bodywork", "other"] &. w "pumpMount" ["rigid"] ["isolated", "flexible"]), "", false⟩
def IC_6_2_6 : DetailRule := ⟨"IC.6.2.6", "an external pressure regulator joins the high and low pressure sides, in parallel with the boost pump", inj (w "regulator" ["external"] ["insidePumpOnly", "none"] &. w "regulatorPlace" ["parallelToBoostPump"] ["inSeries", "beforePump"]), "", false⟩

def outletRear : Expr := carNum "foremost Exhaust Outlet" (fun d => (d.points.filter (·.role == .exhaustOutlet)).map (·.at_.x)) most
def headX : Expr := .car "driver's head centre" fun d => d.driverTemplate.map (·.head.x)
def IC_7_2_1 : DetailRule := ⟨"IC.7.2.1", "every Exhaust Outlet is behind the driver's head, points rearward or to the side and not forward or into the car, and a firewall closes the way from the low pressure behind the car to the cockpit",
  outletRear <. headX &. some_ "exhaustOutlets" (w "points" ["rearward", "sideward"] ["forward", "upAtDriver", "intoCar"]) &. one "cockpitRear" (w "closedBy" ["firewall"] ["none", "partFirewall"]), "", false⟩
def IC_7_5_1 : DetailRule := ⟨"IC.7.5.1", "the measured sound level is at most 103 dBC at idle and 110 dBC at every other speed up to the test speed (IN.12.5)",
  one "sound" (.f "idleDbc" ≤. 103 &. .f "greatestDbc" ≤. 110 &. .f "testSpeedRpm" ≤. "measuredUpToRpm"), "", false⟩

def powertrainRules : List DetailRule := [T_4_1, T_4_2_1, T_4_2_2, T_4_2_3, T_4_2_4, T_4_2_5, T_4_2_6, T_4_2_7, T_4_2_8, T_4_2_9, T_4_2_10, T_4_2_11, T_4_2_12, T_4_3_1, T_4_3_2, T_4_3_3, T_4_3_4, T_4_3_5,
  T_6_1_1, T_6_1_2, T_6_1_3, T_6_1_4, T_6_1_5, T_6_1_6, T_6_1_7, T_6_1_8, T_6_1_9, T_6_1_10, T_6_2_1, T_6_2_2,
  IC_1_1_1, IC_1_1_2, IC_2_4_4, IC_4_1_1, IC_4_1_2, IC_4_1_3, IC_4_4_1, IC_4_4_2, IC_4_4_3, IC_4_4_4, IC_4_4_5, IC_4_4_6, IC_4_4_7, IC_4_4_8, IC_4_4_9, IC_4_5, IC_4_6, IC_4_7_1, IC_4_7_2, IC_4_7_3,
  IC_4_8_1, IC_4_8_2, IC_4_8_3, IC_4_8_4, IC_4_8_5, IC_4_8_6, IC_4_8_7, IC_4_8_8, IC_4_8_9, IC_5_1_3, IC_5_3_5, IC_5_4_8, IC_5_6_1, IC_5_7_1, IC_5_7_2,
  IC_6_2_1, IC_6_2_2, IC_6_2_3, IC_6_2_4, IC_6_2_5, IC_6_2_6, IC_7_2_1, IC_7_5_1]

end Fsae.Detail
