# The car: design summary

A Formula SAE 2027 internal-combustion car for a USD 20,000 parts budget. This page is the overview; the data behind each number is in the folder named beside it. Nothing has been built: every value is a design value, and those marked ESTIMATE are not from `inputs/`.

![The whole car, drawn from the design data](car-systems/car.png)

![Side view](car-systems/car-side.png)

## Main numbers

| | value | from |
|---|---|---|
| parts cost | USD 19,993.86 of 20,000, with USD 1,176 of contingency unspent | `parts-selection/` |
| mass without driver | 238.9 kg (target 230) | `car-frame/mass.py` |
| with a 95 kg driver | 333.9 kg, 52.1% on the rear axle, CG 327 mm high | `car-frame/mass.py` |
| wheelbase, track | 1840 mm; 1280 mm front, 1240 mm rear | `car-layout/` |
| frame | 55 steel tubes, 33.0 kg, about 1150 N m/deg in torsion | `car-frame/` |
| engine | Honda CBR600RR, 599 cc, 20 mm restrictor, chain drive to a TRE MK2 Quaife ATB differential | `parts-selection/`, `car-layout/` |

## Systems

**Frame.** 25.4 mm steel tube in three walls: 2.413 mm hoops, shoulder harness bar and head restraint struts, 1.651 mm bulkhead and side impact, 1.245 mm elsewhere. The Anti Intrusion Plate is 2 mm steel, welded; the standard honeycomb attenuator is bonded to it, with a bulkhead diagonal.

**Suspension.** Double wishbones with pushrods and rockers, 56 mm of wheel travel. Roll centres 34 mm front and 54 mm rear. The dampers' 550 lb/in springs at a 0.5 motion ratio give 23 to 24 N/mm at the wheel and 2.9 Hz. All links are 5/8 x 0.049 in tube with 3/8 in rod ends in double shear; the lowest safety factor is 2.7 (yield of the front lower wishbone tubes at full braking), with loads 1.3 times the 1.4 g and 3 g bump cases (`car-systems/link_loads.py`). The track is set by the tilt test: with the tallest driver aboard the car rolls over at about 61 degrees against the 60 required, and still passes if the centre of gravity is 10 mm higher than estimated (`car-frame/tilt.py`; IN.11.2.2 in `systems-check`).

**Corners.** Designed in detail as solids (`car-corners/`), inside 8 in wide Keizer 4-lug wheels with Wilwood calipers. Each has a one-piece hub on two tapered roller bearings, a welded 4130 upright and a flat rotor. The front hubs are aluminium; the rear hubs are steel, splined for VW Golf Mk1 half shafts. Clearances are checked over full steer and wheel travel. The welds, press fits, spline and fatigue life are not yet calculated.

**Steering.** Go-kart rack behind the front axle, 28 degrees of lock at the inner wheel, 0.2 degrees of bump steer at either end of the travel.

**Brakes.** Two circuits from two 0.625 in master cylinders through a balance bar, four Wilwood GP200 calipers on 178 mm rotors. All four wheels lock at 1.4 g with 448 N on the pedal and 73% front bias. A 2000 N pedal load gives 89 MPa in the pedal and 30 MPa in the front lines.

**Fuel, intake, exhaust.** An 8 L tank between the Main Hoop and the seat back firewall. Cable throttle, 20 mm restrictor and a 3 L plenum over the cam cover. The exhaust runs low on the right to a silencer above the rear suspension, with the outlet 25 mm behind the rear axle and 500 mm high.

**Cockpit.** Kirkey 16 in seat, six-point SFI 16.1 harness, CONFOR head restraint on two struts, aluminium firewalls and a closed floor. No fuel, oil, coolant or engine part or line can be seen past the firewalls from anywhere the driver's body can be, in any direction (T.1.8.2, proved by `systems-check`).

**Electrical.** 12 V, with the shutdown circuit in `electrical/circuit.json`: two master switches, brake over travel switch and inertia switch.

The whole car is built as solids in `car-assembly/`, with real CAD for the engine, differential, wheels, dampers, master cylinders and ECU. The engine and differential models are similar units, not the exact ones in the parts list. The seat, radiator, calipers, steering rack, pedal box, battery and intake are plain shapes until their CAD is added. The one open clash is the chain guard, which needs a notch at the engine case.

The whole car is also drawn in Fusion as `car-assembly 20k` (`car-systems/assembly.py` redraws it from the data).

## Rule checks

The three Lean checkers, run on the committed files:

| | pass | fail | undetermined | needs evidence |
|---|---|---|---|---|
| `fsae-check`, frame | 60 | 0 | 0 | 77 |
| `layout-check`, layout with frame, suspension and circuit | 97 | 0 | 0 | 55 |
| `systems-check`, everything else | 117 | 0 | 1 | 134 |

"Needs evidence" means the design data does not break the rule, but only a drawing, a receipt, a test or the finished car can show that it is met.

## Before building

- **Tyre pressure (V.4.3.4, undetermined):** get Hoosier's permitted range for item 43075. The design uses 83 kPa (ESTIMATE).
- **Structural Equivalency Spreadsheet:** due 11 January 2027.
- **Measure before welding:** the real engine's mounts before its brackets and tube EMR_X, and the real seat, which clears T.1.5.1 by only 0.6 mm.
- **Weigh the car** with a driver and check the spring sag. Wheel travel (V.3.1.1) and the tilt test (IN.11) both rest on estimated masses.
- **Budget:** about USD 6 is unallocated besides the unspent contingency. Wet tyres are not in the budget.
- **Weight:** the car is 9 kg over its 230 kg target. The firewall and floor panels are about 6 kg of it.
