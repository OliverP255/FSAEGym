# The car: design summary

A Formula SAE 2027 internal-combustion car for a USD 20,000 parts budget. This page is the overview; the data behind each number is in the folder named beside it. Nothing has been built: every value is a design value, and those marked ESTIMATE are not from `inputs/`.

![The whole car without its bodywork](car-assembly/car-cad.png)

![With its bodywork](car-assembly/car-cad-body.png)

## Main numbers

| | value | from |
|---|---|---|
| parts cost | USD 19,975.45 of 20,000, with USD 84 of contingency unspent | `parts-selection/` |
| mass without driver | 252.5 kg (target 230) | `car-frame/mass.py` |
| with a 95 kg driver | 347.5 kg, 50.5% on the rear axle, CG 326 mm high | `car-frame/mass.py` |
| wheelbase, track | 1840 mm; 1296 mm front, 1256 mm rear | `car-layout/` |
| tyres | Hoosier 18.0x6.0-10 R20 (43100R20) on 7 in wide Keizer 10 in rims | `inputs/`, `car-layout/` |
| frame | 61 steel tubes, 34.9 kg, about 1350 N m/deg in torsion | `car-frame/` |
| engine | Honda CBR600RR, 599 cc, 20 mm restrictor, chain drive to a TRE MK2 Quaife ATB differential | `parts-selection/`, `car-layout/` |

## Systems

**Frame.** 25.4 mm 4130 steel tube in three walls: 2.413 mm hoops, shoulder harness bar and head restraint struts, 1.651 mm bulkhead and its upper supports, side impact and rear lower rails, 1.245 mm elsewhere. With the whole car loaded at the grip limit or in a 3 g bump, times 1.3, the most stressed tube reaches 383 MPa of 435 before any loss at the welds (`car-suspension/frame_loads.py`). The Anti Intrusion Plate is 2 mm steel, welded; the standard honeycomb attenuator is bonded to it, with a bulkhead diagonal.

**Suspension.** Double wishbones with pushrods and rockers, 56 mm of wheel travel. Roll centres 35 mm front and 55 mm rear. The dampers' 550 lb/in springs at a 0.5 motion ratio give 23 to 24 N/mm at the wheel and 2.9 Hz. The lower wishbones are 3/4 x 0.065 in tube and the other links 5/8 x 0.049 in, with 3/8 in rod ends in double shear. The lowest safety factor is 1.7: the pushrod bends the front lower wishbone tubes (`car-suspension/`). Loads are 1.3 times the tyres' road grip and 3 g bump cases (`car-systems/link_loads.py`). The track is set by the tilt test: with the tallest driver aboard the car rolls over at about 62 degrees against the 60 required, and still passes if the centre of gravity is 10 mm higher than estimated (`car-frame/tilt.py`; IN.11.2.2 in `systems-check`).

**Corners.** Designed in detail as solids (`car-corners/`), inside 7 in wide Keizer 4-lug wheels with Wilwood calipers. Each has a one-piece hub on two tapered roller bearings, a welded 4130 upright and a flat rotor. The front hubs are aluminium; the rear hubs are steel, splined for FSAE tripod half shafts with VW Golf Mk1 stubs. Clearances are checked over full steer and wheel travel. The welds, press fits, spline and fatigue life are not yet calculated.

**Steering.** Go-kart rack behind the front axle, 28 degrees of lock at the inner wheel, 0.2 degrees of bump steer at either end of the travel.

**Brakes.** Two circuits from two 0.625 in master cylinders through a balance bar, four Wilwood GP200 calipers on 178 mm rotors. All four wheels lock at 1.53 g with 475 N on the pedal (pedal ratio 4.8) and 77% front bias. A 2000 N pedal load gives 81 MPa in the pedal and 36 MPa in the front lines.

**Fuel, intake, exhaust.** An 8 L tank between the Main Hoop and the seat back firewall. Cable throttle, 20 mm restrictor and a 3 L plenum over the cam cover. The exhaust runs low on the right to a silencer above the rear suspension, with the outlet 25 mm behind the rear axle and 500 mm high.

**Cockpit.** Kirkey 16 in seat, six-point SFI 16.1 harness, CONFOR head restraint on two struts, aluminium firewalls and a closed floor. No fuel, oil, coolant or engine part or line can be seen past the firewalls from anywhere the driver's body can be, in any direction (T.1.8.2, proved by `systems-check`).

**Electrical.** 12 V, with the shutdown circuit in `electrical/circuit.json`: two master switches, brake over travel switch and inertia switch.

The whole car is built as solids in `car-assembly/`, with real CAD for the engine, differential, wheels, calipers, dampers, master cylinders, balance bar, steering rack, steering wheel, quick release, radiator, battery, brake reservoirs, throttle body, air filter, ECU, seat, tyres, fuel pump, impact attenuator and most hose, brake and wiring fittings. Many are similar units, not the exact ones in the parts list (`car-assembly/parts.json` says which). Everything the team makes is designed as solids in `car-corners/`, `car-drivetrain/`, `car-engine/`, `car-suspension/`, `car-controls/` and `car-body/`. No part is a plain shape. The wheel bearings, cable adjusters and battery cable lugs are modelled by the team, because no CAD that loads and fits was found.

The whole car is also drawn in Fusion as `car-assembly 20k` as boxes and tubes; that drawing is older than the present frame until `car-systems/assembly.py` is run again.

## Rule checks

The three Lean checkers, run on the files in this folder:

| | pass | fail | undetermined | needs evidence |
|---|---|---|---|---|
| `fsae-check`, frame | 60 | 0 | 0 | 77 |
| `layout-check`, layout with frame, suspension and circuit | 95 | 0 | 2 | 55 |
| the same with the real parts (`--parts`) | 100 | 0 | 1 | 55 |
| `systems-check`, everything else | 117 | 0 | 1 | 134 |
| the same with the real parts (`--parts`) | 120 | 0 | 2 | 134 |

The layout boxes alone cannot decide the two cockpit openings (T.1.1, T.1.2); with the real parts both pass. Still open with the real parts:

- Hoosier's permitted tyre pressure (V.4.3.4);
- PARTS.3, which only lists the parts whose CAD is a similar unit, not the exact one in the parts list.

The chain guard (T.5.2.2.c) needs evidence: it goes all the way round the chain, but its front is cut out round a ledge of the engine model's
casing just ahead of the output sprocket. Measure the real engine there, and close the opening as far as the casing allows (gaps under 3 mm, T.5.2.5).

The lower wishbone's outer end comes within 7.5 mm of the front rim's lip, at full bump and full lock. That is with rigid parts: check it on the first
assembled corner.

"Needs evidence" means the design data does not break the rule, but only a drawing, a receipt, a test or the finished car can show that it is met.

## Before building

- **Tyre pressure (V.4.3.4, undetermined):** get Hoosier's permitted range for item 43100. The design uses 83 kPa (ESTIMATE).
- **Structural Equivalency Spreadsheet:** due 11 January 2027.
- **Measure before welding:** the real engine's mounts before its brackets and tube EMR_X, and the real seat, which clears T.1.5.1 by only 0.6 mm.
- **Weigh the car** with a driver and check the spring sag. Wheel travel (V.3.1.1) and the tilt test (IN.11) both rest on estimated masses.
- **Budget:** about USD 25 is unallocated besides the unspent contingency. Wet tyres are not in the budget.
- **Frame at the welds:** 4130 loses strength beside a weld, and the calculated stress leaves little room for that. Get the joints at the rockers, ASB_X and FSD checked, by a finer model or a test piece, before welding.
- **Hood:** it cannot be fitted as drawn, because welded braces pass through closed holes in it. It needs slits with riveted strips (`car-body/README.md`).
- **Weight:** the car is 23 kg over its 230 kg target. It gained 12 kg when the made parts were weighed from their solids: the parts list's round figures left out the mounts and brackets. The pedal sled (2.9 kg of steel) is the first place to save.
