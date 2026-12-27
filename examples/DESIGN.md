# The car: design summary

A Formula SAE 2027 internal-combustion car for a USD 20,000 parts budget. This page is the overview; the data behind each number is in the folder named beside it. Nothing has been built: every value is a design value, and those marked ESTIMATE are not from `inputs/`.

![The whole car, drawn from the design data](car-systems/car.png)

![Side view](car-systems/car-side.png)

## Main numbers

| | value | from |
|---|---|---|
| parts cost | USD 19,993.86 of 20,000, with USD 1,816 of contingency unspent | `parts-selection/` |
| mass without driver | 240.9 kg (target 230) | `car-frame/mass.py` |
| with a 95 kg driver | 335.9 kg, 52.1% on the rear axle, CG 326 mm high | `car-frame/mass.py` |
| wheelbase, track | 1840 mm; 1280 mm front, 1240 mm rear | `car-layout/` |
| frame | 55 steel tubes, 32.6 kg, about 1150 N m/deg in torsion | `car-frame/` |
| engine | Honda CBR600RR, 599 cc, 20 mm restrictor, chain drive to a TRE MK2 Quaife ATB differential | `parts-selection/`, `car-layout/` |

## Systems

**Frame.** 25.4 mm steel tube in three walls: 2.413 mm hoops, shoulder harness bar and head restraint struts, 1.651 mm bulkhead and side impact, 1.245 mm elsewhere. The Anti Intrusion Plate is 2 mm steel, welded; the standard honeycomb attenuator is bonded to it, with a bulkhead diagonal.

**Suspension.** Double wishbones with pushrods and rockers, 56 mm of wheel travel. Roll centres 33 mm front and 63 mm rear. The dampers' 550 lb/in springs at a 0.5 motion ratio give 23 to 24 N/mm at the wheel and 2.9 Hz. All links are 5/8 x 0.049 in tube with 3/8 in rod ends in double shear; the lowest safety factor is 2.7 (buckling of the front pushrods), with loads 1.3 times the 1.4 g and 3 g bump cases (`car-systems/link_loads.py`). The track is set by the tilt test: with the tallest driver aboard the car rolls over at 61.2 degrees against the 60 required, or 60.5 if the centre of gravity is 10 mm higher than estimated (`car-frame/tilt.py`).

**Steering.** Go-kart rack behind the front axle, 28 degrees of lock at the inner wheel, 0.2 degrees of bump steer at either end of the travel.

**Brakes.** Two circuits from two 0.625 in master cylinders through a balance bar, four Wilwood GP200 calipers on 178 mm rotors. All four wheels lock at 1.4 g with 445 N on the pedal and 73% front bias. A 2000 N pedal load gives 89 MPa in the pedal and 30 MPa in the front lines.

**Fuel, intake, exhaust.** An 8 L tank between the Main Hoop and the seat back firewall. Cable throttle, 20 mm restrictor and a 3 L plenum over the cam cover. The exhaust runs low on the right to a silencer above the rear suspension, with the outlet 25 mm behind the rear axle and 500 mm high.

**Cockpit.** Kirkey 16 in seat, six-point SFI 16.1 harness, CONFOR head restraint on two struts, aluminium firewalls and a closed floor. `car-layout/sight_lines.py` samples sight lines from the driver to every fuel, oil and coolant part, and finds none past the firewalls (T.1.8.2). That is a sampling check, not a proof.

**Electrical.** 12 V, with the shutdown circuit in `electrical/circuit.json`: two master switches, brake over travel switch and inertia switch.

