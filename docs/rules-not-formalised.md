# FSAE 2027 rules not fully formalised in Lean

**No, the rulebook is not fully formalised.** Of its 1,398 lowest-level numbered rules, 116 are fully formalised, 131 partly, and 48 only as a declared value. The rest have no check that decides anything, or set no requirement.

This page lists the gaps. For what is checked, and how each rule is read, see [rules-covered.md](rules-covered.md). It says nothing about whether any design meets the rules.

## What the words mean

| Word | Meaning |
|---|---|
| Full | A Lean check decides the whole rule from the design files. It can pass and it can fail. |
| Partial | A Lean check decides part of the rule, or only some designs, or can only pass. |
| Declared only | The check fails if the design file admits a breach. It never passes, so the rule still needs evidence. |
| Not formalised | Nothing is decided. Some of these rules appear in the reports, always as "needs evidence". |
| No requirement | A definition, a permission, a pointer to another rule, or a matter for the officials. |

Every check trusts the design files: a declared bolt grade or material is taken as true. Every check has a Lean proof that it matches its written reading of the rule. That the reading matches the rulebook is a human judgement.

## Counts

One rule is one lowest-level number in `inputs/rules/FSAE_Rules_2027_V1.txt`, with its lettered parts.

| Section | Rules | Full | Partial | Declared only | Not formalised | No requirement |
|---|--:|--:|--:|--:|--:|--:|
| V: Vehicle requirements | 38 | 8 | 13 | 9 | 6 | 2 |
| F: Chassis and structural | 257 | 39 | 28 | 1 | 156 | 33 |
| T: Technical aspects | 195 | 44 | 53 | 18 | 61 | 19 |
| VE: Vehicle and driver equipment | 32 | 0 | 18 | 7 | 4 | 3 |
| IC: Internal combustion engine vehicles | 122 | 25 | 18 | 13 | 51 | 15 |
| **Car design sections** | **644** | **116** | **130** | **48** | **278** | **72** |

| Other section | Rules | State |
|---|--:|---|
| EV: Electric vehicles | 236 | None checked. Electric cars only |
| IN: Technical inspection | 101 | Only the tilt test (IN.11.2.2), in part; see below |
| GR: General regulations | 73 | None checked. Administration, conduct and eligibility |
| AD: Administrative regulations | 48 | None checked. Registration and officials |
| PS: Pre-competition submissions | 26 | None checked. Documents and deadlines |
| S: Static events | 94 | None checked. Presentation, cost and design judging |
| D: Dynamic events | 176 | None checked. Driving events and scoring |
| **Total** | **754** | |

The other sections were not sorted into rules with and without a requirement.

## 1. Partly formalised

| Rule | Subject | What is checked | What is missing |
|---|---|---|---|
| V.1.3.1 | Vehicle Track | calculated 60° tilt from the listed masses | tyre deflection, tyre width and link lift; a result between the two tilt models is undetermined; masses need weighing |
| V.1.4.1 | Ground Clearance | rigid body moving within the wheel travel stays off the ground | passes only, never fails; tyre and frame flex not modelled |
| V.1.4.2 | Ground Clearance | 90 mm limit, and the 75 mm "should" | a: opening for measuring the ride height |
| V.3.1.1 | Suspension | 50 mm of travel, with the static sag calculated | that the dampers and springs work as declared |
| V.3.1.5 | Suspension | double shear or captured, for the listed links | joints not listed as link ends, such as damper eyes |
| V.3.2.4 | Steering | a: front tyres clear the car between the steering stops | a passes only, never fails; that the stops exist and prevent linkage lock up is not checked |
| V.3.2.5 | Steering | the declared free play is under 7° | the free play is not worked out from the joints, so it needs measuring |
| V.3.2.9 | Steering | as V.3.1.5, for the listed steering links | joints not listed |
| V.3.2.10 | Steering | passes when there is no rear wheel steering | a, b: the stops, 6° limit and inspection access of a car that has it |
| V.4.2.1 | Wheel Attachment | passes with two or more nuts a wheel | a single nut's retaining device |
| V.4.2.2 | Wheel Attachment | passes with no custom lug bolts | proof for modified or custom ones |
| V.4.2.3 | Wheel Attachment | passes with steel nuts | hard anodizing and condition of aluminum nuts |
| V.4.3.2 | Tires | passes with no wet set; fails under 2.4 mm tread | how a wet set's grooves were made |
| F.3.5.3 | Aluminum Tubing | a: 2.0 mm minimum wall for aluminum | a: 3.0 mm if welded; b to e: material values, heat treatment |
| F.5.1.1 | Primary Structure | the file format accepts only steel or aluminum tube | composite structure |
| F.5.2.3 | Bent Tubes or Multiple Tubes | passes when every tube is straight | a, b, c: the support tube of a bent tube |
| F.5.3.1 | Holes and Openings in Regulated Tubing | passes when no hole of 4 mm or more is listed | that listed holes are in the SES |
| F.5.4.1 | Fasteners in Primary Structure | passes when the Primary Structure has no bolted joint | removable bolts and nuts when it has one |
| F.5.6.4 | Roll Hoops | a, b, c for the 95th percentile template | the team's own drivers; hoops that are not in a front view plane are undetermined |
| F.5.9.4 | Main Hoop Braces | within 160 mm of the top | "should be as near as possible" |
| F.5.9.5 | Main Hoop Braces | 30° angle where the brace meets a straight part of the hoop | a brace that meets the hoop on a bend |
| F.5.10.1 | Head Restraint Protection | a, b, and the bend radius of c | c: smooth bends without crimping (F.5.2.2) |
| F.5.11.2 | External Items | passes when no External Item is on the Main Hoop or its braces | a, b: the mounts when there is one |
| F.5.11.5 | External Items | passes when no External Item is on the Main Hoop or its braces | the offset when there is one |
| F.6.2.3 | Front Bulkhead Support | three members a side, a, c, d | b: the extra bracing when the upper member is over 100 mm above the Side Impact Structure |
| F.6.3.4 | Front Hoop Bracing | within 50 mm of the top | "as near as possible" |
| F.6.3.5 | Front Hoop Bracing | passes when the hoop leans less than 10° | the extra rearward braces when it leans more |
| F.6.3.6 | Front Hoop Bracing | braces are straight | "should not point at the driver" |
| F.6.5.2 | Shoulder Harness Mounting | passes when the bar is straight | a, b: a bent bar's bends and bracing |
| F.8.2.1 | Anti Intrusion Plate - AIP | a, b: steel and aluminum plate thickness | c: composite plate |
| F.8.2.2 | Anti Intrusion Plate - AIP | a: outline of a welded plate | b: outline of a bolted, bonded or laminated plate |
| F.8.2.3 | Anti Intrusion Plate - AIP | a: weld length and spacing | b, c, d: bolting, bonding, laminating |
| F.8.4.3 | Impact Attenuator - IA | a: that the diagonal is there | a: its size and 30 kN attachments; b: testing instead; never fails |
| F.8.5.2 | Impact Attenuator Attachment | a standard attenuator must be bonded | a custom attenuator's attachment |
| F.8.5.3 | Impact Attenuator Attachment | b: bond strength of a standard attenuator | a, d; c for foam; b for a custom one; the adhesive's strength is a declared value |
| F.8.5.6 | Impact Attenuator Attachment | a: 175 mm height limit | b: Custom Impact Attenuator area |
| F.8.6.1 | Front Impact Objects | no drawn part but the attenuator and bodywork is ahead of the plate | fastener heads, frame tubes, nut direction |
| F.8.6.3 | Front Impact Objects | a, c, and b for round straight tubes | b: bent or square tubes are undetermined |
| F.8.7.1 | Front Impact Verification | passes when only light bodywork is ahead of the plate | the force calculation when something else is |
| F.9.1.1 | Location | the low part of the fuel system is in the side impact bay | other places in the Primary Structure are undetermined; b only when no tank reaches above the side impact tubes |
| F.9.2 | Fuel System (IC only) | tank position behind the side impact tubes and ahead of the Main Hoop | the shield's strength; other layouts are undetermined |
| T.1.1.1 | Cockpit Opening | the whole T.1.1 template test, as one check | passes only, never fails; no path tilted or moved sideways |
| T.1.1.2 | Cockpit Opening | part of the T.1.1 check | as T.1.1.1 |
| T.1.1.3 | Cockpit Opening | part of the T.1.1 check: one fore and aft position is tried at a time | as T.1.1.1 |
| T.1.1.4 | Cockpit Opening | part of the T.1.1 check | as T.1.1.1; cables and wires count only if drawn |
| T.1.2.1 | Internal Cross Section | the whole T.1.2 template test, as one check | passes only, never fails |
| T.1.2.2 | Internal Cross Section | part of the T.1.2 check | as T.1.2.1 |
| T.1.2.3 | Internal Cross Section | part of the T.1.2 check | as T.1.2.1; cables and wires count only if drawn |
| T.1.5.1 | Driver’s Seat | a: seat above the lowest tube, for straight tubes | b: a side impact size tube under the seat; never fails |
| T.1.6.3 | Thermal Protection | b: 25 mm air gaps to the seat, firewall and floor | c: radiation shields; the 8 mm insulation option; other surfaces the driver can touch |
| T.1.7.3 | Floor Closeout | solid steel or aluminum floor | composite and other materials are undetermined |
| T.1.7.4 | Floor Closeout | gaps between the panels' boxes | the gap along the panels' real edges |
| T.1.8.1 | Firewall | a: engine, fuel and coolant are behind the firewall | separation of the Driver Harness; lithium batteries; b (EV) |
| T.1.8.2 | Firewall | straight sight lines from the driver to each listed part | openings in panels; the driver's widths are assumed |
| T.1.8.4 | Firewall | passes with a lead acid battery | a, b with lithium batteries or an EV |
| T.1.8.6 | Firewall | a: bottom edges; d: a grommet at each drawn line | a: other edges and joints; b, c only as declared; e |
| T.2.3.2 | Harness Requirements | passes when declared tilt lock | never fails |
| T.2.4.1 | Belt, Strap and Harness Installation - General | anchors on a Primary Structure tube | anchors on a tab beyond the tube; never fails |
| T.2.4.3 | Belt, Strap and Harness Installation - General | a: calculated bracket strength; b: thickness | c: abrasion; d: alignment; a: weld and tube wall |
| T.2.4.4 | Belt, Strap and Harness Installation - General | a, b, and c for double shear | c: welds of a single shear tab |
| T.2.4.5 | Belt, Strap and Harness Installation - General | passes when no eyebolt is used | a to e when one is |
| T.2.4.6 | Belt, Strap and Harness Installation - General | passes when no eyebolt is used | a, b, c when one is |
| T.2.6.3 | Shoulder Harness | a: wrapped round the bar; b: bolted through an insert | c: tab gussets or eye loading; d (monocoque); never fails |
| T.2.7.1 | Anti-Submarine Belt Mounting | passes with a 6 or 7 point harness | the mounting of a 5 point harness |
| T.2.7.2 | Anti-Submarine Belt Mounting | a: 20° side view angle | a: "should be" 100 mm apart; b: the other mounting option |
| T.2.7.4 | Anti-Submarine Belt Mounting | a, b, and c including the tube's ends | c: that the belt cannot touch the ground |
| T.2.8.1 | Head Restraint | passes when a Head Restraint is drawn | never fails |
| T.2.8.3 | Head Restraint | padding is inside the rollover envelope | the mounting; being held by Head Restraint Protection; never fails |
| T.2.8.4 | Head Restraint | 25 mm to every drawn box | lines and items that are not drawn |
| T.2.8.5 | Head Restraint | calculated load on the struts | the backing plate, fasteners and welds |
| T.2.8.6 | Head Restraint | a, b for the 95th percentile template | "for all drivers" |
| T.2.8.7 | Head Restraint | a, b, c, and d by height | d: area with adjustment instead; e: cover and inspection hole |
| T.2.9 | Driver Accommodation | material and 12 mm thickness | where a helmet could touch |
| T.3.1.2 | Brake System | a, b, and c by calculation | c: declared friction and force; proved by the brake test |
| T.3.1.3 | Brake System | two circuits, each braking two wheels | that no single failure reaches both |
| T.3.1.4 | Brake System | a separate reservoir for each circuit | an OEM style shared reservoir |
| T.3.2.2 | Brake Pedal, Pedal Box and Mounting | calculated pedal stress and line pressure at 2000 N | pivot, balance bar, pedal box, mounting, adjustment |
| T.3.4.2 | Brake Light | a, b, c | c: "approximately" has no number, so an off-centre light is undetermined |
| T.5.2.2 | Drivetrain Shields and Guards | a, b; c and d from the drawn boxes | c, d: the shield's real shape; lines that are not drawn |
| T.5.2.7 | Drivetrain Shields and Guards | a, b, c | d: stays aligned under all conditions |
| T.5.2.10 | Drivetrain Shields and Guards | c: 12 mm openings | a: coverage; b: resists finger forces |
| T.5.6.1 | Catch Cans | coolant and engine oil catch cans, not overlapping | a can for every other powertrain vent |
| T.5.6.2 | Catch Cans | b; a for steel, aluminum or titanium; c for brackets, ties and tape | a: other materials |
| T.7.1.4 | Aerodynamic Devices | passes with no Aerodynamic Device | edge radii when there is one |
| T.7.1.5 | Aerodynamic Devices | passes with no Aerodynamic Device | sharp edges when there is one |
| T.7.2.4 | Bodywork | declared nose radius of 38 mm | that it extends 45° along all edges |
| T.7.4 | Bodywork And Aerodynamic Devices | bodywork and devices against V.1.1 and V.1.4.1 | the V.1.4.1 part never fails |
| T.9.2.1 | Low Voltage Batteries | battery below the Shoulder Belt Mount | its mounting in the chassis structure |
| T.9.2.4 | Low Voltage Batteries | passes when no wet cell is in the driver compartment | the container when there is one |
| T.9.2.5 | Low Voltage Batteries | passes with a lead acid battery | a, b for lithium batteries |
| T.9.2.6 | Low Voltage Batteries | passes with a lead acid battery | markings and datasheet for other chemistries |
| T.9.3.1 | Master Switches | a, c | b: "in proximity" has no number; d: easy to operate from outside |
| T.9.3.2 | Master Switches | a, c | b, d, e only as declared; f (EV) |
| T.9.4.1 | Inertia Switch | the IC "should" | the EV "must" |
| VE.1.1.1 | Vehicle Number | a to g | h: not obscured, only as declared |
| VE.1.2 | Vehicle Identification | b: 50 mm high on both sides | a: recognized name; c: contrast, only as declared |
| VE.1.3 | Vehicle Identification | logo places | "prominent location" |
| VE.1.4 | Vehicle Identification | sticker area | clear, and on the nose centreline |
| VE.2.1.1 | Jacking Point | passes when a Jacking Point is drawn | never fails |
| VE.2.1.2 | Jacking Point | c, d, e, h, i; f and g pass only | a: supports the car, fits the Quick Jacks; b: visible from 1 m |
| VE.2.3.1 | Fire Extinguisher | two extinguishers and where they are | an on board fire system instead |
| VE.2.3.3 | Fire Extinguisher | a, b, and the named ratings of d | c: gauge, only as declared; larger ratings |
| VE.2.5.1 | Camera Mounts | passes with no camera mount | a camera mount's safety |
| VE.2.5.2 | Camera Mounts | passes with no camera mount | approval at inspection |
| VE.2.5.4 | Camera Mounts | passes with no camera mount | two securing points |
| VE.2.5.5 | Camera Mounts | passes with no camera mount | tether length |
| VE.3.2.2 | Helmet | the standards named | a newer FIA issue is undetermined; never fails |
| VE.3.3.1 | Driver Gear | pieces, layers and standard | covers neck to ankles and wrists; labels |
| VE.3.3.3 | Driver Gear | passes for a material named in VE.3.1.2 | covers head, hair and neck; never fails |
| VE.3.3.4 | Driver Gear | passes for a material named in VE.3.1.2 | covers the bare skin; never fails |
| VE.3.3.5 | Driver Gear | passes for a standard named | labels; never fails |
| VE.3.3.7 | Driver Gear | b: passes for SFI 3.3 | a: the driver can release them and get out; b never fails |
| IC.2.2.2 | Intake System Location | passes when the whole intake is 350 mm or more above the ground | the shield when it is lower |
| IC.2.4.1 | Intake System Restrictor | exactly one restrictor is declared | that it is circular and all air passes through it |
| IC.2.5.1 | Turbochargers & Superchargers | passes for a naturally aspirated engine | a to d for a boosted one |
| IC.2.5.2 | Turbochargers & Superchargers | passes for a naturally aspirated engine | valve and intercooler positions for a boosted one |
| IC.2.5.4 | Turbochargers & Superchargers | passes for a naturally aspirated engine | the 2825 mm² limit for a boosted one |
| IC.2.6 | Air Intake System | passes when no vent goes to the intake | where the vent joins, when one does |
| IC.3.3.1 | Throttle Actuation – Mechanical | c: 50 mm from the exhaust | a: smooth; b: cannot bind; c: out of the exhaust stream; d: foot protection |
| IC.5.2.2 | Fuel System | through IC.1.2, F.9.1.1, F.9.1.2 and F.9.2 | as F.9.1.1 and F.9.2 |
| IC.5.2.3 | Fuel System | through T.1.8.1 and T.1.8.2 | as T.1.8.1 and T.1.8.2 |
| IC.5.3.2 | Fuel Tank | passes with a rigid tank | a: a flexible tank's container |
| IC.5.4.3 | Fuel Filler Neck & Sight Tube | a, c | b: 6 mm inside diameter |
| IC.5.4.5 | Fuel Filler Neck & Sight Tube | 12 to 25 mm below the top | the line on the built car |
| IC.5.6.2 | Venting Systems | a check valve is declared on each vent line | that it holds when the tank is inverted |
| IC.5.6.3 | Venting Systems | passes when a vent ends outboard of the bodywork | any other exit is undetermined; never fails |
| IC.7.1.1 | Exhaust Protection | 25 mm air gaps to fuel, oil, brake, battery and composite parts | radiation shields; the insulation option |
| IC.7.2.3 | Exhaust Outlet | passes when all of the exhaust is behind the Main Hoop | the shield when it is not |
| IC.7.3.2 | Variable Exhaust | passes with no adjustable device | that tools are needed, when there is one |
| IC.9.3.1 | Primary Master Switch | through T.9.3.1 and T.9.3.2 | as T.9.3.1 and T.9.3.2 |

The opening text of V.1 (open wheeled, open cockpit, formula style body) is also only partly checked: the file format needs four wheels, and nothing checks the cockpit or body style.

## 2. Declared only

| Rule | Subject | Requirement |
|---|---|---|
| V.3.1.3 | Suspension | suspension mounting points visible |
| V.3.2.1 | Steering | Steering Wheel mechanically connected to the front wheels |
| V.3.2.2 | Steering | no electrically operated front steering |
| V.3.2.3 | Steering | rigid steering linkage |
| V.3.2.7 | Steering | steering joints mechanical and visible |
| V.3.3.2 | Steering Wheel | quick disconnect fitted |
| V.3.3.3 | Steering Wheel | quick disconnect usable with gloves |
| V.3.3.4 | Steering Wheel | Steering Wheel rim continuous, no concave sections |
| V.4.3.5 | Tires | tyres not cut, warmed or treated |
| F.5.3.3 | Holes and Openings in Regulated Tubing | open tube ends capped |
| T.1.3.4 | Driver Protection | suspension and steering covers removable |
| T.1.4.1 | Vehicle Controls | accelerator pedal returns to 0% and has a positive stop |
| T.1.4.2 | Vehicle Controls | throttle mechanism covered |
| T.1.8.3 | Firewall | firewall rigid, non permeable, nonflammable (tight mounting: no check) |
| T.2.2.2 | Harness Specification | harness labels |
| T.2.2.6 | Harness Specification | harness hardware not modified |
| T.2.5.2 | Lap Belt Mounting | lap belts reach the driver without touching anything |
| T.2.5.3 | Lap Belt Mounting | seat belt holes rolled or grommeted |
| T.2.5.7 | Lap Belt Mounting | lap belts pivot freely |
| T.2.7.3 | Anti-Submarine Belt Mounting | anti-submarine belts reach the driver without touching anything |
| T.2.8.2 | Head Restraint | Head Restraint near vertical |
| T.3.1.6 | Brake System | no "Brake by Wire" |
| T.5.4.1 | Coolant Fluid | plain water coolant |
| T.5.5.1 | System Sealing | cooling and lubrication sealed |
| T.8.3.1 | Positive Locking Mechanisms | locking devices visible |
| T.8.4 | Fasteners | jam nuts on adjustable rod ends |
| T.9.2.3 | Low Voltage Batteries | battery hot terminal insulated |
| T.9.4.2 | Inertia Switch | Inertia Switch resettable, rigidly attached, removable |
| VE.1.1.2 | Vehicle Number | nothing extra beside the vehicle number |
| VE.2.2 | Vehicle Equipment | push bar removable, usable by two people, can stop the car |
| VE.2.3.2 | Fire Extinguisher | no hand held extinguisher on the vehicle |
| VE.2.5.3 | Camera Mounts | no helmet camera |
| VE.3.1.3 | General | no synthetic undergarments |
| VE.3.2.1 | Helmet | closed face helmet with integrated visor |
| VE.3.3.6 | Driver Gear | gloves not all leather |
| IC.2.4.5 | Intake System Restrictor | restrictor not movable or flexible |
| IC.3.3.3 | Throttle Actuation – Mechanical | throttle closes after any failure |
| IC.5.2.1 | Fuel System | a: tank fills without being moved (b: air cavities, c: spillage: no check) |
| IC.5.3.1 | Fuel Tank | b: tank carries no structural load (a: secure mounting: no check) |
| IC.5.3.4 | Fuel Tank | tank capacity not variable |
| IC.5.4.4 | Fuel Filler Neck & Sight Tube | c: beads on a clear filler neck (a: fuel compatibility, b: heat: no check) |
| IC.5.4.6 | Fuel Filler Neck & Sight Tube | sight tube and level line visible |
| IC.5.4.7 | Fuel Filler Neck & Sight Tube | gas can can reach the filler |
| IC.7.2.4 | Exhaust Outlet | no exhaust wrap |
| IC.7.4 | Exhaust And Noise Control | no breather or vacuum device on the exhaust |
| IC.8.1 | Electrical | onboard starter |
| IC.9.1.3 | Shutdown Circuit | electrical symbol beside the two switches |
| IC.9.4.2 | Cockpit Main Switch | c: Cockpit Main Switch unobstructed (a: reach, b: "adjacent": no check) |

## 3. Car rules not formalised

"Could be a Lean check" means geometry or a declared value could decide at least part of it. Most of these need new fields in the design files.

| Reason | Rules |
|---|--:|
| Could be a Lean check | 48 |
| Needs inspection, a test or judgement | 32 |
| Paperwork, or a calculation in the SES | 17 |
| Conduct at the event | 3 |
| Does not apply to a steel tube, combustion car | 6 |

| Rule | Requirement | Reason |
|---|---|---|
| V.1.4.3 | no skirts or other parts touching the ground | Needs inspection, a test or judgement |
| V.2.1.1 | fits drivers from 5th percentile female to 95th percentile male | Could be a Lean check |
| V.2.1.2 | driver's head and hands clear of the ground in any rollover attitude | Could be a Lean check |
| V.2.2 | visibility, 100° field of vision to each side | Could be a Lean check |
| V.3.2.6 | steering rack attached to the Chassis | Could be a Lean check |
| V.4.3.3 | tyre sets not changed after inspection | Conduct at the event |
| F.2.2.1 | submit the SES | Paperwork, or a calculation in the SES |
| F.2.2.2 | resolve the SES reviewer's comments | Paperwork, or a calculation in the SES |
| F.2.3.2 | equivalency calculations relative to steel tubing | Paperwork, or a calculation in the SES |
| F.2.5 | built as the SES describes | Paperwork, or a calculation in the SES |
| F.3.4.2 | steel properties used in the SES | Paperwork, or a calculation in the SES |
| F.3.4.3 | welded tube reinforcements and inserts | Could be a Lean check |
| F.3.4.4 | structural welds not ground or reshaped | Needs inspection, a test or judgement |
| F.3.5.2 | SES contents for aluminum tubing, with equivalency | Paperwork, or a calculation in the SES |
| F.5.1.2 | chassis that combine tube, monocoque or composite | Does not apply to a steel tube, combustion car |
| F.5.2.2 | smooth bends, no crimping | Needs inspection, a test or judgement |
| F.5.2.4 | mitred ends when several tubes replace a bend | Could be a Lean check |
| F.5.5.1 | adhesive right for both materials | Paperwork, or a calculation in the SES |
| F.5.5.2 | bonding documented in the SES | Paperwork, or a calculation in the SES |
| F.5.6.6 | where the Driver Template sits (the checks take its position from the file) | Could be a Lean check |
| F.5.7.2 | triangulation of a Front Hoop made of several pieces | Could be a Lean check |
| F.5.7.7 | 4 mm inspection hole in a Front Hoop that is not steel | Could be a Lean check |
| F.5.9.7 | Main Hoop Braces securely integrated, carry all loads | Needs inspection, a test or judgement |
| F.5.10.2 | Head Restraint not attached to its protection member | Could be a Lean check |
| F.5.11.4 | no engine or suspension mounts on the upper hoop or brace spans | Could be a Lean check |
| F.5.11.6 | External Items should not point at the driver | Could be a Lean check |
| F.5.12.1 | mechanically attached bracing: bolts, fit, edge distance | Could be a Lean check |
| F.5.12.2 | double lug or sleeved butt joints only | Could be a Lean check |
| F.5.12.3 | double lug size | Could be a Lean check |
| F.5.12.4 | double lug cap thickness | Could be a Lean check |
| F.5.12.5 | double lug bolt size | Could be a Lean check |
| F.5.12.6 | sleeve length, fit and wall | Could be a Lean check |
| F.5.12.7 | sleeved joint bolt size | Could be a Lean check |
| F.5.13.1 | braces not welded: 8 mm Critical Fasteners | Could be a Lean check |
| F.5.13.2 | mounting plates on bracing at least 2.0 mm steel | Could be a Lean check |
| F.5.14 | protection of a steering rack outside the Primary Structure | Could be a Lean check |
| F.5.15 | tube or sheet beside the driver's neck | Could be a Lean check |
| F.5.16 | component protection structure | Could be a Lean check |
| F.6.2.2 | Front Bulkhead securely integrated | Needs inspection, a test or judgement |
| F.6.4.2 | triangulation of side impact members made of several pieces | Could be a Lean check |
| F.6.5.3 | shoulder harness bar loaded only by the harness | Could be a Lean check |
| F.6.6.3 | brace tubes mitred to the lower support tubes | Could be a Lean check |
| F.8.1.1 | an attenuator and Anti Intrusion Plate must be there (other checks use them, none requires them) | Could be a Lean check |
| F.8.1.2 | attachment load paths for off-axis impacts | Needs inspection, a test or judgement |
| F.8.3.1 | composite plate withstands 120 kN | Does not apply to a steel tube, combustion car |
| F.8.3.2 | composite plate testing | Does not apply to a steel tube, combustion car |
| F.8.4.1 | approved Standard Impact Attenuator, or a tested custom one | Paperwork, or a calculation in the SES |
| F.8.4.2 | Custom Impact Attenuator dimensions | Could be a Lean check |
| F.8.5.1 | attenuator attachment documented in the SES | Paperwork, or a calculation in the SES |
| F.8.5.4 | welded attenuator: weld length and spacing | Could be a Lean check |
| F.8.5.5 | bolted attenuator: number, spacing and strength of bolts | Could be a Lean check |
| F.8.6.2 | front wing and bodywork mounts at the front bulkhead | Could be a Lean check |
| F.8.7.3 | prove the force by test or calculation | Paperwork, or a calculation in the SES |
| F.8.7.4 | test method | Paperwork, or a calculation in the SES |
| F.8.7.5 | calculation method | Could be a Lean check |
| F.8.8.1 | Impact Attenuator Data report in the SES | Paperwork, or a calculation in the SES |
| F.8.8.2 | 20 g average, 40 g peak, 7350 J | Needs inspection, a test or judgement |
| F.8.8.3 | SES contents with a Standard Impact Attenuator | Paperwork, or a calculation in the SES |
| F.8.8.4 | report contents with a custom one | Paperwork, or a calculation in the SES |
| F.8.8.5 | test valid for one Competition Year | Paperwork, or a calculation in the SES |
| F.8.8.6 | test setup | Needs inspection, a test or judgement |
| F.8.8.7 | test conduct | Needs inspection, a test or judgement |
| F.8.8.8 | test analysis | Paperwork, or a calculation in the SES |
| T.1.3.1 | driver's hips inside the Major Structure | Could be a Lean check |
| T.1.3.2 | feet and legs inside the structural tubing | Could be a Lean check |
| T.1.3.3 | shields over moving suspension and steering parts | Could be a Lean check |
| T.1.4.3 | controls worked with the whole driver inside the Side Impact Structure | Could be a Lean check |
| T.1.6.1 | driver cannot touch surfaces above 60 °C | Needs inspection, a test or judgement |
| T.1.7.1 | floor keeps track debris out | Needs inspection, a test or judgement |
| T.1.8.5 | (EV) battery container not part of the firewall | Does not apply to a steel tube, combustion car |
| T.2.2.4 | harness like new | Needs inspection, a test or judgement |
| T.2.2.5 | harness fitted to the maker's instructions | Needs inspection, a test or judgement |
| T.2.4.2 | belt guide material | Could be a Lean check |
| T.2.4.7 | firewall between the harness and the listed systems | Could be a Lean check |
| T.2.5.1 | lap belt below the hip bones | Needs inspection, a test or judgement |
| T.3.1.8 | brakes shielded from drivetrain failure and collisions | Could be a Lean check |
| T.3.2.3 | failure of unloaded parts does not affect the brakes | Needs inspection, a test or judgement |
| T.3.2.4 | (EV) regeneration on the brake pedal | Does not apply to a steel tube, combustion car |
| T.3.3.1 | BOTS fitted so that over travel works it | Could be a Lean check |
| T.3.4.1 | Brake Light clearly visible | Needs inspection, a test or judgement |
| T.5.2.1 | scatter shields on exposed drivetrain parts | Could be a Lean check |
| T.5.2.8 | belt drive shields | Could be a Lean check |
| T.5.5.2 | no leaks at 45° | Needs inspection, a test or judgement |
| T.5.5.3 | leaks do not collect or reach the driver | Needs inspection, a test or judgement |
| T.5.5.5 | no absorbent material or open collection devices | Needs inspection, a test or judgement |
| T.7.1.2 | no powered ground effect | Needs inspection, a test or judgement |
| T.7.1.3 | Aerodynamic Devices rigid | Needs inspection, a test or judgement |
| T.7.2.3 | no bodywork openings into the cockpit | Could be a Lean check |
| T.8.3.3 | lock nuts as new, spares at inspection | Needs inspection, a test or judgement |
| VE.1.5.1 | working, mounted transponder | Needs inspection, a test or judgement |
| VE.2.4 | (EV) insulating gloves and multimeter with the car | Does not apply to a steel tube, combustion car |
| VE.3.1.1 | driver equipment in good condition | Needs inspection, a test or judgement |
| VE.3.3.2 | fire retardant underwear ("should") | Needs inspection, a test or judgement |
| IC.1.1.1 | four stroke piston engine, 710 cc or less | Could be a Lean check |
| IC.1.1.2 | no hybrid powertrain | Could be a Lean check |
| IC.2.4.4 | restrictor can be measured | Needs inspection, a test or judgement |
| IC.5.1.1 | run on the fuel provided | Conduct at the event |
| IC.5.1.3 | nothing but the fuel and air in the engine | Conduct at the event |
| IC.5.3.5 | tank can be emptied | Needs inspection, a test or judgement |
| IC.5.4.8 | fuel cap withstands a rollover | Needs inspection, a test or judgement |
| IC.5.6.1 | vents do not spill in cornering | Needs inspection, a test or judgement |
| IC.5.7.1 | fuel lines securely attached | Could be a Lean check |
| IC.5.7.2 | fuel lines shielded from rotating parts and collision | Could be a Lean check |
| IC.7.2.1 | exhaust fumes kept from the driver | Needs inspection, a test or judgement |
| IC.7.5.1 | below the permitted sound level | Needs inspection, a test or judgement |
| IC.9.1.2 | Shutdown Circuit can be demonstrated | Needs inspection, a test or judgement |

## 4. Whole parts not formalised

These are counted under "Not formalised" above.

| Part | Subject | Rules | When it applies |
|---|---|--:|---|
| F.4 | Composite and other materials: test panels and data | 17 | Not on a steel tube car; the file format describes only steel and aluminum tube |
| F.7 | Monocoque chassis | 36 | Not on a tube frame car; the file format has no laminates |
| F.10 | Tractive battery container | 29 | Electric cars only |
| F.11 | Tractive system location and protection | 17 | Electric cars only |
| T.4 | Electronic throttle components (pedal and throttle sensors) | 18 | Only with an electronic throttle or an electric powertrain |
| T.5.3 | Motor protection | 3 | Electric cars only |
| T.5.4.2, T.5.4.3 | Coolant for electric motors, accumulators and high voltage electronics | 2 | Electric cars only |
| T.6 | Compressed gas and high pressure hydraulics | 12 | Only on a car that has them; nothing asks whether it does |
| IC.4 | Electronic throttle control | 32 | Only with an electronic throttle. The place of the BSPD in the shutdown circuit is checked under IC.9 |
| IC.6.2 | High pressure and direct injection | 6 | Only at 10 bar or more |

## 5. Electric vehicle section (EV)

No rule in this section is formalised.

| Part | Subject | Rules |
|---|---|--:|
| EV.1 | Definitions | 7 |
| EV.2 | Documentation | 4 |
| EV.3 | Electrical limitations | 19 |
| EV.4 | Components | 25 |
| EV.5 | Energy storage | 34 |
| EV.6 | Status indicators | 17 |
| EV.7 | Electrical system | 34 |
| EV.8 | Shutdown system | 52 |
| EV.9 | Charger requirements | 13 |
| EV.10 | Vehicle operations | 11 |
| EV.11 | Event site activities | 4 |
| EV.12 | Work practices | 14 |
| EV.13 | Red car condition | 2 |

## 6. Inspection tests that bear on the car

The rest of IN is procedure.

| Rule | Test | State |
|---|---|---|
| IN.6.2 | Aerodynamic Device stiffness | Not formalised |
| IN.7 | Driver Template | Through F.5.6.4, with its limits |
| IN.8 | Cockpit templates | Through T.1.1 and T.1.2, with their limits |
| IN.9.1 | Driver clearance | Not formalised; F.5.6.4 uses the template, not the drivers |
| IN.9.2 | Driver egress time | Not formalised |
| IN.11.2.1 | No fluid leaks when tilted | Not formalised |
| IN.11.2.2 | No roll at 60° | Partial, as V.1.3.1 |
| IN.12 | Noise and switches | Not formalised |
| IN.14 | Brake test | Not formalised; T.3.1.2 has a calculation |

## 7. Rules not listed above

Fully formalised: V.1.1, V.1.2, V.1.3.2, V.3.1.4, V.3.2.8, V.3.3.1, V.4.1, V.4.3.4, F.3.2.1, F.3.4.1, F.3.5.1, F.5.2.1, F.5.4.2, F.5.4.3, F.5.6.1, F.5.6.2, F.5.6.3, F.5.6.5, F.5.7.1, F.5.7.3, F.5.7.4, F.5.7.5, F.5.7.6, F.5.7.8, F.5.8.1, F.5.8.2, F.5.8.3, F.5.8.4, F.5.9.1, F.5.9.2, F.5.9.3, F.5.9.6, F.6.1, F.6.2.1, F.6.3.1, F.6.3.2, F.6.3.3, F.6.4.1, F.6.4.3, F.6.4.4, F.6.4.5, F.6.4.6, F.6.5.1, F.6.6.1, F.6.6.2, F.8.5.7, F.9.1.2, T.1.4.4, T.1.7.2, T.2.2.1, T.2.2.3, T.2.3.1, T.2.3.3, T.2.5.4, T.2.5.5, T.2.5.6, T.2.5.8, T.2.6.1, T.2.6.2, T.2.6.4, T.2.7.5, T.3.1.1, T.3.1.7, T.3.1.9, T.3.1.10, T.3.2.1, T.3.3.2, T.3.3.3, T.3.3.4, T.3.3.5, T.3.4.3, T.3.4.4, T.5.2.5, T.5.2.9, T.5.5.4, T.5.6.3, T.5.6.4, T.5.6.5, T.7.5, T.7.6.1, T.7.6.2, T.7.6.3, T.7.7.1, T.7.7.2, T.8.2.1, T.8.2.2, T.8.2.3, T.8.2.4, T.8.2.5, T.9.2.2, T.9.4.3, IC.1.2, IC.2.2.1, IC.2.3.1, IC.2.3.2, IC.2.3.3, IC.2.4.2, IC.2.4.3, IC.2.4.6, IC.2.5.3, IC.3.1.1, IC.3.3.2, IC.5.4.1, IC.5.4.2, IC.5.7.3, IC.5.7.4, IC.5.7.5, IC.6.1.1, IC.6.1.2, IC.7.2.2, IC.8.3.1, IC.9.1.1, IC.9.2.1, IC.9.2.2, IC.9.3.2, IC.9.4.1.

No requirement: V.3.1.2, V.4.3.1, F.1.1, F.1.2, F.1.3, F.1.4, F.1.5, F.1.6, F.1.7, F.1.8, F.1.9, F.1.10, F.1.11, F.1.12, F.1.13, F.1.14, F.1.15, F.1.16, F.1.17, F.1.18, F.2.1.1, F.2.1.2, F.2.3.1, F.2.3.3, F.2.4, F.3.1, F.3.3.1, F.3.3.2, F.5.3.2, F.5.5.3, F.5.11.1, F.5.11.3, F.6.2.4, F.6.2.5, F.8.7.2, T.1.6.2, T.2.1, T.3.1.5, T.5.1, T.5.2.3, T.5.2.4, T.5.2.6, T.7.1.1, T.7.2.1, T.7.2.2, T.7.3.1, T.7.3.2, T.7.3.3, T.8.1, T.8.2.6, T.8.3.2, T.9.1.1, T.9.1.2, T.9.1.3, VE.1.5.2, VE.3.1.2, VE.3.1.4, IC.1.1.3, IC.1.1.4, IC.2.1, IC.3.2, IC.5.1.2, IC.5.3.3, IC.5.5.1, IC.5.5.2, IC.5.5.3, IC.7.3.1, IC.7.3.3, IC.7.5.2, IC.8.2, IC.8.3.2, IC.9.4.3.

## How this was made

Each rule in V, F, T, VE and IC was compared by hand with the Lean checks at commit `8a636ca`. A script confirmed that every numbered rule in those sections is placed exactly once, that no rule with a check that decides something is listed as not formalised, and that every rule listed as full has such a check. The choice between full and partial is a judgement. This file is not generated, so it needs updating when checks are added.
