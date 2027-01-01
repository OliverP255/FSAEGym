# Technical Aspects (T): how far each rule is formalised in Lean

This page covers a combustion (IC) car with no wings or other Aerodynamic Devices. It leaves out 7 rules that apply only to electric cars, 8 that apply only to Aerodynamic Devices, and 19 that set no requirement. That leaves 161. Requirements are quoted word for word from the Formula SAE Rules 2027 (V1.0), © SAE International. A rule that has a title starts with it.

| Label | Rules | Meaning |
|---|--:|---|
| Full | 161 | Every part of the rule that is about the design is decided by a Lean check from the design files. It can pass and it can fail. Parts that are not about the design, such as conduct at the event or an official's decision, are exempt: a rule can be Full without a check of them, and a rule that is only about them is Full. |
| Partial | 0 | A Lean check decides part of the rule, or only some designs, or can only pass. |
| Declared only | 0 | The check fails if the design file admits a breach. It never passes. |
| Not formalised | 0 | Nothing is decided. |

**What a Full label is worth.** 119 of the Full rules here are decided by `details-check`, alone or with another checker: the reading of each rule says which part `details-check` decides. It reads most of its facts from a details file: a measured length, a load, a material, or a named choice such as `welded`. Lean decides the rule from those facts, but cannot see whether they are true of the car. 23 of the 119 also take a plain yes or no at its word; `details-check --rules` lists them under `declared`. The fields are in [car-details.md](../car-details.md).

**Exempt rules.** 2 Full rules have no check, because nothing in them is about the design: T.2.2.4 and T.8.3.3. They ask for the condition of parts, or for spares, at Technical Inspection.

**Exempt parts.** These Full rules are checked except for the part named:

- T.3.1.2: the brake test (IN.14)
- T.3.2.2: the officials' own push on the pedal
- T.4.2.4: the approval of a larger value
- T.4.2.7: the check at inspection
- T.4.2.11: part a, the description in the ETC Systems Form
- T.4.3.2: the check at inspection
- T.4.3.5: part a, the description in the ETC Systems Form
- T.9.2.6: presenting the battery at Technical Inspection

**Numbers the rulebook does not give.** The check needed a number in these rules:

- T.1.4.2: no opening over 3 mm in a throttle cover
- T.1.7.1: no opening over 3 mm, the size T.1.7.4 uses
- T.2.4.3: a tab within 5° of its belt
- T.2.6.3: well gusseted is two gussets, and tested is 15 kN
- T.2.7.2: near the lap belt mounts is 160 mm, one hand's length, and approximately 100 mm apart is 80 to 120 mm
- T.2.8.2: near vertical is within 10°, the limit F.5.8.3 sets for the Main Hoop
- T.2.8.5: near the top and bottom is within a quarter of the height
- T.2.8.7: a ~20 mm hole is 18 to 22 mm
- T.3.4.1: a Brake Light of at least 60 cd, from UN Regulation 7, within 10° of straight back
- T.3.4.2: approximately on the centerline is within 50 mm
- T.5.2.10: finger forces are 50 N
- T.7.2.3: openings no more than 25 mm larger than the suspension part needs
- T.9.3.1: in proximity is 160 mm
- T.9.3.2: near horizontal is within 10°

**The cockpit templates (T.1.1 and T.1.2).** Lean searches for a way through between the obstacles in the details file. That the search finds a way exactly when there is one is argued and tested against a brute-force search, not proved.

Every rule on this page is Full. Where a label is weakest is in [rules-not-formalised.md](../rules-not-formalised.md).

## T.1 Cockpit

| Rule | Requirement | Label |
|---|---|---|
| T.1.1.1 | The template shown below must pass through the cockpit opening | Full |
| T.1.1.2 | The template will be held horizontally, parallel to the ground, and inserted vertically from a height above any Primary Structure or bodywork that is between the Front Hoop and the Main Hoop until it meets the two of: ( refer to F.6.4 and F.7.5.1 )<br>a. Has passed 25 mm below the lowest point of the top of the Side Impact Structure<br>b. Is less than or equal to 320 mm above the lowest point in the cockpit | Full |
| T.1.1.3 | Fore and aft translation of the template is permitted during insertion. | Full |
| T.1.1.4 | During this test:<br>a. The steering wheel, steering column, seat and all padding may be removed<br>b. The shifter, shift mechanism, or clutch mechanism must not be removed unless it is integral with the steering wheel and is removed with the steering wheel<br>c. The firewall must not be moved or removed<br>d. Cables, wires, hoses, tubes, etc. must not block movement of the template During inspection, the steering column, for practical purposes, will not be removed. The template may be maneuvered around the steering column, but not any fixed supports. For ease of use, the template may contain a slot at the front center that the steering column may pass through. | Full |
| T.1.2.1 | Requirement:<br>a. The cockpit must have a free internal cross section<br>b. The template shown below must pass through the cockpit<br>Template maximum thickness: 7 mm | Full |
| T.1.2.2 | Conduct of the test. The template:<br>a. Will be held vertically and inserted into the cockpit opening rearward of the rearmost portion of the steering column.<br>b. Will then be passed horizontally through the cockpit to a point 100 mm rearwards of the face of the rearmost pedal when in the inoperative position<br>c. May be moved vertically in the cockpit | Full |
| T.1.2.3 | During this test:<br>a. If the pedals are adjustable, they must be in their most forward position.<br>b. The steering wheel may be removed<br>c. Padding may be removed if it can be easily removed without the use of tools with the driver in the seat<br>d. The seat and any seat insert(s) that may be used must stay in the cockpit<br>e. Cables, wires, hoses, tubes, etc. must not block movement of the template<br>f. Components in the cockpit may pass through the 50 mm wide center band of the template<br>For ease of use, the template may contain a full or partial slot in the shaded area shown on the figure | Full |
| T.1.3.1 | The driver’s hips must be completely contained in the Major Structure of the Chassis | Full |
| T.1.3.2 | While the driver’s feet are touching the pedals, in side and front views, any part of the driver’s feet and legs ahead of the Front Hoop must not extend above or outside Structural Tubing or Equivalent | Full |
| T.1.3.3 | All moving suspension and steering components and other sharp edges in the cockpit between the Front Hoop and a vertical plane 100 mm rearward of the pedals must be covered by a shield made of a solid material<br>Moving components include, but are not limited to springs, shock absorbers, rocker arms, anti- roll/sway bars, steering racks and steering column CV joints. | Full |
| T.1.3.4 | Covers over suspension and steering components must be removable to inspect the mounting points | Full |
| T.1.4.1 | Accelerator Pedal<br>a. An Accelerator Pedal must control the Powertrain output<br>b. Pedal Travel is the percent of travel from a fully released position to a fully applied position. 0% is fully released and 100% is fully applied.<br>c. The Accelerator Pedal must:<br>• Go back to 0% Pedal Travel when not pushed<br>• Have a positive stop to prevent any cable, actuation system or sensor from damage or overstress | Full |
| T.1.4.2 | Any mechanism in the throttle system that could become jammed must be covered. This is to prevent debris or interference and includes but is not limited to a gear mechanism | Full |
| T.1.4.3 | All Vehicle Controls (steering, gear change, Cockpit Main Switch / Cockpit Shutdown Button) must be operated without any part of the driver, including hands, arms or elbows, being outside of:<br>a. The Side Impact Structure defined in F.6.4 / F.7.5<br>b. Two longitudinal vertical planes parallel to the centerline of the chassis touching the uppermost member of the Side Impact Structure | Full |
| T.1.4.4 | All Vehicle Controls must stay below the top-most point of the Front Hoop in any operational position | Full |
| T.1.5.1 | The Driver’s Seat must be protected by one of the two:<br>a. In side view, the lowest point of any Driver’s Seat must be no lower than the upper surface of the lowest structural tube or equivalent<br>b. A longitudinal tube (or tubes) that meets the requirements for Side Impact tubing (F.3.2.1.e), passing underneath the lowest point of the Driver Seat. | Full |
| T.1.6.1 | When seated in the driving position, sufficient heat insulation must be provided to make sure that the driver will not contact any metal or other materials which may become heated to a surface temperature above 60°C | Full |
| T.1.6.3 | The design must address all three types of heat transfer between the heat source (examples include but are not limited to: exhaust pipe, coolant hose/tube, Tractive System) and a place that the driver could contact (including seat or floor):<br>a. Conduction Isolation by one of the two:<br>• No direct contact between the heat source and the place the driver could contact<br>• A heat resistant, conduction isolation material with a minimum thickness of 8 mm between the heat source and the panel<br>b. Convection Isolation by a minimum air gap of 25 mm between the heat source and the panel<br>c. Radiation Isolation by one of the two:<br>• A solid metal heat shield with a minimum thickness of 0.4 mm<br>• Reflective foil or tape when combined with conduction insulation | Full |
| T.1.7.1 | All vehicles must have a Floor Closeout to prevent track debris from entering | Full |
| T.1.7.2 | The Floor Closeout must extend from the foot area to the firewall | Full |
| T.1.7.3 | The panel(s) must be made of a solid, non brittle material | Full |
| T.1.7.4 | If multiple panels are used, gaps between panels must not exceed 3 mm | Full |
| T.1.8.1 | A Firewall(s) must separate the driver compartment and any portion of the Driver Harness from:<br>a. All components of the Fuel System, the engine oil, the liquid cooling systems, any lithium batteries<br>b. (EV only) All Tractive System components other than Outboard Wheel Motors EV.4.1.3 and cable to those Motors where mounted at the wheels or on the front control arms | Full |
| T.1.8.2 | The Firewall must extend sufficiently far upwards and/or rearwards and/or sideways where any point on the drivers body less than 100 mm above the bottom of the helmet of the tallest driver must not be in direct line of sight with any part given in T.1.8.1 above | Full |
| T.1.8.3 | Any Firewall must:<br>a. Be a non permeable surface made from a rigid, Nonflammable Material<br>b. Be mounted tightly | Full |
| T.1.8.4 | For EV or if batteries or battery packs with lithium chemistry are used: The Firewall or the part of the Firewall on the side towards the battery and/or Tractive System must be:<br>a. Made of aluminum. The Firewall layer itself must not be aluminum tape.<br>b. Grounded, refer to EV.7.7 Grounding | Full |
| T.1.8.6 | Sealing<br>a. Any Firewall must seal completely against the passage of fluids (the Firewall itself, joints, edges, any pass throughs and Floor Closeout)<br>b. Firewalls that have multiple panels must overlap and be sealed at the joints<br>c. Sealing between Firewalls must not be a stressed part of the Firewall<br>d. Grommets must be used to seal any pass through for wiring, cables, Pressurized Systems, etc<br>e. Any seals or adhesives used with the Firewall must be rated for the application environment | Full |

## T.2 Driver accommodation

| Rule | Requirement | Label |
|---|---|---|
| T.2.2.1 | The vehicle must use a 5, 6 or 7 Point Harness meeting one or more of the three:<br>a. SFI Specification 16.1<br>b. SFI Specification 16.5<br>c. FIA specification 8853/2016 | Full |
| T.2.2.2 | The belts must have the original manufacturers labels showing the specification and expiration date | Full |
| T.2.2.3 | The Harness must be in or before the year of expiration shown on the labels. Harnesses expiring on or before Dec 31 of the calendar year of the competition are permitted. | Full |
| T.2.2.4 | The Harness must be in new or like new condition, with no signs of wear, cuts, chaffing or other issues | Full |
| T.2.2.5 | All Harness hardware must be installed and threaded in accordance with manufacturer’s instructions | Full |
| T.2.2.6 | All Harness hardware must be used as received from the manufacturer. No modification (including drilling, cutting, grinding, etc) is permitted. | Full |
| T.2.3.1 | Vehicles with a Reclined Driving Position must have:<br>a. A 6 Point Harness or a 7 Point Harness<br>b. One of the two:<br>• Anti-Submarine Belts with tilt lock adjusters (“quick adjusters”)<br>• Two sets of Anti-Submarine Belts installed | Full |
| T.2.3.2 | All Lap Belts must incorporate a tilt lock adjuster (“quick adjuster”)<br>Lap Belts with “pull-up” adjusters are recommended over “pull-down” adjusters. | Full |
| T.2.3.3 | The Shoulder Belts must be the over the shoulder type. Only separate shoulder straps are permitted. “Y” type shoulder straps are not permitted. The “H” type configuration is permitted. | Full |
| T.2.4.1 | The Lap Belt, Shoulder Belts and Anti-Submarine Belt(s) must be securely mounted in the Primary Structure Envelope | Full |
| T.2.4.2 | Any guide or support for the belts must be material meeting F.3.2.1.j | Full |
| T.2.4.3 | Each tab, bracket or eye to which any part of the Harness is attached must:<br>a. Support a minimum load in pullout and tearout before failure of:<br>• If one belt is attached 15 kN<br>• If two belts are attached 30 kN<br>b. Be 1.6 mm minimum thickness<br>c. Not cause abrasion to the belt webbing<br>d. Have the planes of the tab aligned to minimize the angle with the plane of the belt<br>Bolt tabs are checked in double tearout | Full |
| T.2.4.4 | Attachment of tabs or brackets must meet these:<br>a. Where brackets are fastened to the chassis, no less than two 6 mm or 1/4” minimum diameter Critical Fasteners, see T.8.2 or stronger must be used to attach the bracket to the chassis<br>b. Welded tabs or eyes must have a minimum base dimension of the outer diameter of the tab or eye<br>c. Where a single shear tab is welded to the chassis, the tab to tube welding must be on the two sides of the base of the tab<br>Double shear attachments are preferred. Tabs and brackets for double shear mounts should be welded on the two sides. | Full |
| T.2.4.5 | Eyebolts or Weld Eyes must:<br>a. Be one piece. No eyenuts or swivels.<br>b. Be harness manufacturer supplied<br>Threads should be 7/16-20 or greater<br>c. Be aligned to let the harness clip-on bracket pivot freely, and not touch other harness brackets (lap and anti sub) or other vehicle parts<br>d. Have a positive locking feature on threads or by the belt itself T.2.4.6 below<br>e. Have a shank inserted through a Welded Insert F.3.4.3 | Full |
| T.2.4.6 | For the belt itself to be considered a positive locking feature, the eyebolt must:<br>a. Have minimum 10 threads engaged in a threaded insert<br>b. Be shimmed to fully tight<br>c. Be properly aligned with the clip-on harness bracket (not twisted) to prevent the belt creating a torque on the eyebolt | Full |
| T.2.4.7 | Harness installation must meet T.1.8.1 | Full |
| T.2.5.1 | The Lap Belts must pass around the pelvic area below the Anterior Superior Iliac Spines (the hip bones) | Full |
| T.2.5.2 | Installation of the Lap Belts must go in a straight line from the mounting point until they reach the driver's body without touching any hole in the seat or any other intermediate structure | Full |
| T.2.5.3 | The seat must be rolled or grommeted where the Belts or Harness pass through a hole in the seat | Full |
| T.2.5.4 | With an Upright Driving Position:<br>a. The Lap Belt Side View Angle must be between 45° and 65° to the horizontal.<br>b. The centerline of the Lap Belt at the seat bottom should be between 0 – 75 mm forward of the seat back to seat bottom junction. | Full |
| T.2.5.5 | With a Reclined Driving Position, the Lap Belt Side View Angle must be between 60° and 80° to the horizontal. | Full |
| T.2.5.6 | The Lap Belts must attach by one of the two:<br>a. Bolt or eyebolt through a welded tube insert or tested monocoque attachment F.7.8.9<br>b. Bolt to a tab or bracket, or clip to an eye ( T.2.4.3 ) on a tube frame | Full |
| T.2.5.7 | In side view, the Lap Belt must be capable of pivoting freely by using a shouldered bolt or an eye bolt attachment | Full |
| T.2.5.8 | Any bolt used to attach a Lap Belt, directly to the chassis or to an intermediate bracket, is a Critical Fasteners, see T.8.2, with a minimum diameter that is the smaller of:<br>• The bolt diameter specified by the manufacturer<br>• 10 mm or 3/8” | Full |
| T.2.6.1 | From the driver’s shoulders rearwards to the mounting point or structural guide, the Shoulder Belt Side View Angle must be between 10° above the horizontal and 20° below the horizontal. | Full |
| T.2.6.2 | The Shoulder Belt Mount Spacing must be between 175 mm and 235 mm, center to center | Full |
| T.2.6.3 | The Shoulder Belts must attach by one of the four:<br>a. Wrap around the Shoulder Harness Mounting bar<br>b. Bolt through a welded tube insert or tested monocoque attachment F.7.8.9<br>c. Bolt to a well gusseted tab behind the Shoulder Harness Mounting Bar or clip to an eye ( T.2.4.3 ) loaded in tension on the Shoulder Harness Mounting bar<br>d. Wrap around physically tested hardware attached to a monocoque | Full |
| T.2.6.4 | Any bolt used to attach a Shoulder Belt, directly to the chassis or to an intermediate bracket, is a Critical Fasteners, see T.8.2, with a minimum diameter that is the smaller of:<br>• The bolt diameter specified by the manufacturer<br>• 10 mm or 3/8” | Full |
| T.2.7.1 | The Anti-Submarine Belt of a 5 point harness must be mounted with the mounting point in line with or slightly forward of the driver’s Chest to Groin Line with an Anti-Submarine Belt Side View Angle no more than 20° | Full |
| T.2.7.2 | The Anti-Submarine Belts of a 6 point harness must mount in one of the two:<br>a. With the belts going vertically down from the groin, or with an Anti-Submarine Belt Side View Angle maximum 20° rearwards<br>The Anti-Submarine Belt Mount Spacing should be approximately 100 mm apart<br>b. With the Anti-Submarine Belt Mounting Points on the Primary Structure at or near the Lap Belt anchorages, the driver sitting on the Anti-Submarine Belts, and the belts coming up around the groin to the release buckle | Full |
| T.2.7.3 | Installation of all Anti-Submarine Belts must go in a straight line from the Anti-Submarine Belt Mounting Point(s) without touching any hole in the seat or any other intermediate structure until they reach:<br>a. The release buckle for the 5 Point Harness mounting per T.2.7.1<br>b. The first point where the belt touches the driver’s body for the 6 Point Harness mounting per T.2.7.2 | Full |
| T.2.7.4 | The Anti Submarine Belts must attach by one of the three:<br>a. Bolt or eyebolt through a welded tube insert or tested monocoque attachment F.7.8.9<br>b. Bolt to a tab or bracket, or clip to an eye ( T.2.4.3 ) on a tube frame<br>c. Wrap around a tube meeting F.3.2.1.j that connects the Lower Side Impact tubes F.6.4.5. The belt must not be able to touch the ground. | Full |
| T.2.7.5 | Any bolt used to attach an Anti-Submarine Belt, directly to the chassis or to an intermediate bracket, is a Critical Fasteners, see T.8.2, with a minimum diameter that is the smaller of:<br>• The bolt diameter specified by the manufacturer<br>• 8 mm or 5/16” | Full |
| T.2.8.1 | A Head Restraint must be provided to limit the rearward motion of the driver’s head | Full |
| T.2.8.2 | The Head Restraint must be vertical or near vertical in side view | Full |
| T.2.8.3 | All material and structure of the Head Restraint must be in one or the two of:<br>a. Rollover Protection Envelope F.1.13<br>b. Head Restraint Protection (if used) F.5.10 | Full |
| T.2.8.4 | Items must not:<br>a. Attach to the material or structure of the Head Restraint<br>b. Be 25 mm or less to the Head Restraint | Full |
| T.2.8.5 | The Head Restraint must attach to the chassis near the top and near the bottom of the Head Restraint. The attachment and mounting must withstand a force applied at any location greater than:<br>a. 900 N applied in a rearward direction<br>b. 300 N applied in a lateral or vertical direction | Full |
| T.2.8.6 | For all drivers, the Head Restraint must be located and adjusted where:<br>a. The Head Restraint is no more than 25 mm away from the back of the driver’s helmet, with the driver in their driving position<br>b. The contact point of the back of the driver’s helmet on the Head Restraint is no less than 50 mm from any edge of the Head Restraint<br>Approximately 100 mm of longitudinal adjustment should accommodate range of specified drivers. Several Head Restraints with different thicknesses may be used | Full |
| T.2.8.7 | The Head Restraint padding must:<br>a. Be an energy absorbing material that is one of the two:<br>• Meets SFI Spec 45.2<br>• CONFOR CF45 (Blue) or CONFOR CF45M (Blue) FIA Technical List No 17<br>b. Have a minimum thickness of 38 mm<br>c. Have a minimum width of 15 cm<br>d. Meet one of the two:<br>• minimum area of 235 cm2 AND minimum total height adjustment of 17.5 cm<br>• minimum height of 28 cm<br>e. Be covered with a thin, flexible material that contains a ~20 mm diameter inspection hole in a surface other than the front surface | Full |
| T.2.9 | Roll Bar Padding<br>Any portion of the roll bar, roll bar bracing or Chassis which might be contacted by the driver’s helmet must be covered with a minimum thickness of 12 mm of padding which meets SFI Spec 45.1 or FIA 8857-2001. | Full |

## T.3 Brakes

| Rule | Requirement | Label |
|---|---|---|
| T.3.1.1 | The vehicle must have a Brake System | Full |
| T.3.1.2 | The Brake System must:<br>a. Act on all four wheels<br>b. Be operated by a single control<br>c. Be capable of locking all four wheels | Full |
| T.3.1.3 | The Brake System must have two independent hydraulic circuits<br>A leak or failure at any point in the Brake System must maintain effective brake power on minimum two wheels | Full |
| T.3.1.4 | Each hydraulic circuit must have its own fluid reserve using separate reservoirs or an OEM style reservoir | Full |
| T.3.1.6 | “Brake by Wire” systems are prohibited | Full |
| T.3.1.7 | Unarmored plastic brake lines are prohibited | Full |
| T.3.1.8 | The Brake System must be protected with scatter shields from failure of the drive train (see T.5.2) or from minor collisions. | Full |
| T.3.1.9 | In side view any portion of the Brake System that is mounted on the sprung part of the vehicle must not project below the lower surface of the chassis | Full |
| T.3.1.10 | Fasteners in the Brake System are Critical Fasteners, see T.8.2 | Full |
| T.3.2.1 | The Brake Pedal must be one of:<br>• Fabricated from steel or aluminum<br>• Machined from steel, aluminum or titanium | Full |
| T.3.2.2 | The Brake Pedal and associated components design must withstand a minimum force of 2000 N without any failure of the Brake System, pedal box, chassis mounting, or pedal adjustment This is not a design criteria. The Brake Pedal and Brake System may be tested by pressing the pedal with the maximum force that can be exerted by any official when seated | Full |
| T.3.2.3 | Failure of non-loadbearing components in the Brake System or pedal box must not interfere with Brake Pedal operation or Brake System function | Full |
| T.3.3.1 | The vehicle must have a Brake Over Travel Switch (BOTS). Brake pedal travel more than the usual range will operate the switch. | Full |
| T.3.3.2 | The BOTS must:<br>a. Be a mechanical single pole, single throw (two position) switch (push-pull, push-rotate or flip type)<br>b. Hold if operated to the OFF position | Full |
| T.3.3.3 | Operation of the BOTS to the OFF position must Open the Shutdown Circuit IC.9.2.2 / EV.8.2.2 | Full |
| T.3.3.4 | The driver must not be able to reset the BOTS | Full |
| T.3.3.5 | The BOTS circuit must be implemented with analog components, not using programmable logic controllers, engine control units, or similar functioning digital controllers | Full |
| T.3.4.1 | The vehicle must have a Brake Light that is clearly visible from the rear in very bright sunlight. | Full |
| T.3.4.2 | The Brake Light must be:<br>a. Red in color on a Black background<br>b. Rectangular, triangular or near round shape with a minimum shining surface of 15 cm2<br>c. Mounted between the wheel centerline and driver’s shoulder level vertically and approximately on vehicle centerline laterally. | Full |
| T.3.4.3 | When LED lights are used without a diffuser, they must not be more than 20 mm apart. | Full |
| T.3.4.4 | If a single line of LEDs is used, the minimum length is 150 mm. | Full |

## T.4 Electronic throttle components

| Rule | Requirement | Label |
|---|---|---|
| T.4.1 | Applicability<br>This section T.4 applies only for:<br>• IC vehicles using Electronic Throttle Control (ETC) IC.4<br>• EV vehicles | Full |
| T.4.2.1 | The Accelerator Pedal must operate the APPS T.1.4.1<br>a. Two springs must be used to move the foot pedal back to 0% Pedal Travel<br>b. Each spring must be capable of returning the pedal to 0% Pedal Travel with the other disconnected. The springs in the APPS are not acceptable pedal return springs. | Full |
| T.4.2.2 | Two or more electrically separate sensors must be used as APPSs. A single OEM type APPS with two completely separate sensors in a single housing is acceptable. | Full |
| T.4.2.3 | The APPS sensors must meet the three:<br>• Have different transfer functions which have different gradients and/or offsets to the other(s)<br>• Have a pull-up or pull-down resistor in circuit to bring an open circuit input to 0% pedal travel<br>• At any pedal position above 10%, the pedal travel output of a single sensor must differ by minimum 10% from any other sensor Opposite slope sensors that do not meet this requirement will not be permitted | Full |
| T.4.2.4 | Implausibility is defined as a deviation of more than 10% Pedal Travel between the sensors or other failure as defined in this Section T.4.2. Use of values larger than 10% Pedal Travel require justification in the ETC Systems Form and may not be approved | Full |
| T.4.2.5 | If an Implausibility occurs between the values of the APPSs and persists for more than 100 msec, the power to the (IC) Electronic Throttle / (EV) Motor(s) must be immediately stopped completely.<br>(EV only) It is not necessary to Open the Shutdown Circuit, the motor controller(s) stopping the power to the Motor(s) is sufficient. | Full |
| T.4.2.6 | If three sensors are used, then if one APPS failure, any two sensors that agree within 10% Pedal Travel may be used to define the (IC) throttle position / (EV) torque target and the 3rd APPS may be ignored. | Full |
| T.4.2.7 | Each APPS must be able to be checked during Technical Inspection by having one of the two:<br>• A separate detachable connector that enables a check of functions by unplugging it<br>• An inline switchable breakout box available that may disconnect each APPS signal | Full |
| T.4.2.8 | The APPS signals must be sent directly to a controller using an analogue signal or via a digital data transmission bus such as CAN or FlexRay. | Full |
| T.4.2.9 | Any failure of the APPS or APPS wiring must be detectable by the controller and must be treated like an Implausibility, see T.4.2.4 above | Full |
| T.4.2.10 | When an analogue signal is used, the APPS will be considered to have failed when they achieve an open circuit or short circuit condition which generates a signal outside of the operating range, for example <0.5 V or >4.5 V<br>The circuitry used to evaluate the sensor must use pull down or pull up resistors to make sure that open circuit signals result in a failure being detected | Full |
| T.4.2.11 | When any kind of digital data transmission is used to transmit the APPS signal:<br>a. (IC Only) The ETC Systems Form must contain a detailed description of all the potential failure modes that can occur, the strategy that is used to detect these failures and the tests that have been conducted to prove that the detection strategy works<br>b. The failures to be considered must include but are not limited to the failure of the APPS, APPS signals being out of range, corruption of the message and loss of messages and the associated time outs | Full |
| T.4.2.12 | The current rules are written to only apply to the APPS (pedal), but the integrity of the torque command signal is important in all stages | Full |
| T.4.3.1 | The vehicle must have a sensor or switch to measure brake pedal position or brake system pressure | Full |
| T.4.3.2 | The BSE must be able to be checked during Technical Inspection by having one of:<br>• A separate detachable connector(s) for any BSE signal(s) to the main ECU without affecting any other connections<br>• An inline switchable breakout box available that may disconnect each BSE signal(s) to the main ECU without affecting any other connections | Full |
| T.4.3.3 | The BSE or switch signals must be sent directly to a controller using an analogue signal or via a digital data transmission bus such as CAN or FlexRay<br>Any failure of the BSE or BSE wiring that persists more than 100 msec must be detectable by the controller and treated like an implausibility and power to the (IC) electronic throttle / (EV) Motor(s) must be immediately stopped completely.<br>(EV only) It is not necessary to completely deactivate the Tractive System, the motor controller(s) stopping power to the motor(s) is sufficient. | Full |
| T.4.3.4 | When an analogue signal is used, the BSE sensors will be considered to have failed when they achieve an open circuit or short circuit condition which generates a signal outside of the operating range, for example <0.5 V or >4.5 V.<br>The circuitry used to evaluate the sensor must use pull down or pull up resistors to make sure that open circuit signals result in a failure being detected. | Full |
| T.4.3.5 | When any kind of digital data transmission is used to transmit the BSE signal:<br>a. The ETC Systems Form must contain a detailed description of all the potential failure modes that can occur, the strategy that is used to detect these failures and the tests that have been conducted to prove that the detection strategy works.<br>b. The failures modes must include but are not limited to the failure of the sensor, sensor signals being out of range, corruption of the message and loss of messages and the associated time outs.<br>c. In all cases a sensor failure must immediately shutdown power to the motor(s) | Full |

## T.5 Powertrain

| Rule | Requirement | Label |
|---|---|---|
| T.5.2.1 | Exposed high speed final drivetrain equipment such as Continuously Variable Transmissions (CVTs), sprockets, gears, pulleys, torque converters, clutches, belt drives, clutch drives and electric motors, must be fitted with scatter shields to contain drivetrain parts during radial failure | Full |
| T.5.2.2 | The final drivetrain shield must:<br>a. Be made with solid material (not perforated)<br>b. Cover the chain or belt from the drive sprocket to the driven sprocket/chain wheel/belt or pulley<br>c. Start and end no higher than parallel to the lowest point of the chain wheel/belt/pulley:<br>d. Cover the bottom of the chain or belt or rotating component when fuel, brake lines T.3.1.8, control, pressurized, electrical components are located below | Full |
| T.5.2.5 | Scatter shields may have multiple pieces. Any gaps must be small (< 3 mm) | Full |
| T.5.2.7 | Chain Drive - Scatter shields for chains must:<br>a. Be made of 2.66 mm (0.105 inch) minimum thickness steel (no alternatives are permitted)<br>b. Have a minimum width equal to three times the width of the chain<br>c. Be centered on the center line of the chain<br>d. Stay aligned with the chain under all conditions | Full |
| T.5.2.8 | Non-metallic Belt Drive - Scatter shields for belts must:<br>a. Be made from 3.0 mm minimum thickness aluminum alloy<br>b. Have a minimum width that is equal to 1.7 times the width of the belt.<br>c. Be centered on the center line of the belt<br>d. Stay aligned with the belt under all conditions | Full |
| T.5.2.9 | Attachment Fasteners - All fasteners attaching scatter shields and guards must be 6 mm or 1/4” minimum diameter Critical Fasteners, see T.8.2 | Full |
| T.5.2.10 | Finger Guards<br>a. Must cover any drivetrain parts that spin while the vehicle is stationary with the engine running.<br>b. Must be made of material sufficient to resist finger forces.<br>c. Mesh or perforated material may be used but must prevent the passage of a 12 mm diameter object through the guard. | Full |
| T.5.4.1 | Water cooled engines must use only plain water with no additives of any kind | Full |
| T.5.5.1 | Any cooling or lubrication system must be sealed to prevent leakage | Full |
| T.5.5.2 | The vehicle must be capable of being tilted to a 45° angle without leaking fluid of any type. | Full |
| T.5.5.3 | Flammable liquid and vapors or other leaks must not collect or contact the driver | Full |
| T.5.5.4 | Two holes of minimum diameter 25 mm each must be provided in the structure or belly pan at the locations:<br>a. The lowest point of the chassis<br>b. Rearward of the driver position, forward of a fuel tank or other liquid source<br>c. If the lowest point of the chassis obeys T.5.5.4.b, then only one set of holes T.5.5.4.a is necessary | Full |
| T.5.5.5 | Absorbent material and open collection devices (regardless of material) are prohibited in compartments containing engine, drivetrain, exhaust and fuel systems below the highest point on the exhaust system. | Full |
| T.5.6.1 | The vehicle must have separate containers (catch cans) to retain fluids from any vents from the powertrain systems | Full |
| T.5.6.2 | Catch cans must be:<br>a. Able to hold boiling water without deformation<br>b. Located rearwards of the Firewall below the driver’s shoulder level<br>c. Positively retained, using no tie wraps or tape | Full |
| T.5.6.3 | Catch cans for the engine coolant system and engine lubrication system must have a minimum capacity of 10% of the fluid being contained or 0.9 liter, whichever is higher | Full |
| T.5.6.4 | Catch cans for any vent on other systems containing liquid lubricant or coolant, including a differential, gearbox, or electric motor, must have a minimum capacity of 10% of the fluid being contained or 0.5 liter, whichever is higher | Full |
| T.5.6.5 | Any catch can on the cooling system must vent through a hose with a minimum internal diameter of 3 mm down to the bottom levels of the Chassis. | Full |

## T.6 Pressurized systems

| Rule | Requirement | Label |
|---|---|---|
| T.6.1.1 | Working Gas - The working gas must be non flammable | Full |
| T.6.1.2 | Cylinder Certification - The gas cylinder/tank must be commercially manufactured, designed and built for the pressure being used, certified by an accredited testing laboratory in the country of its origin, and labeled or stamped appropriately. | Full |
| T.6.1.3 | Pressure Regulation - The pressure regulator must be mounted directly onto the gas cylinder/tank | Full |
| T.6.1.4 | Pressure Relief Valve – The maximum pressure of any Compressed Gas system must be limited by a Pressure Relief Valve with a relief pressure that is:<br>a. Lower than the rating of the Cylinder<br>b. Not adjustable | Full |
| T.6.1.5 | Lines and Fittings - The gas lines and fittings must be appropriate for the maximum possible operating pressure of the system. | Full |
| T.6.1.6 | Insulation - The gas cylinder/tank must be insulated from any heat sources | Full |
| T.6.1.7 | Cylinder Material – gas cylinders/tanks in a position 150 mm or less from an exhaust system must meet one of the two:<br>• Made from metal<br>• Meet the thermal protection requirements of T.1.6.3 | Full |
| T.6.1.8 | Cylinder Location - The cylinder/tank, pressure regulator, and Pressure Relief Valve must be:<br>a. Securely mounted in the Chassis<br>b. Positioned to not overlap the driver in side view<br>c. In a position below the height of the Shoulder Belt Mount T.2.6<br>d. Aligned so the axis of the gas cylinder/tank does not point at the driver | Full |
| T.6.1.9 | Protection – The gas cylinder/tank and lines must be protected from rollover, collision from any direction, or damage resulting from the failure of rotating equipment | Full |
| T.6.1.10 | The driver must be protected from the Pressurized System by a shield that must:<br>a. Be steel or aluminum with a minimum thickness of 1 mm<br>b. Keep minimum 25 mm distance to the Pressurized System | Full |
| T.6.2.1 | The driver and anyone standing outside the vehicle must be shielded from any hydraulic pumps and lines with line pressures of 2100 kPa or higher. | Full |
| T.6.2.2 | The shields must be steel or aluminum with a minimum thickness of 1 mm | Full |

T.6.1 applies to any system that uses compressed gas to move something. T.6.2 does not apply to brake lines or hydraulic clutch lines.

## T.7 Bodywork and aerodynamic devices

| Rule | Requirement | Label |
|---|---|---|
| T.7.1.2 | No power device may be used to move or remove air from under the vehicle. Power ground effects are strictly prohibited | Full |
| T.7.2.3 | Bodywork must not contain openings into the cockpit from the front of the vehicle back to the Main Hoop or Firewall. The cockpit opening and minimal openings around the front suspension components are permitted. | Full |
| T.7.2.4 | All forward facing edges on the Bodywork that could contact people, including the nose, must have forward facing radii minimum 38 mm. This minimum radius must extend 45° or more relative to the forward direction, along the top, sides and bottom of all affected edges. | Full |
| T.7.4 | Location<br>Any part of any Aerodynamic Device or Bodywork must meet V.1.1 and V.1.4.1 | Full |
| T.7.7.2 | Bodywork height is not restricted when the Bodywork is located:<br>• Between the transverse vertical planes positioned at the front and rear axle centerlines<br>• Between two vertical fore and aft planes 400 mm outboard from the centerline on each side of the vehicle | Full |

## T.8 Fasteners

| Rule | Requirement | Label |
|---|---|---|
| T.8.2.1 | Any Critical Fastener must meet, at minimum, one of these:<br>a. SAE Grade 5<br>b. Metric Class 8.8<br>c. AN/MS Specifications<br>d. Equivalent to or better than above, as approved at Technical Inspection | Full |
| T.8.2.2 | All threaded Critical Fasteners must be one of the two:<br>• Hex head<br>• Hexagonal recessed drive with cap head (Socket Head Cap Screws or Allen screws/bolts) | Full |
| T.8.2.3 | Critical Fasteners must not be countersunk types | Full |
| T.8.2.4 | All Critical Fasteners must be secured from unintentional loosening with Positive Locking Mechanisms see T.8.3 | Full |
| T.8.2.5 | A minimum of two full threads must project from any lock nut | Full |
| T.8.3.1 | Positive Locking Mechanisms are defined as those which:<br>a. Technical Inspectors / team members can see that the device/system is in place (visible)<br>b. Do not rely on the clamping force to apply the locking or anti vibration feature Meaning If the fastener begins to loosen, the locking device still prevents the fastener coming completely loose | Full |
| T.8.3.3 | If the Positive Locking Mechanism is by prevailing torque lock nuts:<br>a. Locking fasteners must be in as new condition<br>b. A supply of replacement fasteners must be presented in Technical Inspection, including any attachment method | Full |
| T.8.4 | Requirements for All Fasteners<br>Adjustable tie rod ends must be constrained with a jam nut to prevent loosening | Full |

## T.9 Electrical equipment

| Rule | Requirement | Label |
|---|---|---|
| T.9.2.1 | All Low Voltage Batteries and onboard power supplies must be fully and securely mounted in the chassis structure below the height of the Shoulder Belt Mount T.2.6<br>This chassis structure must be sufficient for suspension mounting | Full |
| T.9.2.2 | All Low Voltage batteries must have Overcurrent Protection that trips at or below the maximum specified discharge current of the cells | Full |
| T.9.2.3 | The hot (ungrounded) terminal must be insulated | Full |
| T.9.2.4 | Any wet cell battery located in the driver compartment must be enclosed in a nonconductive marine type container or equivalent | Full |
| T.9.2.5 | Batteries or battery packs based on lithium chemistry must meet one of the two:<br>a. Have a rigid, sturdy casing made from Nonflammable Material<br>b. A commercially available battery designed as an OEM style replacement | Full |
| T.9.2.6 | All batteries using chemistries other than lead acid must be presented at Technical Inspection with markings identifying it for comparison to a datasheet or other documentation proving the pack and supporting electronics meet all rules requirements | Full |
| T.9.3.1 | Location<br>a. On the driver’s right hand side of the vehicle<br>b. In proximity to the Main Hoop<br>c. At the driver's shoulder height<br>d. Able to be easily operated from outside the vehicle | Full |
| T.9.3.2 | Characteristics<br>a. Be of the rotary mechanical type<br>b. Be rigidly mounted to the vehicle and must not be removed during maintenance<br>c. Mounted where the rotary axis of the key is near horizontal and across the vehicle<br>d. The ON position must be in the horizontal position and must be marked accordingly<br>e. The OFF position must be clearly marked<br>f. (EV Only) Operated with a red removable key that must only be removable in the electrically open position | Full |
| T.9.4.1 | Inertia Switch Requirement<br>• (EV) Must have an Inertia Switch<br>• (IC) Should have an Inertia Switch | Full |
| T.9.4.2 | The Inertia Switch must be:<br>a. A resettable automotive crash sensor<br>b. Mechanically and rigidly attached to the vehicle<br>c. Removable to test functionality | Full |
| T.9.4.3 | Inertia Switch operation:<br>a. Must trigger due to a longitudinal impact load which decelerates the vehicle at between 8 g and 11 g depending on the duration of the deceleration<br>b. Must Open the Shutdown Circuit IC.9.2.2 / EV.8.2.2 if triggered<br>c. Must latch until manually reset<br>d. May be reset by the driver | Full |
