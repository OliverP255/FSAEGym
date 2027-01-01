# Vehicle Requirements (V): how far each rule is formalised in Lean

This page covers a combustion (IC) car with no wings or other Aerodynamic Devices. No rule in section V applies only to electric cars or only to Aerodynamic Devices, so none are left out for that reason. Two rules that set no requirement are left out, which leaves 36. Requirements are quoted word for word from the Formula SAE Rules 2027 (V1.0), © SAE International. A rule that has a title starts with it.

| Label | Rules | Meaning |
|---|--:|---|
| Full | 36 | Every part of the rule that is about the design is decided by a Lean check from the design files. It can pass and it can fail. Parts that are not about the design, such as conduct at the event or an official's decision, are exempt: a rule can be Full without a check of them, and a rule that is only about them is Full. |
| Partial | 0 | A Lean check decides part of the rule, or only some designs, or can only pass. |
| Declared only | 0 | The check fails if the design file admits a breach. It never passes. |
| Not formalised | 0 | Nothing is decided. |

**What a Full label is worth.** 25 of the Full rules here are decided by `details-check`, alone or with another checker: the reading of each rule says which part `details-check` decides. It reads most of its facts from a details file: a measured length, a load, a material, or a named choice such as `welded`. Lean decides the rule from those facts, but cannot see whether they are true of the car. One of the 25 also takes a plain yes or no at its word; `details-check --rules` lists it under `declared`. The fields are in [car-details.md](../car-details.md).

V.1.3.1 is decided by calculation, from the measured masses, spring rates and tyre stiffnesses. Where the car comes to rest at each tilt is worked out in [car-systems.md](../car-systems.md#tilt-test-v131-in1122), with what the calculation assumes. Without those values it is undetermined.

Five Full rules have exempt parts. V.4.3.3 is only about the tyre sets shown at inspection, so it has no check. In V.1.4.3 the penalties and the officials' opinion of damage are exempt; the check covers contact with the track. In V.2.2, adjusting the mirrors during the events is exempt. In V.4.2.3 the condition of the nuts at the event is exempt, and in V.4.3.5 tire warmers and traction enhancers.

**Numbers the rulebook does not give.** V.3.3.4 asks for a rim that is near circular or near oval. The check reads that as no more than 5/3 as long one way as the other, with an area of 0.67 to 0.90 of the rectangle round it.

Every rule on this page is Full. Where a label is weakest is in [rules-not-formalised.md](../rules-not-formalised.md).

## V.1 Configuration

| Rule | Requirement | Label |
|---|---|---|
| V.1.1 | Open Wheel<br>Open Wheel vehicles must satisfy all of these criteria:<br>a. The top 180° of the wheels/tires must be unobstructed when viewed from vertically above the wheel.<br>b. The wheels/tires must be unobstructed when viewed from the side.<br>c. No part of the vehicle may enter a keep out zone defined by two lines extending vertically from positions 75 mm in front of and 75 mm aft of, the outer diameter of the front and rear tires in the side view elevation of the vehicle, with tires steered straight ahead. This keep out zone will extend laterally from the outside plane of the wheel/tire to the inboard plane of the wheel/tire. | Full |
| V.1.2 | Wheelbase<br>The vehicle must have a minimum wheelbase of 1525 mm | Full |
| V.1.3.1 | The track and center of gravity must combine to provide sufficient rollover stability. See IN.11.2 | Full |
| V.1.3.2 | The smaller track of the vehicle (front or rear) must be no less than 75% of the larger track. | Full |
| V.1.4.1 | Ground clearance must be sufficient to prevent any portion of the vehicle except the tires from touching the ground during dynamic events | Full |
| V.1.4.2 | The distance to the ground below the Lower Side Impact Structure ( F.6.4.5, F.7.5.1 ) at its lowest point must be 90 mm or less and the distance to the ground should be 75 mm or less.<br>a. There must be an opening for measuring the ride height at that point without removing aerodynamic devices | Full |
| V.1.4.3 | Intentional or excessive ground contact of any portion of the vehicle other than the tires will forfeit a run or an entire dynamic event<br>The intent is that sliding skirts or other devices that by design, fabrication or as a consequence of moving, contact the track surface are prohibited and any unintended contact with the ground which causes damage, or in the opinion of the Dynamic Event Officials could result in damage to the track, will result in forfeit of a run or an entire dynamic event | Full |

The opening text of V.1 is not a numbered rule of its own. It asks for an open wheeled, open cockpit car with four wheels; only the wheels are checked.

## V.2 Driver

| Rule | Requirement | Label |
|---|---|---|
| V.2.1.1 | The vehicle must be able to accommodate drivers of sizes ranging from 5th percentile female thru 95th percentile male<br>• Accommodation includes driver position, driver controls, and driver equipment<br>• Anthropometric data may be found on the Event Website | Full |
| V.2.1.2 | The driver’s head and hands must not contact the ground in any rollover attitude | Full |
| V.2.2 | Visibility<br>a. The driver must have sufficient visibility to the front and sides of the vehicle<br>b. When seated in driving position, the driver must have a minimum field of vision of 100° to the left and the right sides<br>c. If mirrors are required for this rule, they must remain in position and adjusted to enable the required visibility throughout all Dynamic Events | Full |

## V.3 Suspension and steering

| Rule | Requirement | Label |
|---|---|---|
| V.3.1.1 | The vehicle must have a fully operational suspension system with shock absorbers, front and rear, with usable minimum wheel travel of 50 mm, with a driver seated | Full |
| V.3.1.3 | All suspension mounting points must be visible at Technical Inspection by direct view or by removing any covers | Full |
| V.3.1.4 | Fasteners in the Suspension system are Critical Fasteners, see T.8.2 | Full |
| V.3.1.5 | All spherical rod ends and spherical bearings on the suspension and steering must be one of:<br>• Mounted in double shear<br>• Captured by having a screw/bolt head or washer with an outside diameter that is larger than spherical bearing housing inside diameter. | Full |
| V.3.2.1 | The Steering Wheel must be mechanically connected to the front wheels | Full |
| V.3.2.2 | Electrically operated steering of the front wheels is prohibited | Full |
| V.3.2.3 | Steering systems must use a rigid mechanical linkage capable of tension and compression loads for operation | Full |
| V.3.2.4 | The steering system must have positive steering stops that prevent the steering linkages from locking up (the inversion of a four bar linkage at one of the pivots). The stops:<br>a. Must prevent the wheels and tires from contacting suspension, bodywork, or Chassis during the track events<br>b. May be put on the uprights or on the rack | Full |
| V.3.2.5 | Steering system free play must be less than seven degrees (7°) total measured at the steering wheel | Full |
| V.3.2.6 | The steering rack must be mechanically attached to the Chassis F.5.14 | Full |
| V.3.2.7 | Joints between all components attaching the Steering Wheel to the steering rack must be mechanical and be visible at Technical Inspection. Bonded joints without a mechanical backup are not permitted. | Full |
| V.3.2.8 | Fasteners in the steering system are Critical Fasteners, see T.8.2 | Full |
| V.3.2.9 | Spherical rod ends and spherical bearings in the steering must meet V.3.1.5 above | Full |
| V.3.2.10 | Rear wheel steering may be used.<br>a. Rear wheel steering must incorporate mechanical stops to limit the range of angular movement of the rear wheels to a maximum of six degrees (6°)<br>b. The team must provide the ability for the steering angle range to be verified at Technical Inspection with a driver in the vehicle<br>c. Rear wheel steering may be electrically operated | Full |
| V.3.3.1 | In any angular position, the Steering Wheel must meet T.1.4.4 | Full |
| V.3.3.2 | The Steering Wheel must be attached to the column with a quick disconnect | Full |
| V.3.3.3 | The driver must be able to operate the quick disconnect while in their driving position with gloves on | Full |
| V.3.3.4 | The Steering Wheel must have a continuous perimeter that is near circular or near oval<br>The outer perimeter profile may have some straight sections, but no concave sections. “H”, “Figure 8”, or cutout wheels are not permitted. | Full |

## V.4 Wheels and tires

| Rule | Requirement | Label |
|---|---|---|
| V.4.1 | Wheel Size<br>Wheels must be 203.2 mm (8.0 inches) or more in diameter. | Full |
| V.4.2.1 | Any wheel mounting system that uses a single retaining nut must incorporate a device to retain the nut and the wheel if the nut loosens. A second nut (jam nut) does not meet this requirement | Full |
| V.4.2.2 | Teams using modified lug bolts or custom designs must provide proof that Good Engineering Practices have been followed in their design. | Full |
| V.4.2.3 | If used, aluminum wheel nuts must be hard anodized and in pristine condition. | Full |
| V.4.3.2 | Wet Tires<br>Any size or type of treaded or grooved tire where:<br>• The tread pattern or grooves were molded in by the tire manufacturer, or were cut by the tire manufacturer or appointed agent. Any grooves that have been cut must have documented proof that this rule was met<br>• There is a minimum tread depth of 2.4 mm | Full |
| V.4.3.3 | Tire Set<br>a. All four Dry Tires and Wheels or all four Wet Tires and Wheels do not have to be identical<br>b. Once each tire set has been presented for Technical Inspection, any tire compound or size, or wheel type or size must not be changed | Full |
| V.4.3.4 | Tire Pressure<br>a. Tire Pressure must be in the range permitted by the manufacturer at all times<br>b. Tire Pressure may be inspected at any time | Full |
| V.4.3.5 | Requirements for All Tires<br>a. Teams must not do any hand cutting, grooving or modification of the tires<br>b. Tire warmers are not permitted<br>c. No traction enhancers may be applied to the tires at any time onsite at the competition | Full |
