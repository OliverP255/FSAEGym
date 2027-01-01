# Vehicle and Driver Equipment (VE): how far each rule is formalised in Lean

This page covers a combustion (IC) car with no wings or other Aerodynamic Devices. It leaves out one rule that applies only to electric cars (VE.2.4) and three that set no requirement. That leaves 28. Requirements are quoted word for word from the Formula SAE Rules 2027 (V1.0), © SAE International. A rule that has a title starts with it.

| Label | Rules | Meaning |
|---|--:|---|
| Full | 28 | Every part of the rule that is about the design is decided by a Lean check from the design files. It can pass and it can fail. Parts that are not about the design, such as conduct at the event or an official's decision, are exempt: a rule can be Full without a check of them, and a rule that is only about them is Full. |
| Partial | 0 | A Lean check decides part of the rule, or only some designs, or can only pass. |
| Declared only | 0 | The check fails if the design file admits a breach. It never passes. |
| Not formalised | 0 | Nothing is decided. |

**What a Full label is worth.** 26 of the Full rules here are decided by `details-check`, alone or with another checker: the reading of each rule says which part `details-check` decides. It reads most of its facts from a details file: a measured length, a load, a material, or a named choice such as `welded`. Lean decides the rule from those facts, but cannot see whether they are true of the car. One of the 26 also takes a plain yes or no at its word; `details-check --rules` lists it under `declared`. The fields are in [car-details.md](../car-details.md).

**Exempt rules.** 2 Full rules have no check, because nothing in them is about the design: VE.2.5.2 and VE.3.1.1. They are about the condition of equipment at inspection and the approval of camera installations.

**Exempt parts.** These Full rules are checked except for the part named:

- VE.1.2: whether an abbreviation is generally recognized, which the organizers judge
- VE.2.5.1: the officials' approval
- VE.3.2.2: standards that the FAQ or the Technical Inspection Form adds
- VE.3.3.7: how the arm restraints are worn

**Numbers the rulebook does not give.** The check needed a number in VE.1.2 (high contrast is 3 to 1), VE.1.3 (a prominent logo is 50 mm high, as VE.1.2 asks of the school's name), VE.2.2 (two people need 1200 mm of grip, 800 to 1200 mm above the ground) and VE.2.5.1 (a secure mount holds 20 times the camera's weight).

Every rule on this page is Full. Where a label is weakest is in [rules-not-formalised.md](../rules-not-formalised.md).

## VE.1 Vehicle identification

| Rule | Requirement | Label |
|---|---|---|
| VE.1.1.1 | The assigned vehicle number must appear on the vehicle as follows:<br>a. Locations: in three places, on the front of the chassis and the left and right sides<br>b. Height: 150 mm minimum<br>c. Font: Block numbers (sans serif characters without italic, outline, shadow, or cursive numbers)<br>d. Stroke Width and Spacing between numbers: 18 mm minimum<br>e. Color: White numbers on a black background OR black numbers on a white background<br>f. Background: round, oval, square or rectangular<br>g. Spacing: 25 mm minimum between the edge of the numbers and the edge of the background<br>h. The numbers must not be obscured by parts of the vehicle | Full |
| VE.1.1.2 | Additional letters or numerals must not show before or after the vehicle number | Full |
| VE.1.2 | School Name<br>Each vehicle must clearly display the school name.<br>a. Abbreviations are permitted if unique and generally recognized<br>b. The name must be in Roman characters minimum 50 mm high on the left and right sides of the vehicle.<br>c. The characters must be put on a high contrast background in an easily visible location<br>d. The school name may also appear in non Roman characters, but the Roman character version must be uppermost on the sides. | Full |
| VE.1.3 | SAE Logo<br>The SAE International Logo must be displayed on the front and/or the left and right sides of the vehicle in a prominent location | Full |
| VE.1.4 | Inspection Sticker<br>The vehicle must have space for the Inspection Sticker(s) IN.15.2 that is:<br>• A clear and unobstructed area, minimum 25 cm wide x 20 cm high<br>• Located on the upper front surface of the nose along the vehicle centerline | Full |
| VE.1.5.1 | Each vehicle must have a functional, properly mounted transponder and/or RFID tag of the specified type(s) | Full |

## VE.2 Vehicle equipment

| Rule | Requirement | Label |
|---|---|---|
| VE.2.1.1 | A Jacking Point must be provided at the rear of the vehicle | Full |
| VE.2.1.2 | The Jacking Point must be:<br>a. Capable of supporting the vehicle weight and of engaging the Quick Jacks shown on the Event Website<br>b. Visible to a person standing 1 m behind the vehicle<br>c. Color: Orange<br>d. Oriented laterally and perpendicular to the centerline of the vehicle<br>e. Made from round, 25 - 30 mm OD aluminum or steel tube<br>f. Exposed around the lower 180° of its circumference over a minimum length of 280 mm<br>g. Access from the rear of the tube must be unobstructed for 300 mm or more of its length<br>h. The height of the tube must give 75 mm minimum clearance from the bottom of the tube to the ground<br>i. When the vehicle is raised to where the bottom of the tube is 200 mm above ground, the wheels do not touch the ground when they are in full rebound | Full |
| VE.2.2 | Push Bar<br>Each vehicle must have a removable device which attaches to the rear of the vehicle that:<br>a. Lets two people, standing erect behind the vehicle, to push the vehicle around the competition site<br>b. Is capable of slowing and stopping the forward motion of the vehicle and pulling it rearwards | Full |
| VE.2.3.1 | Each team must have two or more fire extinguishers.<br>a. One extinguisher must readily be available in the team’s paddock area<br>b. One extinguisher must accompany the vehicle when moved using the Push Bar A commercially available on board fire system may be used instead of the fire extinguisher that accompanies the vehicle | Full |
| VE.2.3.2 | Hand held fire extinguishers must NOT be mounted on or in the vehicle | Full |
| VE.2.3.3 | Each fire extinguisher must meet these:<br>a. Capacity: 0.9 kg (2 lbs)<br>b. Working Medium: Dry chemical/dry powder. Aqueous Film Forming Foam (AFFF) and Halon extinguishers and systems are prohibited.<br>c. Equipped with a manufacturer installed pressure/charge gauge.<br>d. Minimum acceptable ratings:<br>• USA, Canada & Brazil: 10BC or 1A 10BC<br>• Europe: 34B or 5A 34B<br>• Australia: 20BE or 1A 10BE<br>e. Extinguishers of larger capacity (higher numerical ratings) are acceptable. | Full |
| VE.2.5.1 | The mounts for video/photographic cameras must be of a safe and secure design. | Full |
| VE.2.5.2 | All camera installations must be approved at Technical Inspection. | Full |
| VE.2.5.3 | Helmet mounted cameras and helmet camera mounts are prohibited. | Full |
| VE.2.5.4 | The body of a camera or recording unit that weighs more than 0.25 kg must be secured at a minimum of two points on different sides of the camera body. | Full |
| VE.2.5.5 | If a tether is used to restrain the camera, the tether length must be limited to prevent contact with the driver. | Full |

## VE.3 Driver equipment

| Rule | Requirement | Label |
|---|---|---|
| VE.3.1.1 | Any Driver Equipment:<br>a. Must be in good condition with no tears, rips, open seams, areas of significant wear, abrasions or stains which might compromise performance.<br>b. Must fit properly<br>c. May be inspected at any time | Full |
| VE.3.1.3 | Synthetic Material – Prohibited<br>Shirts, socks or other undergarments (not to be confused with flame resistant underwear) made from nylon or any other synthetic material which could melt when exposed to high heat are prohibited. | Full |
| VE.3.2.1 | The driver must wear a helmet which:<br>a. Is closed face with an integral, immovable chin guard<br>b. Contains an integrated visor/face shield supplied with the helmet<br>c. Meets an approved standard<br>d. Is properly labeled for that standard | Full |
| VE.3.2.2 | Acceptable helmet standards are listed below. Any additional approved standards are shown on the Technical Inspection Form or the FAQ on the Event Website<br>a. Snell K2015, K2020, M2015, M2020D, M2020R, M2025D, M2025R, SA2015, SA2020, SA2025<br>b. SFI Specs 31.1/2015, 41.1/2015<br>c. FIA Standards FIA 8860-2010 (or newer), FIA 8859-2015 (or newer) | Full |
| VE.3.3.1 | Driver Suit<br>A one piece suit, made from a minimum of two layers of Flame Resistant Material that covers the body from the neck to the ankles and the wrists.<br>Each suit must meet one or more of these standards and be labeled as such:<br>• SFI 3.2A/5 (or higher ex: /10, /15, /20)<br>• SFI 3.4/5 (or higher ex: /10, /15, /20)<br>• FIA Standard 1986<br>• FIA Standard 8856-2000<br>• FIA Standard 8856-2018 | Full |
| VE.3.3.2 | Underclothing<br>All competitors should wear fire retardant underwear (long pants and long sleeve shirt) under their approved Driver Suit. | Full |
| VE.3.3.3 | Balaclava<br>A Balaclava (head sock) which covers the driver’s head, hair and neck, made from Flame Resistant Material | Full |
| VE.3.3.4 | Socks<br>Socks made from Flame Resistant Material that cover the bare skin between the driver’s suit and the Shoes. | Full |
| VE.3.3.5 | Shoes<br>Shoes or boots made from Flame Resistant Material that meet an approved standard and labeled as such:<br>• SFI Spec 3.3<br>• FIA Standard 8856-2000<br>• FIA Standard 8856-2018 | Full |
| VE.3.3.6 | Gloves<br>Gloves made from Flame Resistant Material. Gloves of all leather construction or fire retardant gloves constructed using leather palms with no insulating Flame Resistant Material underneath are not acceptable. | Full |
| VE.3.3.7 | Arm Restraints<br>a. Arm restraints must be worn in a way that the driver can release them and exit the vehicle unassisted regardless of the vehicle’s position.<br>b. Arm restraints must be commercially manufactured. Arm restraints certified to SFI Spec 3.3 and labeled as such meet this requirement. | Full |
