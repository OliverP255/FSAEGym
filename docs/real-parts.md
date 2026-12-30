# Real parts: `parts.json` and `--parts`

A layout box is the space a part may take. When the part's CAD is placed, `parts.json` describes the solid itself, and the rules that
read boxes are decided on it:

```
.lake/build/bin/layout-check layout.json --frame design.json --suspension suspension.json --circuit circuit.json --parts parts.json
.lake/build/bin/systems-check systems.json --layout layout.json --frame design.json --suspension suspension.json --parts parts.json
```

Without `--parts` nothing changes. The checks are in `Fsae/RealParts.lean`, the parser in `Fsae/RealPartsParse.lean`, the proofs in
`FsaeProofs/RealParts.lean`.

## Format

```json
{"format": "fsae-car-parts", "formatVersion": 1, "units": "mm", "source": "assembly.py",
 "parts": {
  "engine": {"geometry": "communityCad", "match": "standIn", "coverToleranceMm": 0.5,
             "extent": {"min": [-470, -215, 90], "max": [-180, 215, 270]},
             "cover": [{"min": [-470, -215, 90], "max": [-300, 215, 270]}, {"min": [-300, -100, 90], "max": [-180, 100, 200]}],
             "points": [[-470, 0, 100], [-180, 0, 100], [-400, -215, 100], [-400, 215, 100], [-400, 0, 90], [-400, 0, 270]]},
  "FL front hub": {"wheel": "FL", "...": "..."},
  "RL half shaft": {"wheel": "RL", "body": true, "...": "..."},
  "FL tyre": {"tyre": "FL", "...": "..."}}}
```

| Field | Meaning |
|---|---|
| `geometry` | where the CAD is from: `makerCad`, `communityCad`, `teamCad`, `simplified` |
| `match` | `exact` (the part on the car), `standIn` (a similar part), `simplified` (a plain shape) |
| `extent` | the solid's exact bounding box in the car's axes |
| `cover` | boxes whose union contains the solid, cut to the extent by the parser |
| `coverToleranceMm` | 0 to 5: how closely the points reach the six faces of the extent |
| `points` | points on the solid, with the farthest in each of the six directions, and about one for each cover box |
| `filled` | boxes wholly inside the solid. Needed for a pass of the rules that need material somewhere |
| `sealed` | only for a `firewall` or `floorCloseout` box: holes closed round a line or tube, see [Closed holes](#closed-holes) |
| `wheel` | moves with this wheel (no layout box): hub, upright, rotor, caliper |
| `body` | fixed to the car (no layout box): brackets. With `wheel`, a part with an end on each, such as a half shaft |
| `tyre` | the tyre itself, or the rim: the wheel, which the rules read from the layout |
| `rim` | `true`, with `wheel`: a rim half or wheel centre, see [Links inside a front rim](#links-inside-a-front-rim) |
| `moves` | with both `wheel` and `body`: how the part moves with the wheel, see the same section |
| `role`, `material` | only for a part without a layout box; the layout's words, or `steeringWheel`. Default `other` |
| `note` | text |

The parser joins cover boxes, and filled boxes, that share a whole face, so a flat panel may be given as a grid of tiles. In a firewall or
floor panel (up to 200 boxes) it also grows each box as far as the others reach. T.1.8 needs one such box to cover all of what it hides, and
T.1.7.2 and T.1.8.2 need the boxes to leave no gap. Where a panel has rounded or cut corners, give one large filled box and small ones at
the edges, rather than an even grid: it shows more and runs faster. At most 5000
cover boxes, 5000 filled boxes and 5000 points for each part.

A part without a layout box may have these roles: `other`, `nonCrushable`, `exhaust`, `engine`, `coolant`, `fuelSystem`,
`brakeMasterCylinder`, `brakeReservoir`, `lowVoltageBattery`, `steeringWheel`.

A frame tube may be given as `"frame ID"` with `body`, where ID is its member in `design.json`. The rules about the frame go on reading
`design.json`, so it is not judged twice; see [Frame tubes and the steering wheel](#frame-tubes-and-the-steering-wheel).

Every key is by the part's name in the layout. An entry that names no box and gives none of `wheel`, `body` and `tyre` is rejected (exit
code 3), as is a point outside the extent or the cover, or a filled box outside the extent. `jackingPoint` boxes need no entry.

## What the report adds

| Row | Reads | Verdict |
|---|---|---|
| `PARTS.1` | the extent is inside the layout box, a tyre's or rim's inside the box round its wheel | fail beyond 0.001 mm: names the part, each side and the distance |
| `PARTS.2` | every layout box has an entry; every frame tube and steering wheel is where `design.json` has it | undetermined, naming each box without one, whose box the rules go on reading, and each entry not in place, which they read as any other part |
| `PARTS.3` | every entry has `match` `exact` | undetermined, naming each stand-in and simplified part |
| `PARTS.4` | every hole in `sealed` has the named part in it | undetermined, naming each that is not shown to |

These are not rules of the book. Each rule that reads boxes also gets a `parts` field (a line in the text report) with the stand-ins, the
simplified parts and the boxes without an entry among the roles it reads.

## How a rule reads a part

| Reading | A pass is decided on | A fail is decided on |
|---|---|---|
| clear: nothing of the part may be there | the extent, else the cover boxes | the points |
| solid: material must be there | the filled boxes | the cover boxes |
| extent: the part's size or position | the extent | the extent |

Between the two a rule is undetermined: a cover box reaches somewhere but no point is shown there, or no filled box shows the material.
More points, or a finer cover, decide it.

A rule that may fail reads all the points of the parts its findings name, and one point of each other part. This only saves time: what it
does not read can turn a fail into undetermined, never a pass.

A pedal box, control or steering rack, and any box with `covers: fullTravelAndAdjustment`, keeps its layout box, which is the space of the
movement, enlarged to hold the solid.

| Rules | Reading with `--parts` |
|---|---|
| V.1.1.a, V.1.1.b, V.1.1.c, V.1.4.1, V.3.2.4.a, T.1.1, T.1.2, T.1.6.3, T.2.8.3, T.2.8.4, T.3.1.9, T.7.4, T.9.2.1, V.1.4.3, F.8.6.3.c, F.9.1.1.a, F.9.1.1.b, F.9.1.2, F.9.2, IC.1.2, IC.2.2, IC.7.1.1, IC.7.2.3, VE.2.1.2.f, VE.2.1.2.g | clear |
| F.8.6.1, F.8.7.1 | clear, ahead of the plate's extent |
| T.5.2.2.d | clear, below the chain guard's extent |
| T.5.6.2.b | clear, behind the firewall's extent |
| T.7.5, T.7.6, T.7.7.1, T.7.7.2 | clear, with the head restraint plane at its extent |
| F.8.5.3.b, F.8.5.6.a, F.8.5.7.a, F.8.5.7.b, F.8.6.3.a, T.1.5.1, T.2.8.5, T.5.2.7.c, T.5.5.4, T.5.6.1, T.5.6.3, T.5.6.4, T.5.6.5, IC.5.4.2.a, IC.5.4.3, IC.5.6.3 | extent |
| T.1.7.2 | floor solid: a hole in the cover fails; firewall, seat and plate by their extent. See [The floor](#the-floor) |
| T.1.8 | firewall solid, hazards clear; the seat's space; the driver region goes down to the lowest top of any floor box |
| T.1.8.1.a | floor solid, hazards clear, firewall and seat by their extent |
| T.1.8.2 | firewall and floor solid, hazards clear; no pass if a floor panel has no filled box |
| F.8.2.1 | thickness by the extent. A pass also needs filled boxes of the full thickness over at least 90% of the plate |
| F.8.2.2.a | outline by the extent. A pass also needs every end of the bulkhead centrelines in a filled box |
| T.1.7.4 | a pass needs filled boxes within 3 mm of another panel's; a panel whose cover is farther than that from every other fails |
| T.1.8.6.a | by the extent. A pass also needs a filled box at the firewall's bottom edge that meets a filled box of another panel |
| T.1.8.6.d | a line that clears every cover box needs no grommet; without one it fails only if a point of the panel is inside the line |
| T.2.8 | by the extent. A pass also needs one filled box that meets every dimension by itself |
| T.5.2.2.b, T.5.2.7.b | by the extent, and they fail where the cover boxes over the chain leave a gap, or are too narrow |
| T.5.2.2.c | by the extent and the cover boxes, or as a guard closed round the chain; it fails where no cover box reaches that low. See [A closed chain guard](#a-closed-chain-guard) |
| T.7.2.4 | no edge is excused as shielded by other bodywork |

F.8.6.3.b and T.1.4.4 read only boxes that keep their space. Every other rule reads attributes, points, the frame or the wheels, so
`--parts` does not change it.

### Closed holes

```json
"firewall main hoop": {"...": "...", "filled": ["..."],
  "sealed": [{"box": {"min": [-21, 90, 240], "max": [-20, 114, 264]}, "by": "line coolant top hose"}]}
```

`box` is the hole, inside the panel's extent, and `by` the entry in `parts.json` that passes through it: a line, a frame tube, a cable. The
hole is read as solid if the cover boxes of that entry, where they meet it, go right through it along its thinnest direction, and it is at
most 10 mm larger than them on each side and at most 100 mm wide. The 10 mm are for the grommet or sealant, which is taken from the entry:
T.1.8.6.a and T.1.8.6.d ("Grommets must be used to seal any pass through") still need their evidence, and a line still needs its `grommets`
in `systems.json`. A hole that is not shown to be filled stays open for a pass, and is not held to be open for a fail.

### The floor

T.1.7.2 gives no width. The floor is asked for at each x between the outermost sides of the frame's tubes there (at any height), less the
3 mm that T.1.7.4 allows, so it may be cut to the frame's outline. A cross tube counts over its whole diameter along the car. Where it is checked in
strips 5 mm long, each has the width of the widest place in it. `drainHole` points of the layout (T.5.5.4) are left out: at most four, of at
most 50 mm, within 1 mm of the height of a floor panel. Each frees the square round its circle, so the filled boxes must reach that square.
This is the reading without `--parts` too.

### A closed chain guard

T.5.2.2.c is about where the shield starts and ends; one closed round the chain does neither. It passes if filled boxes go all the way round
both sprockets in side view, each reaching over the chain's whole width, clear of the chain, and less than 3 mm from the next (T.5.2.5). It
needs no entry of its own, but it needs `filled` boxes: cover boxes cannot show it. Otherwise it is undetermined, or a fail if no cover box
of any guard reaches down to the sprockets' lowest point.

### Parts at a wheel

The rules give no reading for hubs, uprights, rotors, calipers and half shafts, which are inside the wheel by design. This is ours:

| Rule | A part with `wheel` |
|---|---|
| V.1.1.a, V.1.1.c | may be in its own tyre's zone only within that tyre's outer diameter in side view; the other tyres' zones as for any part |
| V.1.1.b | as for any part: not outboard of the tyre |
| V.1.2 | reads wheel centres only |
| V.1.4.1 | its lowest point is above the ground plane; it keeps that height, as it moves with the wheel. With `body` too, also as for any part |
| V.1.4.3 | comes down only as its tyre flattens, and by the flex. With `body` too, it passes only if it would also clear the ground moving with the body, and fails only where it is on the ground at rest |
| V.3.2.4.a | at a front wheel it turns with the tyre, so it is left out, unless it is also on the `body`: then see the next section |

### Links inside a front rim

V.3.2.4.a reads the tyre as a solid cylinder, and a wishbone, tie rod or brake hose ends inside it. A part with both `wheel` and `body` at
a front wheel is therefore read against the real wheel there, and against the solid cylinder of the other front wheel. This is ours:

```json
"FL rim inner half": {"wheel": "FL", "rim": true, "...": "..."},
"FL wheel centre": {"wheel": "FL", "rim": true, "...": "..."},
"FL tyre": {"tyre": "FL", "...": "..."},
"FL lower fore link": {"wheel": "FL", "body": true, "...": "...",
  "moves": {"body": [[1430, 250, 130], [1230, 250, 130]], "wheel": [1330, 560, 110], "steers": false}},
"FL tie rod": {"wheel": "FL", "body": true, "...": "...",
  "moves": {"body": [[1240, 200, 215]], "wheel": [1240, 550, 230], "steers": true, "rack": true}}
```

| Field of `moves` | Meaning |
|---|---|
| `body` | its pivot on the car, or two points on the axis it swings about |
| `wheel` | its end at the wheel |
| `steers` | that end turns with the wheel. `false` for a ball joint on the steering axis, or an end on a wishbone |
| `rack` | `true` for a tie rod, whose one `body` point moves along y with the rack |

- **The hollow.** From the cover boxes of the `rim` entries and the `tyre` entry of that wheel: for each depth, the largest cylinder round the
  axle that no box enters, up to that depth. The wheel spins, so a box counts by its least distance from the axle. The finer the boxes near
  the rim's inner face, the more of the hollow is shown.
- **A rim with a part left out** would look hollower than it is. A box of the `rim` must come within 75 mm of the axle (the wheel centre) and
  one within 25 mm of the depth of the tyre's inner side (the inner half), and the tyre must be given; otherwise it is undetermined.
- **The motion (A-LINK-MOTION).** The end at the wheel goes up and down with it, and turns with it if it `steers`. The end on the car stays,
  or moves along y so that the tie rod keeps its length. Every point between moves by its share, which is 0 at the car's end and 1 at the
  wheel's. A hose is read the same way, by its two ends. The motion of an end on another moving part, such as a pushrod's rocker, is left
  out. A wishbone given in pieces has the same `moves` in each. That these are the real pivots is trusted; the report prints them.
- **A pass** needs every cover box to stay in the hollow, or inboard of the wheel, at every steer angle between the stops and every height
  between droop and bump. There is no fail here: a box that is not shown clear is undetermined, and the report names one.

### Frame tubes and the steering wheel

| Entry | Reading |
|---|---|
| `"frame ID"`, `body`, within member ID's nodes and one tube diameter round them (a bent member: also its length) | V.1.1.a, V.1.1.b and V.1.1.c read it as a part: "no part of the vehicle". No other rule reads it: those about the frame read the member, and the rest (T.2.8.4, IC.7.1.1) do not judge the distance to a frame tube, with or without `--parts` |
| role `steeringWheel`, `body`, within its outer radius of its centre along each axis | T.1.1 and T.1.2 leave it out: it may be removed (T.1.1.4.a, T.1.2.3.b). Every other rule reads it as a part |

Lines and suspension links are parts like any other here, also where `systems.json` has them.

### Tyres and rims

A tyre entry is checked only against its wheel's size (PARTS.1): the rules read the wheel itself. A rim given the same way must
therefore be no wider than the layout's wheel. V.1.1.b says "the wheels/tires must be unobstructed", and a wheel does not obstruct
itself; a wheel cover does, so give that as a part with `wheel`.

## What is proved and what is trusted

`CarriedRule.sound` and `CarriedRule.refute`: for the 36 checks in `carried`, a pass or a fail with `--parts` holds for every way the parts
can be between their bounds, given as finitely many boxes (points included). T.1.7.2 has its own two theorems. T.1.8 and T.1.8.2 take the
driver's region as the reading draws it. For parts at a wheel, `regionTri_yes` and `regionTri_no`. A panel here is the panel with its closed
holes. For a part at a front rim, `linkTri_yes` and `linkClear_sound`: a pass holds for every point in its cover boxes, at every steer angle,
height and turn of the wheel on its axle, moved as A-LINK-MOTION says.

Not proved: that T.2.8.3 carries over from a box to what is inside it (it does, since the envelope is convex), and the extra conditions
of the ten rules that need more than one bound (F.8.2.1 to T.7.2.4), which are plain computations on the boxes. So are the test that a part fills
a hole, the search for a guard closed round the chain, and the test that a rim is given whole.

`joinBoxes_within`, `growBoxes_same`: the joined and the grown boxes hold exactly the points of the listed ones. `inCover_eq`: the index that
finds a point's cover box gives what a search of the whole cover gives. `lookReal_eq`: the verdict in the report is the one the theorems are
about.

Trusted, from the script that writes `parts.json`: the solid is inside its extent and its cover, the filled boxes are inside the solid, the
points are on it, it is placed where it will be on the car, and `moves` gives its real pivots. The parser checks only that these agree with each other.
