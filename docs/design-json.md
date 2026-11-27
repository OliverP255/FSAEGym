# design.json, format version 1

`design.json` carries a tube-frame chassis from CAD to the Lean checker. The Fusion exporter (`fusion/FSAEExport`) writes it, and `chassis-parse` (Lean) reads it. The Lean parser is the authority. `schema/design.schema.json` describes the shape only.

## Conventions

- **Units**: millimetres for every length. `units.length` must be `"mm"`.
- **Axes**: x forward, y left, z up. z = 0 is the ground plane.
- **Numbers**: plain JSON decimals, read exactly. `25.4` means 127/5, not the nearest float. Scientific notation is accepted with an exponent of at most 400. A literal may have at most 60 digits.
- **Strictness**:
  - Unknown keys, missing keys, `null` values and duplicate keys are errors.
  - Keys containing escape sequences are errors.
  - Nesting deeper than 64 and files over 5 MB are errors.
  - Omit an optional key rather than writing `null`.
- **Ids**: 1–64 characters from `A–Z a–z 0–9 _ - .`.

## Top level

| key | required | meaning |
|---|---|---|
| `format` | yes | `"fsae-chassis-design"` |
| `formatVersion` | yes | `1` |
| `units` | yes | `{"length": "mm"}` |
| `source` | yes | `{"tool", "document", "exporter", "exportedAt"}`, all strings (provenance only) |
| `vehicle` | yes | `{"powertrain": "IC" \| "EV", "construction": "tubeFrame"}` |
| `nodes` | yes | points where tubes start, end or bend (see below) |
| `members` | yes | the tubes |
| `steeringWheel` | no | `{"center", "normal", "outerRadius"}` |
| `wheels` | no | none, or exactly one each of `FL`, `FR`, `RL`, `RR` |
| `certificates` | no | evidence from FEA or tests, for rules geometry can't settle |
| `driverTemplate` | no | `{"hip", "shoulder", "head"}`: centres of the F.5.6.5 driver template's circles |

## Nodes

```json
{"id": "N12", "x": 0, "y": -250, "z": 742.7500555802607}
```

Distinct nodes must be more than 0.001 mm apart. The exporter merges endpoints closer than that, so two ids at one place always mean an error.

## Members

A member is **one piece of tubing**, exactly as F.1.2 defines a Frame Member ("a minimum representative single piece of uncut, continuous tubing"). A hoop made of three welded pieces is three members. A bent Main Hoop is one member.

```json
{
  "id": "MH", "role": "mainHoop", "material": "steel",
  "section": {"shape": "round", "od": 25.4, "wall": 2.4},
  "segments": [
    {"kind": "line", "from": "N5", "to": "N6"},
    {"kind": "arc", "from": "N6", "via": {"x": 0, "y": -249.70940410501967, "z": 749.9765910656977}, "to": "N7"}
  ],
  "sourceIds": ["<Fusion entity token>", "..."]
}
```

- **`role`**: one of `frontBulkhead`, `frontBulkheadSupport`, `frontBulkheadDiagonal`, `frontHoop`, `frontHoopBrace`, `sideImpactUpper`, `sideImpactLower`, `sideImpactDiagonal`, `mainHoop`, `mainHoopBrace`, `mainHoopBraceSupport`, `headRestraintProtection`, `shoulderHarnessBar`, `shoulderHarnessBarBrace`, `harnessAttachment`, `seatProtection`, `componentProtection`, `structural`, `nonStructural`. Each maps to a row of F.3.2.1 (`Role.f321Row` in `Chassis/Design.lean`).
  - "Bent Upper Side Impact Member" (F.3.2.1.f) is not a role. It is a `sideImpactUpper` member that has an arc.
- **`material`**: `steel` or `aluminum`.
- **`section`**:
  - `shape` is `round` or `square`.
  - `od` is the outside diameter or square width.
  - `wall` is the wall thickness.
- **`segments`**: the tube centreline in order along the tube.
  - A `line` runs straight from `from` to `to`.
  - An `arc` is the unique circular arc that starts at `from`, passes through `via`, and ends at `to`.
  - `via` can be any point strictly inside the arc. The exporter uses the arc's parametric midpoint.
  - Three points always define the circle exactly, so the radius needs no tolerance: R² is rational.
- **`sourceIds`** (optional): CAD entity ids the member came from, so a failing rule can be traced back to the model. Not checked.

### What makes a member well-formed

- It has at least one segment, and every node reference exists.
- Each segment starts where the previous one ended.
- The centreline never visits a node twice. That rules out closed loops and zero-length segments.
- Every arc's three points are non-collinear.
- **Smooth joins**: where two segments meet, the direction of travel changes by at most arcsin(0.001), about 0.057°. A sharp corner inside one member is an error. Model a mitred joint as two members.
  - Lean checks this exactly, as |t₁ × t₂|² · 10⁶ ≤ |t₁|² |t₂|² with t₁ · t₂ > 0.
- The section is within the plausibility limits below, and 2 × wall < od.

A tube that ends on the middle of another tube (a T-junction) needs nothing special. The two tubes' nodes are simply not shared. Later rule checks work out where nodes lie on other members.

## Steering wheel and wheels

```json
"steeringWheel": {"center": {"x": 850, "y": 0, "z": 600}, "normal": {"x": -0.958, "y": 0, "z": 0.287}, "outerRadius": 135}
"wheels": [{"position": "FL", "center": {...}, "axis": {...}, "radius": 228.6, "width": 177.8}, ...]
```

- **Steering wheel**: the circle swept by the outer edge of the rim. It covers every angular position of the wheel, which is what F.5.7.4 asks about.
- **Wheels**: each tyre's outer circle in the wheel's centre plane. `axis` is the axle direction.
- **Normals and axes**: directions only. They need not be unit length but must be non-zero.

## Driver template

```json
"driverTemplate": {"hip": {"x": 487.5, "y": 0, "z": 200}, "shoulder": {"x": 172.537, "y": 0, "z": 575.362},
                   "head": {"x": 100.068, "y": 0, "z": 845.821}}
```

- **What it is**: the F.5.6.5 template (95th percentile male) as placed in the cockpit. Hip and shoulder circles are 200 mm across and the head circle (with helmet) is 300 mm. The rule fixes those sizes, so only the centres are stored.
- **Shape**: all three centres in one side-view plane (the same `y`), hip to shoulder 490 mm, shoulder to head 280 mm. F.5.6.5 checks this, to 0.001 mm.
- **Position**: F.5.6.6 says where it goes: seat rearmost, hip on the seat bottom, shoulders on the seat back, head within 25 mm of the head restraint, pedals forward. The seat, pedals and head restraint are not in this format, so the checker takes the position as given and lists F.5.6.6 as needing evidence.
- **Optional**: without it, F.5.6.4.a–c and F.5.6.5 are undetermined.
- **Limits**: each centre within ±10000 mm.

## Certificates

```json
{"rule": "F.8.8.2.a", "quantity": "peakDeceleration", "value": 38.2, "unit": "g",
 "subject": "attenuator", "source": "IAD report 2026 rev B"}
```

- **`unit`**: one of `mm deg N kN g J kg MPa GPa s %`.
- **`rule`**: looks like `F.8.8.2.a`, `T.1.1` or `IN.11.2.1`.
- **Limits**: |value| ≤ 10⁹, and `source` must be non-empty.

Lean will check the value against the rule's limit. It does not redo the analysis behind it.

## Plausibility limits

These are not rulebook checks. They exist to catch unit mistakes, such as a design exported in centimetres or metres.

| quantity | allowed range |
|---|---|
| any coordinate | −10 000 to 10 000 mm |
| tube `od` | 5 to 150 mm |
| tube `wall` | 0.3 to 25 mm, and 2 × wall < od |
| wheel radius | 100 to 600 mm |
| wheel width | 50 to 600 mm |
| steering wheel outer radius | 50 to 300 mm |

## Errors

`chassis-parse design.json` exits as follows:

| exit code | meaning | output |
|---|---|---|
| 0 | valid | a one-line summary |
| 1 | invalid | one problem per line on stderr, each naming its location, e.g. `members[3] ("MH"): ...` or `$.members[3].section.od: ...` |
| 2 | usage or file error | — |

Shape errors (wrong JSON) stop at the first one. Once the shape is right, every well-formedness problem is reported at once.

`chassis-parse design.json --canonical` prints the parsed design back with every number as an exact fraction (`"127/5"`). It is used by the tests.
