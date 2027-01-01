# CAD library

Parts a car design may use, each with a licence that lets anyone publish it. A part without one is not taken, whoever made it.

![The parts](preview.png)

| Part | What it is | Size (mm) | Licence |
|---|---|---|---|
| `air-filter-panel-scanimat` | Panel air filter, WIX WA9581 | 200 x 188 x 50 | CC BY 4.0 |
| `battery-50ah-eleg` | 12 V 50 Ah lead-acid car battery | 209 x 179 x 191 | CC BY 4.0 |
| `brake-caliper-creality` | Small brake caliper with pads, make not known | 120 x 70 x 62 | CC BY 4.0 |
| `brake-caliper-rx8-modception` | Mazda RX-8 front caliper with its bracket | 190 x 140 x 139 | CC BY 4.0 |
| `differential-mk2-taylor` | TRE MK2 chain drive differential, single drive, with both tripod housings | 231 wide, 155 across | CC BY 4.0 |
| `ecu-digifant-nameiz` | Bosch Digifant 1 engine control unit with its plug | 194 x 141 x 45 | CC BY 4.0 |
| `half-shaft-16in-taylor` | 20-tooth half shaft, bar alone | 406 long, 22 across | CC BY 4.0 |
| `half-shaft-20in-taylor` | 20-tooth half shaft, bar alone | 508 long, 22 across | CC BY 4.0 |
| `half-shaft-artec` | Road-car half shaft with both joints and boots | 630 long, 103 across | CC BY 4.0 |
| `joint-boot-taylor` | Boot for a tripod joint | 70 across, 42 long | CC BY 4.0 |
| `seat-bucket-peel3d` | Padded bucket seat with headrest | 651 long, 545 wide, 927 high | CC BY 4.0 |
| `steering-wheel-peel3d` | Round four-spoke steering wheel | 346 across, 93 deep | CC BY 4.0 |
| `throttle-body-scanology` | Bare twin-bore throttle body casting, 48.8 mm bores | 88 x 167 x 85 | CC BY 4.0 |
| `tripod-20t-taylor` | 20-tooth tripod with its three rollers | 55 x 25 x 50 | CC BY 4.0 |
| `tripod-housing-vw-taylor` | Outer tripod housing with a VW spline stub | 65 across, 131 long | CC BY 4.0 |
| `wheel-14in-miata-syba` | 14 x 5.5 in alloy wheel, 4 x 100 mm, Mazda MX-5 | 392 across, 172 wide | CC BY 4.0 |
| `wheel-tyre-16in-archive-robg` | 16 in wheel with a narrow tyre, from a Shell Eco-marathon car | 567 across, 86 wide | CC BY 4.0 |
| `wheel-tyre-quad-emcderm` | 10 in quad bike wheel with a knobbly tyre | 562 across, 201 wide | CC BY 4.0 |

And 21 that we drew ourselves, all under this repository's MIT licence:

![Our own parts](drawn.png)

| Part | What it is | Size (mm) |
|---|---|---|
| `balance-bar-7-16` | Brake balance bar, 7/16-20, with pivot tube, bearing and two clevises | 55 x 132 x 30 |
| `banjo-m10-an3` | M10 x 1 banjo for a -3 brake hose, 90 degrees, with bolt and two washers | 36 x 19 x 42 |
| `brake-reservoir` | Brake fluid reservoir with screw cap and bellows | 50 x 40 x 60 |
| `brake-tee-m10` | M10 x 1 brake pipe tee with three tube nuts | 14 x 51 x 38 |
| `connector-dt-8way` | Eight-way sealed plug, DT06-08S size | 31 x 21 x 37 |
| `damper-200` | Coil-over damper with reservoir, 200 mm, full length | 97 x 52 x 222 |
| `damper-200-at-ride` | Coil-over damper with reservoir, 200 mm, pressed to 186 mm | 97 x 52 x 208 |
| `fuel-pump-39mm` | In-tank electric fuel pump, 39 mm | 39 x 39 x 120 |
| `hose-clamp-16` | Spring band hose clamp to DIN 3021, 16 mm hose | 22 x 27 x 12 |
| `hose-clamp-32` | Spring band hose clamp to DIN 3021, 32 mm hose | 37 x 41 x 12 |
| `hose-clamp-9` | Spring band hose clamp, 9 mm hose | 13 x 19 x 8 |
| `hose-end-an3` | AN-3 swivel hose end, straight, for 6.5 mm hose | 15 x 13 x 36 |
| `hose-end-an4` | AN-4 swivel hose end, straight, for 11 mm hose | 20 x 17 x 40 |
| `hose-end-an6` | AN-6 swivel hose end, straight, for 14 mm hose | 26 x 22 x 47 |
| `hose-end-an6-90` | AN-6 swivel hose end, 90 degrees, for 14 mm hose | 54 x 22 x 50 |
| `impact-attenuator-honeycomb` | FSAE standard honeycomb impact attenuator | 200 x 200 x 100 |
| `master-cylinder-5-8` | Compact brake master cylinder, 5/8 in bore, remote reservoir | 90 x 42 x 76 |
| `master-cylinder-pushrod` | Pushrod for `master-cylinder-5-8`, with washer and snap ring | 122 x 23 x 22 |
| `radiator-324x350` | Aluminium radiator with fan, 324 x 350 x 100 mm space | 320 x 99 x 346 |
| `steering-quick-release` | Steering wheel quick release, pull collar with six balls | 54 x 64 x 64 |
| `steering-rack-387` | Steering rack and pinion, 387 mm, with two clamps and a travel sensor | 96 x 387 x 91 |

In each of these, `sizes` in `library.json` lists the sizes taken from a maker's drawing, a catalogue, a standard or the reference car's layout,
and where each came from. `estimated` says what was scaled from a drawing or chosen by us. None was copied or measured from another CAD model, and
no maker named there made or approved them. They are right in shape and in the listed sizes, but they are not makers' CAD: do not take a tolerance, a
strength or a mass from them. The radiator, brake reservoir and quick release are designs of our own. None has been tried in the car.

Twelve are scans of real parts. None of those is the part on the reference car, and none has been tried in it.

The six `-taylor` parts are made from Taylor Race Engineering's own CAD, with their permission. The reference car uses the same files for all but the
housing: one differential, and on each side a half shaft (cut shorter), two tripods and two boots.

| File | What it holds |
|---|---|
| `library.json` | each part's file, axes and origin, size, volume, limits and licence. The list to read |
| `parts/` | each part's closed surface, as binary STL in mm, x forward, y left, z up |
| `CREDITS.md` | the credit each licence asks for. Keep it with any copy of the parts |
| `sources.json` | where each part comes from, written by hand |
| `drawn/` | the scripts that draw our own parts, and `pictures.py`, which makes `drawn.png` |
| `build.py` | downloads the sources, cleans them, draws our own parts and writes the files above |
| `check.py` | the gate: run by `python3 -m pytest` |

`errorMm` is how far the simplified surface is from the full one. It is not the scanner's own error, which is not known.
Its largest value is often in one narrow crevice, so read the mean too. It is measured at random points, so the
largest value changes from run to run (2.7 to 5.1 mm on the 14 in wheel) while the part's file stays the same. `patchedPercent` is the share of the surface that the scanner did not see and
that was filled in. Bolt holes that this filling covered are opened again at their scanned size.

For a maker's CAD, `errorMm` is a limit: how far flat triangles can be from the curved faces (0.05 mm) plus the simplifying. `bodies` is the number of
separate solids, such as the tripod's rollers, which turn.

For a part we drew, `errorMm` is how far flat triangles can be from the curved face they stand for. It says nothing about how close the part is to the real one.

## Adding a part

1. Check that the licence is CC0, CC BY, CC BY-SA or our own MIT, and that whoever gave it made the model or the scan. For a maker's CAD, get the licence in writing and say so in `rights`.
2. Add it to `sources.json`. If the download needs a login, put the file in `raw/` as `raw/<part>.<ext>` and leave `download` out.
3. Use the recipe `turned`, which takes its numbers from `sources.json` (`patch`, `keep`, `bore`, `turn`, `origin`), or add one to `build.py`. For a STEP or IGES file, add `"cad": true`. Run `python3 cad-library/build.py <part>`, and look at `preview.png`.

To draw a part, write a function in `drawn/` that returns its separate bodies, name it in `sources.json` as `"draw": "file.function"`, and give
`sizes` and `estimated`. The build stops if two bodies overlap or one is in pieces.

`check.py` refuses a part with another licence, an incomplete credit, an open surface or a wrong size (for a drawn part, also an overall size more than 0.1 mm from the one it claims), and any file in `parts/` that
`library.json` does not list. It cannot tell whether a licence was given by the right person: `rights` says how that was judged.

## Reference car parts still without a licence

Checked on 2027-01-01. One part has neither a licence to publish the CAD that the reference car uses, nor a part in this library that could take
its place: the **engine**, a Honda CBR600RR from [GrabCAD](https://grabcad.com/library/cbr600rr-engine-1). It is too complex to draw well from
published sizes, so it needs a licensed model, a scan, or the author's permission.

For these 14, the car still uses models that GrabCAD users uploaded, which we may not publish. The library now has our own part for each. Until the
car is changed to use them, its CAD still cannot be published whole.

| Part | CAD the car uses now | Pieces on the car | Our part | What changes |
|---|---|---|---|---|
| Dampers | [DNM Burner RCP-2S](https://grabcad.com/library/dnm-burner-rcp-2s-2), each with its reservoir | 8 | `damper-200-at-ride`, `damper-200` | same make and size; damper and reservoir are one file |
| Brake master cylinders | [Wilwood 260-10371](https://grabcad.com/library/compact-remote-reservoir-master-cylinder-1), each with its pushrod | 4 | `master-cylinder-5-8`, `master-cylinder-pushrod` | same make and size |
| Brake balance bar | [Tilton 72-260](https://grabcad.com/library/fsae-pedal-box-2) | 1 | `balance-bar-7-16` | same make and size; clevises are 66.8 mm apart, the car's cylinders 70 mm |
| Brake fluid reservoirs | [Small motorcycle reservoir](https://grabcad.com/library/brake-fluid-reservoir-bremsflussigkeitsbehalter-1) | 2 | `brake-reservoir` | our own design in the same space |
| Brake tees | [M10 tee with tube nuts](https://grabcad.com/library/brakes-tee-fittings-1) | 2 | `brake-tee-m10` | a Danfoss tee's sizes |
| Banjo fittings | [M10 banjo and bolt](https://grabcad.com/library/10mm-banjo-fittings-0-30-60-75-90deg-1), at the calipers | 4 | `banjo-m10-an3` | hose end in the same place |
| Steering rack | [Go-kart rack, 445 mm](https://grabcad.com/library/go-kart-rack-pinion-steering-445mm-1), with its pinion and pinion shaft | 3 | `steering-rack-387` | another rack: shorter, and its mounts differ |
| Steering quick release | [Splined hub](https://grabcad.com/library/quick-release-steering-hub--1) | 1 | `steering-quick-release` | our own design, 3/4 in shaft |
| Impact attenuator | [Honeycomb block](https://grabcad.com/library/formula-sae-honeycomb-ia-1) | 1 | `impact-attenuator-honeycomb` | the FSAE standard block |
| Radiator | [Radiator core and tanks](https://grabcad.com/library/radiator-14) | 1 | `radiator-324x350` | our own design in the same space, with a fan |
| Fuel pump | [Walbro GSS340](https://grabcad.com/library/walbro-in-tank-fuel-pump-gss340-1), inside our own canister | 1 | `fuel-pump-39mm` | same make and size |
| Hose ends | [AN-6](https://grabcad.com/library/collection-aluminium-jic-fittings-sae-j514-1), scaled for the -3 and -4 hoses | on 7 hoses | `hose-end-an3`, `hose-end-an4`, `hose-end-an6`, `hose-end-an6-90` | each size drawn at its own sizes |
| Hose clamps | [Spring clamp](https://grabcad.com/library/metal-hose-spring-clamp-1) | on 5 hoses | `hose-clamp-32`, `hose-clamp-16`, `hose-clamp-9` | DIN 3021, one for each hose |
| Wiring connectors | [Deutsch DT06-8S plug](https://grabcad.com/library/deutsch-connectors-dt-series-1) | on 2 looms | `connector-dt-8way` | same make and size |

For ten more, the car's own CAD has no licence either, but the library has a licensed part of the same kind. None has been tried in the car,
and most are a different size, so each one means a design change.

| Part | CAD the car uses now | Pieces on the car | Licensed part in the library |
|---|---|---|---|
| Wheels | Keizer 10 in | 12 | `wheel-14in-miata-syba`; `wheel-tyre-quad-emcderm` (10 in) |
| Tyres | Hoosier R25B, 10 in | 4 | `wheel-tyre-quad-emcderm`, `wheel-tyre-16in-archive-robg` (tyre and wheel in one piece) |
| Half shaft outer joints | RCV D4484 | 2 | `tripod-housing-vw-taylor` (thread about 13 mm too short for the car's hub nut), `half-shaft-artec` |
| Brake calipers | Wilwood GP200 | 4 | `brake-caliper-creality`, `brake-caliper-rx8-modception` |
| Seat | Kirkey 17 in | 1 | `seat-bucket-peel3d` |
| Steering wheel | MOMO | 1 | `steering-wheel-peel3d` |
| Throttle body | Jenvey, 32 mm bore | 1 | `throttle-body-scanology` |
| Air filter | Cone filter | 1 | `air-filter-panel-scanimat` |
| Battery | Aliant YLP14 | 1 | `battery-50ah-eleg` |
| ECU | ECUMaster EMU Black | 1 | `ecu-digifant-nameiz` |

The other 250 pieces can be published: 11 are Taylor Race Engineering's, with permission, and the rest are our own models.

## Scans not in the library

Looked at on 2026-12-31.

| Scan | Why it is not in |
|---|---|
| [Coilover damper](https://sketchfab.com/3d-models/71330daf7f0d4785a9291f7194bcee3c), yan555 | labelled CC BY 4.0, but we could not confirm that it is a scan: it has no real size, the writing on it is not readable, and the file looks like the output of an AI model |
| [Steering rack](https://www.artec3d.com/3d-models/mechanical-steering-rack), Artec 3D | shown only: no licence and no download |
| [Motorcycle engine](https://www.artec3d.com/3d-models/motorcycle-engine-hd), Artec 3D | CC BY 4.0, but the cylinder heads are off |
| [Brake master cylinder](https://sketchfab.com/3d-models/1d331c9876c846f0a1c6a4d7ad8e9b47), Antonio36996 | CC BY 4.0, but the scan is torn through and stuck to the ground |
| [Six-stud truck rim](https://www.artec3d.com/3d-models/car-rim), Artec 3D | CC BY 4.0, but too large |
