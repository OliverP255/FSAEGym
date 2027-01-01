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

Twelve are scans of real parts. None of those is the part on the reference car, and none has been tried in it.

The six `-taylor` parts are made from Taylor Race Engineering's own CAD, with their permission. The reference car uses the same files for all but the
housing: one differential, and on each side a half shaft (cut shorter), two tripods and two boots.

| File | What it holds |
|---|---|
| `library.json` | each part's file, axes and origin, size, volume, limits and licence. The list to read |
| `parts/` | each part's closed surface, as binary STL in mm, x forward, y left, z up |
| `CREDITS.md` | the credit each licence asks for. Keep it with any copy of the parts |
| `sources.json` | where each part comes from, written by hand |
| `build.py` | downloads the sources, cleans them and writes the files above |
| `check.py` | the gate: run by `python3 -m pytest` |

`errorMm` is how far the simplified surface is from the full one. It is not the scanner's own error, which is not known.
Its largest value is often in one narrow crevice, so read the mean too. It is measured at random points, so the
largest value changes from run to run (2.7 to 5.1 mm on the 14 in wheel) while the part's file stays the same. `patchedPercent` is the share of the surface that the scanner did not see and
that was filled in. Bolt holes that this filling covered are opened again at their scanned size.

For a maker's CAD, `errorMm` is a limit: how far flat triangles can be from the curved faces (0.05 mm) plus the simplifying. `bodies` is the number of
separate solids, such as the tripod's rollers, which turn.

## Adding a part

1. Check that the licence is CC0, CC BY, CC BY-SA or our own MIT, and that whoever gave it made the model or the scan. For a maker's CAD, get the licence in writing and say so in `rights`.
2. Add it to `sources.json`. If the download needs a login, put the file in `raw/` as `raw/<part>.<ext>` and leave `download` out.
3. Use the recipe `turned`, which takes its numbers from `sources.json` (`patch`, `keep`, `bore`, `turn`, `origin`), or add one to `build.py`. For a STEP or IGES file, add `"cad": true`. Run `python3 cad-library/build.py <part>`, and look at `preview.png`.

`check.py` refuses a part with another licence, an incomplete credit, an open surface or a wrong size, and any file in `parts/` that
`library.json` does not list. It cannot tell whether a licence was given by the right person: `rights` says how that was judged.

## Reference car parts still without a licence

Checked on 2027-01-01. For these 15 parts we have neither a licence to publish the CAD that the reference car uses, nor a part in this library
that could take its place. They are in 43 of the car's 321 pieces. All come from models that GrabCAD users uploaded.

| Part | CAD the car uses now | Pieces on the car | Source |
|---|---|---|---|
| Engine | Honda CBR600RR (an older one than the parts list has) | 1 | [GrabCAD](https://grabcad.com/library/cbr600rr-engine-1) |
| Dampers | DNM Burner RCP-2S, each with its reservoir | 8 | [GrabCAD](https://grabcad.com/library/dnm-burner-rcp-2s-2) |
| Brake master cylinders | Wilwood 260-10371, each with its pushrod | 4 | [GrabCAD](https://grabcad.com/library/compact-remote-reservoir-master-cylinder-1) |
| Brake balance bar | Tilton 72-260 | 1 | [GrabCAD](https://grabcad.com/library/fsae-pedal-box-2) |
| Brake fluid reservoirs | Small motorcycle reservoir | 2 | [GrabCAD](https://grabcad.com/library/brake-fluid-reservoir-bremsflussigkeitsbehalter-1) |
| Brake tees | M10 tee with tube nuts | 2 | [GrabCAD](https://grabcad.com/library/brakes-tee-fittings-1) |
| Banjo fittings | M10 banjo and bolt, at the calipers | 4 | [GrabCAD](https://grabcad.com/library/10mm-banjo-fittings-0-30-60-75-90deg-1) |
| Steering rack | Go-kart rack, 445 mm, with its pinion and pinion shaft | 3 | [GrabCAD](https://grabcad.com/library/go-kart-rack-pinion-steering-445mm-1) |
| Steering quick release | Splined hub | 1 | [GrabCAD](https://grabcad.com/library/quick-release-steering-hub--1) |
| Impact attenuator | Honeycomb block | 1 | [GrabCAD](https://grabcad.com/library/formula-sae-honeycomb-ia-1) |
| Radiator | Radiator core and tanks (the fan is ours) | 1 | [GrabCAD](https://grabcad.com/library/radiator-14) |
| Fuel pump | Walbro GSS340, inside our own canister | 1 | [GrabCAD](https://grabcad.com/library/walbro-in-tank-fuel-pump-gss340-1) |
| Hose ends | AN-6, scaled for the -3 and -4 hoses | on 7 hoses | [GrabCAD](https://grabcad.com/library/collection-aluminium-jic-fittings-sae-j514-1) |
| Hose clamps | Spring clamp | on 5 hoses | [GrabCAD](https://grabcad.com/library/metal-hose-spring-clamp-1) |
| Wiring connectors | Deutsch DT06-8S plug | on 2 looms | [GrabCAD](https://grabcad.com/library/deutsch-connectors-dt-series-1) |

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
