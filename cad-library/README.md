# CAD library

Parts a car design may use, each with a licence that lets anyone publish it. A part without one is not taken, whoever made it.

![The parts](preview.png)

| Part | What it is | Size (mm) | Licence |
|---|---|---|---|
| `air-filter-panel-scanimat` | Panel air filter, WIX WA9581 | 200 x 188 x 50 | CC BY 4.0 |
| `half-shaft-artec` | Road-car half shaft with both joints and boots | 630 long, 103 across | CC BY 4.0 |
| `seat-bucket-peel3d` | Padded bucket seat with headrest | 651 long, 545 wide, 927 high | CC BY 4.0 |
| `steering-wheel-peel3d` | Round four-spoke steering wheel | 346 across, 93 deep | CC BY 4.0 |
| `wheel-tyre-16in-archive-robg` | 16 in wheel with a narrow tyre, from a Shell Eco-marathon car | 567 across, 86 wide | CC BY 4.0 |

All five are scans of real parts. None is the part on the reference car, and none has been tried in it.

| File | What it holds |
|---|---|
| `library.json` | each part's file, axes and origin, size, volume, limits and licence. The list to read |
| `parts/` | one closed solid for each part, as binary STL in mm, x forward, y left, z up |
| `CREDITS.md` | the credit each licence asks for. Keep it with any copy of the parts |
| `sources.json` | where each part comes from, written by hand |
| `build.py` | downloads the sources, cleans them and writes the files above |
| `check.py` | the gate: run by `python3 -m pytest` |

`errorMm` is how far the simplified surface is from the full one. It is not the scanner's own error, which is not known.

## Adding a part

1. Check that the licence is CC0, CC BY, CC BY-SA or our own MIT, and that whoever gave it made the model or the scan.
2. Add it to `sources.json`. If the download needs a login, put the file in `raw/` as `raw/<part>.<ext>` and leave `download` out.
3. Add a recipe to `build.py` if none fits, run `python3 cad-library/build.py <part>`, and look at `preview.png`.

`check.py` refuses a part with another licence, an incomplete credit, an open surface or a wrong size, and any file in `parts/` that
`library.json` does not list. It cannot tell whether a licence was given by the right person: `rights` says how that was judged.

## Scans not in the library

Found on 2026-12-31. The first group can be redistributed (CC BY 4.0) but Sketchfab gives the file only after a login.

| Scan | Why it is not in |
|---|---|
| [Throttle body](https://sketchfab.com/3d-models/fc21ad2c9d8748789c50b43946b71727), Scanology | needs a login |
| [Brake caliper](https://sketchfab.com/3d-models/45d2ce18e9a747159cdf4c79e5366e96), Creality | needs a login |
| [Mazda RX-8 brake caliper](https://sketchfab.com/3d-models/99d0c89d5ded49108ff17c50bfbfa508), modception | needs a login |
| [14 x 5.5 in Miata wheel](https://sketchfab.com/3d-models/b584bd4797a74d47b29bb0a685c95e48), SYBA garage | needs a login |
| [Quad bike wheel and tyre](https://sketchfab.com/3d-models/718b72aeb01f4079b9eecede78e7ef5d), emcderm | needs a login |
| [Coilover damper](https://sketchfab.com/3d-models/71330daf7f0d4785a9291f7194bcee3c), yan555 | needs a login; little detail |
| [Car battery](https://sketchfab.com/3d-models/668060da52e549a88f574025961cbb50), Ele.G | needs a login; large for this car |
| [Bosch Digifant ECU](https://sketchfab.com/3d-models/007363d8220a4202ba8a7b8bef2be138), nameiz | needs a login; scanned with the table under it |
| [Steering rack](https://www.artec3d.com/3d-models/mechanical-steering-rack), Artec 3D | shown only: no licence and no download |
| [Motorcycle engine](https://www.artec3d.com/3d-models/motorcycle-engine-hd), Artec 3D | CC BY 4.0, but the cylinder heads are off |
| [Brake master cylinder](https://sketchfab.com/3d-models/1d331c9876c846f0a1c6a4d7ad8e9b47), Antonio36996 | CC BY 4.0, but the scan is torn through and stuck to the ground |
| [Six-stud truck rim](https://www.artec3d.com/3d-models/car-rim), Artec 3D | CC BY 4.0, but too large |
