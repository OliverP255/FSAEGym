# Design inputs

Competition: Formula SAE (see `event.md`). Powertrain: IC. No previous car. Design work only;
assume all facilities and skills are available. Suppliers: US. Prices in USD, before tax and shipping.

**Rule for the design stage:** once the budget is given, use only data in this folder.
Estimates are allowed, and must be marked as estimates.

| file | contents |
|---|---|
| `event.md` | event, registration status, fee, dates |
| `engines.csv` | the three engines, with mass, size, output, gear ratios and measured torque curves (`estimate_basis` says what is estimated) |
| `wheels_tyres.csv` | tyres and rims |
| `tubes.csv` | tube stock (price and mass per metre) |
| `components.csv` | every other part and cost line, by `category` |
| `estimates_design.csv` | drivers, vehicle and suspension starting values, each with an id |
| `materials.csv` | steel properties |
| `rules/` (not in the repository) | the Formula SAE Rules 2027 Version 1.0 (1 Sept 2026) as PDF and text, downloaded 2026-11-27 from fsaeonline.com Document Resources. Download it from there; the PDF is the authority. The repository's extract of the design rules is `rules/fsae-2027-design-rules.md`. |
| `cad/` (not in the repository) | manufacturer CAD for some parts; licence terms not reviewed, so it is not redistributed (`cad/SOURCES.md` lists the sources) |

Columns shared by the supplier files (`engines`, `wheels_tyres`, `tubes`, `components`):

- `tier`: `low`, `medium` or `high`. Each category (`category` in `components.csv`, `type` in
  `wheels_tyres.csv`, `od_mm` × `wall_mm` in `tubes.csv`; `engines.csv` is one category) has exactly one row per tier. Pick one tier per
  category. Where one part suits several tiers, it appears once per tier. A `0` price row means the
  cost is covered elsewhere or the item is left out at that tier.
  Tiers can be mixed, but check fit: rims must match the tyre rim diameter, the low rims need the
  low wheel centre, the high dampers need the high springs, and the only wet tyre is 13 in.
- `qty_per_car`: number needed (not in `engines.csv` or `tubes.csv`).
- All prices checked 2026-11-26 or 27. Engines are used; other parts new unless the item says used.
- `primary_ratio`, `gear_ratios` (`engines.csv`): the engine's own gearbox, first gear first. Multiply both by rear sprocket
  teeth / front sprocket teeth for the overall ratio.
- `front_sprocket_teeth` (`engines.csv`): the sizes sold to fit the engine's output shaft with 520 chain. Any whole number
  of rear teeth in the range in the differential's `key_dimensions` (`components.csv`) can be bought.
- `torque_curve_rpm`, `torque_curve_nm`: a measured full-throttle curve, in Nm at engine speed.
  `torque_curve_restrictor` says whether the 20 mm restrictor was fitted. Curves without it are too high for a Formula SAE
  car, so do not compare them with one that has it. `torque_curve_measured_at` is where the torque was measured;
  a rear wheel curve already includes driveline losses, so divide it by `E-REFF` to get torque at the engine.
- `rig_mu_y`, `rig_mu_x` (`wheels_tyres.csv`): peak cornering and longitudinal friction coefficient on a test machine at
  667 N of load, 12 psi and no camber, on a rim `test_rim_width_in` wide. `rig_mu_y_per_kn`, `rig_mu_x_per_kn`: change
  for each extra 1000 N (tested from about 220 to 1110 N). Blank means not tested.
  Grip on the road is lower: grip = `E-ROAD` × (`rig_mu` + `rig_mu_per_kn` × (load in N − 667) / 1000).
- `meets_sizes` (`tubes.csv`): the F.3.4.1 sizes the tube meets.

Engine, damper, differential, master cylinder and tyre CAD: community models in `cad/` (untracked, sources in `cad/SOURCES.md`); the engine mounts there are not measured on the bought unit.
Not held: US shipping quotes, rear sprocket sizes for the used ATV differential, restricted torque curves for the CBR600F4i and CRF450R, tyre rolling resistance, braking and acceleration grip of the 16.0x7.5-10 tyre.

Dates are YYYY-MM-DD. Blank means unknown. No personal contact details or account numbers.

## Tyre grip data

Tests by Calspan for the FSAE Tire Test Consortium (FSAE TTC), Round 9, January 2022. The consortium's data is for
members and is not in this repository. The figures come from Magic Formula fits to it published in
[MLP-MF-FSAE-Tire-Model](https://github.com/noahemery/MLP-MF-FSAE-Tire-Model) (`tire_predict.py`, read 2026-12-29).
Its reported fit error is 3 to 5% for cornering and 6 to 8% for longitudinal grip. For the 16.0x7.5-10 tyre a separate fit,
[TeR-Tire](https://github.com/calico21/TeR-Tire), gives the same cornering grip within 1% at 667 N.
`E-ROAD` is from the consortium's [Round 5 guide](https://www.millikenresearch.com/Contents_Round5.pdf).

## Engine data

Read 2026-12-29. Curves marked "read from the chart" are accurate to about 1 Nm.

| engine | gear ratios | torque curve |
|---|---|---|
| CBR600F4i | [Torquepedia](https://www.torquepedia.com/honda/cbr600f4i/2001), 2001 model. It gives 4th as 1.428; 1.421 is from [Motorcyclespecs](https://www.motorcyclespecs.co.za/model/Honda/honda_cbr600f4_01.html) | Read from the chart (figure 4.2) in [Pereira 2009](https://utpedia.utp.edu.my/id/eprint/8928/), who does not say where it was measured or whether a restrictor was fitted. Its 71 kW peak is too high for a restricted engine, so it is taken as the standard one |
| CBR600RR | Honda's 2024 owner's manual, as quoted by a web search (the file could not be opened) | Student car tested 2014-12-14, table in figure 16 of [Mukkamala and others 2015](https://www.ripublication.com/ijaer10/ijaerv10n17_164.pdf). The engine's model year is not given. The paper does not say outright that the restrictor was fitted; it is assumed because the car was built to the rules |
| CRF450R | [Honda's 2022 owner's manual](https://www.manualslib.com/manual/2423458/Honda-Crf450r-2022.html?page=78) | Standard 2023 motorcycle, no restrictor, read from the chart in [Dirt Rider's test](https://www.dirtrider.com/tests/honda-crf450r-dyno-test-2023/) |

A related engine with race parts, the CRF450X in Oregon State's 2013 car, peaked at about 38 Nm near 8,200 rpm on
gasoline ([Duncan 2014](https://ir.library.oregonstate.edu/downloads/z603r084m), figure 10).

## Sprocket data

Read 2026-12-29. These are the sizes on sale, not a recommended ratio.

- Front, CBR600F4i and CBR600RR: [JT JTF1269](https://www.jtsprockets.com/catalogue/sprocket/JTF1269/), 14 to 17 teeth;
  it lists 16 for both motorcycles. A [seller's page](https://www.ohamotorsport.com/jt-front-sprocket---honda-cbr600rr-2007-2026---520-pitch-63642-p.asp) gives the 520 pitch.
- Front, CRF450R: [JT JTF284](https://www.jtsprockets.com/catalogue/sprocket/JTF284/), 12 to 15 teeth; it lists 13 for the 2021-26 motorcycle.
- Rear, TRE MK2: [Taylor Race's own sprocket](https://www.taylor-race.com/products/tre-mk2-520-chain), every size from 36 to 54 teeth,
  USD 71 to 87 in one piece or USD 76 to 92 split.
- Rear, TRE MK4: the same sprocket, because the [FSAE version](https://www.taylor-race.com/products/mk4-tre-quaife-atb-chain-drive-differential-for-fsae-and-firman-rfr-f1000)
  has the same bolt pattern. The sprocket's page names only the MK2 and MK3, so confirm it when ordering.

The rear sprocket is not included in the differential's price. Whether a `sprockets and chain` row covers it is not known.
