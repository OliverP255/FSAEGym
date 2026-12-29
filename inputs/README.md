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
- `torque_curve_rpm`, `torque_curve_nm`: full-throttle torque with the 20 mm restrictor, for every engine, in Nm at engine
  speed. `torque_curve_basis` is `measured` or `estimate` (`E-RESTR`). All are at the rear wheel (`torque_curve_at`), so
  they include driveline losses: divide by `E-REFF` to get torque at the engine.
- `restricted_power_kw`, `restricted_torque_nm`: the peaks of that curve, at the engine.
- `rig_mu_y`, `rig_mu_x` (`wheels_tyres.csv`): peak cornering and longitudinal friction coefficient on a test machine at
  667 N of load, 12 psi and no camber, on a rim `test_rim_width_in` wide. `rig_mu_y_per_kn`, `rig_mu_x_per_kn`: change
  for each extra 1000 N (tested from about 220 to 1110 N).
  Grip on the road is lower: grip = `E-ROAD` × (`rig_mu` + `rig_mu_per_kn` × (load in N − 667) / 1000).
- `meets_sizes` (`tubes.csv`): the F.3.4.1 sizes the tube meets.

Engine, damper, differential, master cylinder and tyre CAD: community models in `cad/` (untracked, sources in `cad/SOURCES.md`); the engine mounts there are not measured on the bought unit.
Not held: US shipping quotes, rear sprocket sizes for the used ATV differential, measured restricted torque curves for the CBR600F4i and CRF450R, tyre rolling resistance.

Dates are YYYY-MM-DD. Blank means unknown. No personal contact details or account numbers.

## Tyre grip data

Tests by Calspan for the FSAE Tire Test Consortium (FSAE TTC), Round 9, January 2022. The consortium's data is for
members and is not in this repository. The figures come from Magic Formula fits to it published in
[MLP-MF-FSAE-Tire-Model](https://github.com/noahemery/MLP-MF-FSAE-Tire-Model) (`tire_predict.py`, read 2026-12-29).
Its reported fit error is 3 to 5% for cornering and 6 to 8% for longitudinal grip.
Only tyres tested in both directions are listed. 16-inch tyres are left out: the consortium could not run drive or brake
tests on them, because the adapter they needed could not carry drive torque
([scutracing-VDToolbox](https://github.com/xuzhuohan0418/scutracing-VDToolbox)).
`E-ROAD` is from the consortium's [Round 5 guide](https://www.millikenresearch.com/Contents_Round5.pdf).

## Engine data

Read 2026-12-29. Curves marked "read from the chart" are accurate to about 1 Nm.

| engine | gear ratios | torque curve |
|---|---|---|
| CBR600F4i | [Torquepedia](https://www.torquepedia.com/honda/cbr600f4i/2001), 2001 model. It gives 4th as 1.428; 1.421 is from [Motorcyclespecs](https://www.motorcyclespecs.co.za/model/Honda/honda_cbr600f4_01.html) | Estimate from the unrestricted curve in [Pereira 2009](https://utpedia.utp.edu.my/id/eprint/8928/), figure 4.2. He does not say where it was measured; it is taken as rear wheel because its 71 kW peak is 87% of Honda's claim |
| CBR600RR | Honda's 2024 owner's manual, as quoted by a web search (the file could not be opened) | Measured on a student car with the 20 mm restrictor: [Sun Devil Motorsports](https://github.com/NIXELFi/helios/tree/main/physics_findings/references/dyno), `sdm25-team-dyno.csv`, chassis dynamometer. Points below 7000 rpm are left out because the team doubts them. The test stopped at 12500 rpm |
| CRF450R | [Honda's 2022 owner's manual](https://www.manualslib.com/manual/2423458/Honda-Crf450r-2022.html?page=78) | Estimate from the unrestricted rear wheel curve of a 2023 motorcycle in [Dirt Rider's test](https://www.dirtrider.com/tests/honda-crf450r-dyno-test-2023/) |

**How the estimates are made (`E-RESTR`).** Air flow through a 20 mm throat (discharge coefficient 0.97, diffuser recovering 80%
of the pressure drop) into a 3 L plenum is followed through the engine cycle, with each cylinder drawing air for 240 degrees.
Torque falls with the air trapped, after allowing for friction. The thermal efficiency, 0.285, is the one fitted value.
It was fitted to three restricted 600 cc engines: the team's two CBR600RR cars and a Yamaha R6 at
[Queen's University Belfast](https://pureadmin.qub.ac.uk/ws/files/199557215/06SETC_173_Draft_Paper_submitted.pdf).

**How accurate they are.** The typical (rms) error on those engines is 11%. For an engine left out of the fit it was 3%, 12 to 28% and
17 to 20%. Real cars vary as much: the team's two, with the same engine and restrictor, differ by about 20% at 10600 rpm.
No restricted 450 cc single was found to test the CRF450R estimate against.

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
