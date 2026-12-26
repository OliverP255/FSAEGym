# Design inputs

Competition: Formula SAE (see `event.md`). Powertrain: IC. No previous car. Design work only;
assume all facilities and skills are available. Suppliers: US. Prices in USD, before tax and shipping.

**Rule for the design stage:** once the budget is given, use only data in this folder.
Estimates are allowed, and must be marked as estimates.

| file | contents |
|---|---|
| `event.md` | event, registration status, fee, dates |
| `engines.csv` | the three engines, with mass, size and restricted output (estimates, see `estimate_basis`) |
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
- `meets_sizes` (`tubes.csv`): the F.3.4.1 sizes the tube meets.

Engine, damper, differential, master cylinder and tyre CAD: community models in `cad/` (untracked, sources in `cad/SOURCES.md`); the engine mounts there are not measured on the bought unit.
Not held: tyre test data, US shipping quotes.

Dates are YYYY-MM-DD. Blank means unknown. No personal contact details or account numbers.
