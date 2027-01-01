# FSAE 2027 rules not fully formalised in Lean

This page covers a combustion (IC) car with no wings or other Aerodynamic Devices. It leaves out, and does not count, 324 rules that apply only to electric cars and 15 that apply only to Aerodynamic Devices. It also leaves out 69 rules in the car design sections that set no requirement: definitions, permissions, pointers to other rules, and matters for the officials.

**Every rule in the car design sections is Full; the rulebook as a whole is not.** Of the 990 lowest-level numbered rules that remain, 511 are fully formalised: all 510 in the car design sections, and the tilt test of IN.11.2.2. The other 479 are in the sections on administration, submissions, inspection procedure and the events, and have no check.

This page says where a Full label is weakest, and what has no check. For what is checked, and how each rule is read, see [rules-covered.md](rules-covered.md). For each rule word for word with its label, see [rule-status/](rule-status/). It says nothing about whether any design meets the rules.

## What the words mean

| Word | Meaning |
|---|---|
| Full | Every part of the rule that is about the design is decided by a Lean check from the design files. It can pass and it can fail. Parts that are not about the design, such as conduct at the event or an official's decision, are exempt: a rule can be Full without a check of them, and a rule that is only about them is Full. |
| Partial | A Lean check decides part of the rule, or only some designs, or can only pass. |
| Declared only | The check fails if the design file admits a breach. It never passes, so the rule still needs evidence. |
| Not formalised | Nothing is decided. |

Every check trusts the design files: a declared bolt grade or material is taken as true. This matters most for the 372 Full rules that `details-check` decides, alone or with another checker, because it reads most of its facts from a details file ([car-details.md](car-details.md)). If a fact is missing there, the rule is undetermined. Every check has a Lean proof that it compares what its reading says, but a few of the numbers compared are worked out by code that is tested, not proved (section 1). That the reading matches the rulebook is a human judgement.

## Counts

One rule is one lowest-level number in `inputs/rules/FSAE_Rules_2027_V1.txt`, with its lettered parts.

| Section | Rules | Full | Partial | Declared only | Not formalised |
|---|--:|--:|--:|--:|--:|
| V: Vehicle requirements | 36 | 36 | 0 | 0 | 0 |
| F: Chassis and structural | 178 | 178 | 0 | 0 | 0 |
| T: Technical aspects | 161 | 161 | 0 | 0 | 0 |
| VE: Vehicle and driver equipment | 28 | 28 | 0 | 0 | 0 |
| IC: Internal combustion engine vehicles | 107 | 107 | 0 | 0 | 0 |
| **Car design sections** | **510** | **510** | **0** | **0** | **0** |

| Other section | Rules | State |
|---|--:|---|
| IN: Technical inspection | 77 | Only the tilt test (IN.11.2.2), in full; see below |
| GR: General regulations | 73 | None checked. Administration, conduct and eligibility |
| AD: Administrative regulations | 38 | None checked. Registration and officials |
| PS: Pre-competition submissions | 26 | None checked. Documents and deadlines |
| S: Static events | 94 | None checked. Presentation, cost and design judging |
| D: Dynamic events | 172 | None checked. Driving events and scoring |
| **Total** | **480** | |

The other sections were not sorted this way, so their counts may include rules that set no requirement.

## 1. Where a Full label is weakest

A Full label says that Lean decides the rule from the design files. It does not say that the files are true, or that the reading is the one an official would take.

**Measured facts, not geometry.** Most of the rules that were Partial or Declared only until now are decided from a details file: a length, a load, a material or a count that someone measured or chose. The checks ask for facts that can be measured again, not for "this rule is met". A wrong value gives a wrong answer.

**Lists that must be complete.** A check of "every joint" or "every hole" covers the ones in the file. Lean refuses an answer if the section is missing, and some lists must hold named entries or at least as many as the frame shows, but it cannot see a part that nobody listed.

**The cockpit templates (T.1.1 and T.1.2).** Lean searches for a way through between the listed obstacles, moving the template only as the rules let it. The proof covers the comparison with the depth or distance the rule asks for. That the search finds a way exactly when there is one is argued in `Fsae/Rules/Details/Measures.lean` and tested against a separate brute-force search on 180 random cockpits, not proved. Each obstacle is a box. `layout-check` still has its own proved check, which can only pass.

**Other numbers worked out first.** The same holds for ground clearance (V.1.4.1), the shape of the steering wheel's rim (V.3.3.4, IC.9.4.2), how near a brace is to the top of its hoop (F.5.9.4, F.6.3.4), and two totals (V.3.2.5, F.8.7.1): the comparison is proved and the calculation is tested.

**Ground clearance (V.1.4.1).** The drops of the body in braking, acceleration, cornering and bump are given, not simulated. Lean works out the clearance that is left.

**Words with no number.** The rulebook says "near", "approximately", "prominent" or "secure" in some rules. The check reads each as a number, and the reading says so. The pages in [rule-status/](rule-status/) list them under "Numbers the rulebook does not give". An official may read them differently.

## 2. Parts of section V that are not numbered rules

The opening text of V.1 (open wheeled, open cockpit, formula style body) is only partly checked: the file format needs four wheels, and nothing checks the cockpit or body style.

## 3. Inspection tests that bear on the car

The rest of IN is procedure.

| Rule | Test | State |
|---|---|---|
| IN.7 | Driver Template | Through F.5.6.4 |
| IN.8 | Cockpit templates | Through T.1.1 and T.1.2 |
| IN.9.1 | Driver clearance | Through F.5.6.4, T.2.8.6 and T.2.5 to T.2.7, on measured values for each driver |
| IN.9.2 | Driver egress time | Not formalised |
| IN.11.2.1 | No fluid leaks when tilted | Through T.5.5.2, for the 45° tilt |
| IN.11.2.2 | No roll at 60° | Full, as V.1.3.1 |
| IN.12 | Noise and switches | The sound limits, through IC.7.5.1, on a declared measured level |
| IN.14 | Brake test | Not formalised; T.3.1.2 compares brake torque with grip |

## 4. Full rules with no check

24 of the 510 have no check, because nothing in them is about the design:

| Rules | What they ask for |
|---|---|
| F.2.2.1, F.2.2.2, F.2.5, F.4.1.1, F.4.1.2, F.4.1.4, F.5.5.2, F.8.5.1, F.8.8.1, F.8.8.3, F.8.8.4 | documents in the SES, its approval, and a car built as it says |
| IC.4.2.1, IC.4.2.2, IC.4.2.3, IC.4.2.4, IC.4.3.1, IC.4.3.2 | the ETC forms and their approval |
| T.2.2.4, T.8.3.3, VE.3.1.1, IC.9.1.2 | the condition of parts, spares, and a demonstration, at Technical Inspection |
| V.4.3.3 | not changing tyre sets after inspection |
| VE.2.5.2 | approval of camera installations; the check there is only of whether there is a mount |
| IC.5.1.1 | running on the fuel provided |

Some Full rules have a part that is exempt. The pages in [rule-status/](rule-status/) name each one.

## How this was made

Each rule in V, F, T, VE and IC was compared by hand with the Lean checks, part by part, and every part about the design has a check that decides it. Tests show each rule of `details-check` both passing and failing. The label is a judgement. This file is not generated, so it needs updating when checks change.
