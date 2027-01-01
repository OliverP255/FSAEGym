"""details-check on made-up details (details_cars.py) with the reference frame and layout.

Every rule is seen to pass, to fail and to be left undetermined, and every field is seen to matter: each is changed in turn, and some
change of it must move some rule. Limits of the rules are tried at the limit and just past it.
"""

import copy
import json
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

import pytest

from details_cars import CARS, file
from details_limits import LIMITS
from test_layout_frame import frame, layout  # noqa: F401

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CHECK = os.path.join(ROOT, ".lake", "build", "bin", "details-check")
GEOMETRY = ("V.2.1.2", "T.1.3.1")


@pytest.fixture(scope="session")
def cars(frame, layout, tmp_path_factory):  # noqa: F811
    """The reference frame and layout, with the few drawn parts the detail rules read."""
    subprocess.run(["lake", "build", "details-check"], cwd=ROOT, check=True, capture_output=True)
    lay = copy.deepcopy(layout)
    lay["boxes"]["floor"] = {"min": [0, -200, 85], "max": [1400, 200, 87], "role": "floorCloseout"}
    lay["points"]["left shoulder belt"] = {"at": [0, 100, 740], "role": "shoulderBeltAnchor"}
    lay["points"]["right shoulder belt"] = {"at": [0, -100, 740], "role": "shoulderBeltAnchor"}
    lay["points"]["tailpipe"] = {"at": [-600, 200, 300], "role": "exhaustOutlet"}
    lay["boxes"]["muffler"] = {"min": [-600, 150, 250], "max": [-300, 250, 350], "role": "exhaust"}
    lay["boxes"]["steering rack"]["role"] = "steeringRack"
    d = tmp_path_factory.mktemp("details")

    def go(details, frame=frame, layout=lay, wrap=True):
        with tempfile.TemporaryDirectory(dir=d) as t:
            paths = []
            for name, obj in (("d", file(details) if wrap else details), ("l", layout), ("f", frame)):
                paths.append(os.path.join(t, name + ".json"))
                with open(paths[-1], "w") as f:
                    f.write(obj if isinstance(obj, str) else json.dumps(obj))
            p = subprocess.run([CHECK, paths[0], "--layout", paths[1], "--frame", paths[2], "--json"], capture_output=True, text=True, timeout=120)
            return p.returncode, (json.loads(p.stdout) if p.stdout.strip() else None), p.stderr

    go.frame, go.layout, go.dir = frame, lay, d
    return go


def statuses(result):
    code, obj, err = result
    assert obj is not None, err
    return {r["id"]: r["status"] for r in obj["rules"]}


@pytest.fixture(scope="session")
def schema():
    return {s["section"]: s for s in json.loads(subprocess.run([CHECK, "--schema"], capture_output=True, text=True, check=True).stdout)}


@pytest.fixture(scope="session")
def base(cars):
    return {name: statuses(cars(car)) for name, car in CARS.items()}


@pytest.mark.parametrize("name", list(CARS))
def test_a_car_that_meets_the_readings_passes_them(base, name):
    assert {k: v for k, v in base[name].items() if v != "pass" and k not in GEOMETRY} == {}


def test_an_empty_file_decides_only_what_the_drawing_shows(cars):
    s = statuses(cars({}))
    assert {k: v for k, v in s.items() if v != "undetermined"} == {"F.5.7.2": "pass", "F.5.7.7": "pass", "F.8.1.1": "pass", "V.2.1.2": "pass",
                                                                             "F.5.9.4.should": "pass", "F.6.3.4": "pass"}


def changes(value, kind, signed=False):
    """Other values of one field."""
    if kind == "flag":
        return [not value]
    if kind == "number":
        return [0, value / 2, value * 2 + 1, 1000000] + [value - 1] * (value >= 1) + [-1] * signed
    return [w for w in kind if w != value] + ["other"]


def every_change(schema):
    """(car, section, item, field, new value) for every field of the cars; None leaves the field out."""
    done = []
    for car, sections in CARS.items():
        for sect, items in sections.items():
            kinds = {f["name"]: (f["kind"], f["signed"]) for f in schema[sect]["fields"]}
            for i, item in enumerate(items if isinstance(items, list) else [items]):
                if (sect, item) in done:
                    continue
                done.append((sect, item))
                for name in item.keys() & kinds.keys():
                    for new in changes(item[name], *kinds[name]) + [None]:
                        yield car, sect, i, name, new


def batches(schema):
    """Changes of one car whose sections share no rule go in one file, so each move has one cause."""
    left = {}
    for c in every_change(schema):
        left.setdefault(c[0], {}).setdefault(c[1], []).append(c)
    for sects in left.values():
        while sects:
            batch, rules = [], set()
            for s in sorted(sects, key=lambda s: -len(sects[s])):
                if rules.isdisjoint(schema[s]["rules"]):
                    rules |= set(schema[s]["rules"])
                    batch.append(sects[s].pop())
            yield batch
            for s in [s for s in sects if not sects[s]]:
                del sects[s]


def changed(changes):
    sections = json.loads(json.dumps(CARS[changes[0][0]]))   # items that share a Python object come apart
    for _, sect, i, name, new in changes:
        item = sections[sect][i] if isinstance(sections[sect], list) else sections[sect]
        if new is None:
            del item[name]
        else:
            item[name] = new
    return sections


@pytest.fixture(scope="session")
def moved(cars, base, schema):
    """For every change, the rules whose status moved."""
    # nothing here moves the geometry rules, so they are given a drawing they settle at once
    frame = {k: v for k, v in cars.frame.items() if k != "steeringWheel"}   # noqa: F811
    layout = copy.deepcopy(cars.layout)   # noqa: F811
    layout["driver95"]["hips"] = [487.5, -5000]

    def go(batch):
        s = statuses(cars(changed(batch), frame=frame, layout=layout))
        m = {k: v for k, v in s.items() if v != base[batch[0][0]][k] and k not in GEOMETRY}
        assert set(m) <= {r for c in batch for r in schema[c[1]]["rules"]}, batch
        return [(c, {k: v for k, v in m.items() if k in schema[c[1]]["rules"]}) for c in batch]

    with ThreadPoolExecutor(6) as pool:
        return [x for l in pool.map(go, batches(schema)) for x in l]


def test_the_cars_use_every_field(schema):
    used = {(s, k) for car in CARS.values() for s, v in car.items() for item in (v if isinstance(v, list) else [v]) for k in item}
    assert {(s, f["name"]) for s, v in schema.items() for f in v["fields"]} - used == set()


# rules on what is drawn, or on a list being empty: their fails are in tests of their own
FAIL_ELSEWHERE = {"F.5.7.2", "F.5.7.7", "F.8.1.1", "T.4.1", "IC.5.1.3", "F.5.9.4.should", "F.6.3.4", "F.8.4.3", "T.9.2.4"}
# (rule, car, section, item, a breach, what excuses it): these fields only matter once the rest of the rule is broken
EXCUSED = [
    ("T.3.1.8", "plain", "brakeParts", 0, dict(drivetrainShield="none"), dict(inPlaneOfDrivetrain=False)),
    ("T.3.2.3", "plain", "brakeSmallParts", 0, dict(reachIfLooseMm=20), dict(heldByASecondFastener=True)),
    ("IC.4.1.3", "electronic", "electronicThrottle", 0, dict(blipOpeningPercent=100), dict(blipsOnDownshift=False)),
    ("F.5.11.4", "plain", "engineAndSuspensionMounts", 0, dict(heightMm=401), dict(member="engine")),
    ("T.5.2.1", "plain", "finalDriveParts", 0, dict(shield="mesh"), dict(exposed=False)),
    ("T.6.1.7", "plain", "gasSystems", 0, dict(gapToExhaustMm=20), dict(cylinderMaterial="steel")),
    ("F.7.6.2", "composite", "hoopBendsAndNodes", 1, dict(distanceToAttachmentMm=26), dict(aboveMonocoque=True)),
    ("F.7.6.2", "composite", "hoopBendsAndNodes", 1, dict(distanceToAttachmentMm=26), dict(hoop="front")),
    ("F.7.4.2", "composite", "hoopBendsAndNodes", 0, dict(distanceToAttachmentMm=26), dict(topCentre=True)),
    ("T.1.6.1", "plain", "hotParts", 0, dict(insulatedSurfaceC=61), dict(surfaceC=60)),
    ("T.6.2.2", "plain", "hydraulicPartsNotBrakes", 0, dict(shieldThicknessMm=0.9), dict(pressureKPa=2099)),
    ("F.7.2.3", "composite", "monocoqueBulkhead", 0, dict(perimeterShearNPerMm=300), dict(supportsAntiIntrusionPlate=False)),
    ("F.7.1.4", "composite", "monocoqueZones", 0, dict(inspectionHoleMm=0), dict(verticalSideImpact=True)),
    ("T.4.2.3", "electronic", "pedalSensorPairs", 0, dict(slopeDifference=0), dict(offsetDifferenceV=0.5)),
    ("F.4.3.1", "composite", "plySchedules", 0, dict(unidirectionalPliesOutermost=1), dict(unidirectionalPlies=0)),
    ("T.4.2.6", "electronic", "throttlePlausibility", 0, dict(pedalVoteLimitPercent=11), dict(votesWithTwoPedalSensors=False)),
    ("IC.4.4.5", "electronic", "throttlePlausibility", 0, dict(throttleVoteLimitPercent=11), dict(votesWithTwoThrottleSensors=False)),
    ("VE.1.5.1", "plain", "transponder", 0, dict(wiredToSupply=False), dict(needsPower=False)),
    ("V.3.2.9", "plain", "sphericalJoints", 2, dict(captureOutsideMm=16), dict(system="suspension")),
    ("V.2.2", "plain", "visibility", 0, dict(mirrorMount="suction"), dict(mirrorsNeeded=False)),
    ("F.3.4.3", "plain", "weldedReinforcements", 0, dict(endsWelded=1), dict(kind="patch")),
]


def test_every_rule_can_fail_and_be_undetermined(base, moved):
    failed = {k for _, m in moved for k, v in m.items() if v in ("fail", "warning")}
    unsure = {k for _, m in moved for k, v in m.items() if v == "undetermined"}
    rules = set(base["plain"]) - set(GEOMETRY)
    assert rules - failed <= FAIL_ELSEWHERE, rules - failed - FAIL_ELSEWHERE
    assert rules - unsure <= FAIL_ELSEWHERE, rules - unsure - FAIL_ELSEWHERE


def test_every_field_matters(moved):
    fields = {}
    for (car, sect, _, name, _), m in moved:
        fields.setdefault((sect, name), set()).update(m)
    idle = {k for k, v in fields.items() if not v}
    elsewhere = {(e[2], k) for e in EXCUSED for k in e[5]}
    assert idle - elsewhere == {(s, f) for s, f in idle if s in ("frontHoopPieceJoints", "frontHoopInspectionHole", "bulkheadOutline")}


@pytest.mark.parametrize("rule,car,sect,i,breach,excuse", EXCUSED, ids=[f"{e[0]}-{next(iter(e[5]))}" for e in EXCUSED])
def test_an_excuse_lifts_a_breach(cars, rule, car, sect, i, breach, excuse):
    def go(**new):
        sections = json.loads(json.dumps(CARS[car]))
        (sections[sect][i] if isinstance(sections[sect], list) else sections[sect]).update(new)
        return statuses(cars(sections))[rule]
    assert go(**breach) == "fail" and go(**breach, **excuse) == "pass"


def test_a_front_hoop_in_two_pieces(cars):
    """F.5.7.2 and F.5.7.7 read the frame file; the details matter once the hoop is two members, or not steel."""
    f = copy.deepcopy(cars.frame)
    hoop = next(m for m in f["members"] if m["role"] == "frontHoop")
    assert len(hoop["segments"]) > 1
    second = dict(copy.deepcopy(hoop), id="FH-second", segments=hoop["segments"][1:])
    hoop["segments"] = hoop["segments"][:1]
    f["members"].append(second)

    def go(rule, **sections):
        return statuses(cars(sections, frame=f))[rule]
    joint = CARS["plain"]["frontHoopPieceJoints"][0]
    assert go("F.5.7.2") == "undetermined" and go("F.5.7.2", frontHoopPieceJoints=[joint]) == "pass"
    for change in (dict(attachment="bolted"), dict(bracingTubes=0), dict(bracedOnBothSidesByTriangles=False)):
        assert go("F.5.7.2", frontHoopPieceJoints=[dict(joint, **change)]) == "fail"
    assert go("F.5.7.2", frontHoopPieceJoints=[]) == "fail"
    assert go("F.5.7.7") == "pass"
    second["material"] = "aluminum"
    assert go("F.5.7.7") == "undetermined"
    for hole, status in ((dict(diameterMm=4, place="reachable"), "pass"), (dict(diameterMm=3, place="reachable"), "fail"), (dict(diameterMm=4, place="covered"), "fail")):
        assert go("F.5.7.7", frontHoopInspectionHole=hole) == status


def test_the_attenuator_and_plate_are_drawn(cars):
    """F.8.1.1"""
    def go(**boxes):
        lay = copy.deepcopy(cars.layout)
        for role, change in boxes.items():
            name = next(k for k, b in lay["boxes"].items() if b.get("role") == role)
            if change is None:
                del lay["boxes"][name]
            else:
                b = lay["boxes"][name]
                b["min"][0] += change
                b["max"][0] += change
        return statuses(cars({}, layout=lay))["F.8.1.1"]
    assert go() == "pass" and go(impactAttenuator=None) == "fail" and go(antiIntrusionPlate=None) == "fail"
    assert go(impactAttenuator=-300) == "fail" and go(antiIntrusionPlate=-100) == "fail"


def test_a_missing_field_never_fails_a_rule(moved):
    assert [c for c, m in moved if c[4] is None and "fail" in m.values()] == []


# (rule, car, section, item, field, a value just past the rule's limit); the cars themselves are at the limit
PAST = [
    ("F.3.4.2", "plain", "steelProperties", 0, "yieldMPa", 306), ("F.5.1.2", "plain", "chassisTypeJoints", 0, "strengthAnyDirectionN", 29999),
    ("F.5.1.2", "plain", "chassisTypeJoints", 0, "boltGrade", 8.7), ("F.5.6.6", "plain", "templatePlacement", 0, "hipCentreToPedalFaceMm", 914.9),
    ("F.5.6.6", "plain", "templatePlacement", 0, "headCircleToHeadRestraintMm", 25.1),
    ("F.5.12.1", "plain", "boltedBraceJoints", 0, "edgeDistanceMm", 14.9), ("F.5.12.3", "plain", "boltedBraceJoints", 0, "lugThicknessMm", 4.49),
    ("F.5.12.3", "plain", "boltedBraceJoints", 0, "lugWidthMm", 24.9), ("F.5.12.4", "plain", "boltedBraceJoints", 0, "capThicknessMm", 4.49),
    ("F.5.12.5", "plain", "boltedBraceJoints", 0, "boltGrade", 9.7), ("F.5.12.5", "plain", "boltedBraceJoints", 0, "boltDiameterMm", 9.9),
    ("F.5.12.6", "plain", "boltedBraceJoints", 1, "sleeveLengthMm", 74.9), ("F.5.12.6", "plain", "boltedBraceJoints", 1, "sleeveShorterSideMm", 37.4),
    ("F.5.12.6", "plain", "boltedBraceJoints", 1, "sleeveWallMm", 1.99), ("F.5.12.7", "plain", "boltedBraceJoints", 1, "boltDiameterMm", 6.34),
    ("F.5.12.7", "plain", "boltedBraceJoints", 1, "boltGrade", 7.9), ("F.5.13.1", "plain", "boltedBraceJoints", 1, "boltDiameterMm", 7.93),
    ("F.5.13.2", "plain", "bracingPlates", 0, "thicknessMm", 1.99), ("F.5.16", "plain", "componentProtection", 0, "wallMm", 1.19),
    ("F.5.16", "plain", "componentProtection", 0, "areaMm2", 90.9), ("T.2.4.2", "plain", "beltGuides", 0, "inertiaMm4", 8508),
    ("F.8.5.5", "third", "impactAttenuator", 0, "bolts", 7), ("F.8.5.5", "third", "impactAttenuator", 0, "leastBoltSpacingMm", 49.9),
    ("F.8.5.5", "third", "impactAttenuator", 0, "tearoutN", 14999), ("F.8.6.2", "plain", "frontBodyworkMounts", 0, "tabAheadOfPlateMm", 25.1),
    ("F.8.7.3", "plain", "impactAttenuator", 0, "peakForceN", 111721),
    ("F.8.4.2", "composite", "impactAttenuator", 0, "lengthMm", 199), ("F.8.4.2", "composite", "impactAttenuator", 0, "leastHeightInFirst200Mm", 99),
    ("F.8.5.4", "composite", "impactAttenuator", 0, "shortestWeldMm", 25), ("F.8.8.2", "composite", "impactAttenuator", 0, "averageG", 20.01),
    ("F.8.8.2", "composite", "impactAttenuator", 0, "peakG", 40.01), ("F.8.8.2", "composite", "impactAttenuator", 0, "energyJ", 7350),
    ("F.8.8.6", "composite", "impactAttenuator", 0, "platePermanentDeflectionMm", 25.1), ("F.8.8.8", "composite", "impactAttenuator", 0, "rawPeakG", 40),
    ("F.8.3.1", "composite", "antiIntrusionPlate", 0, "strengthN", 119999), ("F.4.2.2", "composite", "laminateTests", 0, "panelWidthMm", 200),
    ("F.4.2.2", "composite", "laminateTests", 0, "thinnestCoreUsedMm", 9.9), ("F.4.2.2", "composite", "laminateTests", 0, "deflectionUsedMm", 50.1),
    ("F.4.2.3", "composite", "comparisonTest", 0, "derivedModulusMPa", 169999), ("F.4.2.5", "composite", "perimeterShearTests", 0, "greatestForceN", 3999),
    ("F.4.2.5", "composite", "perimeterShearTests", 1, "greatestForceN", 7499), ("F.4.3.4", "composite", "plySchedules", 0, "weakestDirectionRatio", 0.49),
    ("F.7.2.2", "composite", "monocoqueBulkhead", 0, "sectionLegMm", 25.1), ("F.7.2.3", "composite", "monocoqueBulkhead", 0, "perimeterShearNPerMm", 315),
    ("F.7.3.3", "composite", "monocoqueBulkheadSupport", 0, "perimeterShearN", 3999), ("F.7.5.1", "composite", "monocoqueSideImpact", 0, "zoneHeightMm", 289.9),
    ("F.7.5.5", "composite", "monocoqueSideImpact", 0, "perimeterShearN", 7499), ("F.7.8.1", "composite", "monocoqueAttachments", 0, "strengthAnyDirectionN", 44999),
    ("F.7.7", "composite", "monocoqueAttachments", 2, "boltDiameterMm", 9.5), ("F.7.8.6", "composite", "monocoqueAttachments", 0, "edgeDistanceMm", 11.9),
    ("F.7.9.1", "composite", "harnessInMonocoque", 0, "distanceToOtherBeltMountMm", 124.9), ("F.7.9.2", "composite", "harnessInMonocoque", 1, "testAngleDeg", 49),
    ("V.2.2", "plain", "visibility", 0, "fieldOfVisionLeftDeg", 99.9), ("T.1.6.1", "plain", "hotParts", 0, "insulatedSurfaceC", 60.1),
    ("T.5.2.8", "plain", "beltDrives", 0, "shieldWidthMm", 33.9), ("T.5.2.8", "plain", "beltDrives", 0, "shieldThicknessMm", 2.99),
    ("T.4.2.4", "electronic", "throttlePlausibility", 0, "pedalSensorLimitPercent", 10.1), ("T.4.2.5", "electronic", "throttlePlausibility", 0, "pedalSensorDelayMs", 101),
    ("T.4.2.3", "electronic", "pedalSensorPairs", 0, "leastDifferenceAbove10Percent", 9.9), ("T.4.3.3", "electronic", "brakeSensors", 0, "failureDelayMs", 101),
    ("T.6.1.4", "plain", "gasSystems", 0, "reliefPressureBar", 300), ("T.6.1.7", "plain", "gasSystems", 0, "gapToExhaustMm", 24.9),
    ("T.6.1.8", "plain", "gasSystems", 0, "topMm", 740), ("T.6.1.10", "plain", "gasSystems", 0, "shieldThicknessMm", 0.99),
    ("IC.1.1.1", "plain", "powertrain", 0, "totalDisplacementCc", 710.1), ("IC.4.4.4", "electronic", "throttlePlausibility", 0, "throttleSensorDelayMs", 101),
    ("IC.4.7.1", "electronic", "throttlePlausibility", 0, "brakingThrottleDelayMs", 1001), ("IC.4.8.4", "electronic", "brakePlausibilityDevice", 0, "throttleLimitPercent", 10.1),
    ("IC.4.8.4", "electronic", "brakePlausibilityDevice", 0, "brakeSignalLossMs", 101), ("IC.6.2.2", "electronic", "fuelLineRuns", 1, "greatestFasteningPitchMm", 100.1),
    ("IC.7.5.1", "plain", "sound", 0, "idleDbc", 103.1), ("IC.7.5.1", "plain", "sound", 0, "greatestDbc", 110.1), ("IC.7.5.1", "plain", "sound", 0, "measuredUpToRpm", 10999),
]


@pytest.mark.parametrize("rule,car,sect,i,name,value", PAST, ids=[f"{p[0]}-{p[4]}" for p in PAST])
def test_just_past_the_limit_fails(cars, base, rule, car, sect, i, name, value):
    sections = copy.deepcopy(CARS[car])
    item = sections[sect][i] if isinstance(sections[sect], list) else sections[sect]
    assert name in item and base[car][rule] == "pass"
    item[name] = value
    assert statuses(cars(sections))[rule] == "fail"


def test_just_past_every_other_limit_fails(cars, base, schema):
    """The same for details_limits.py; changes whose sections share no rule go in one file."""
    packs = []
    for c in LIMITS:
        rules = set(schema[c[2]]["rules"])
        for car, used, pack in packs:
            if car == c[1] and used.isdisjoint(rules):
                used |= rules
                pack.append(c)
                break
        else:
            packs.append((c[1], rules, [c]))

    def go(p):
        sections = json.loads(json.dumps(CARS[p[0]]))
        for _, _, sect, i, name, value in p[2]:
            (sections[sect][i] if isinstance(sections[sect], list) else sections[sect])[name] = value
        s = statuses(cars(sections))
        return [c for c in p[2] if (base[p[0]][c[0]], s[c[0]]) not in (("pass", "fail"), ("pass", "warning"))]
    with ThreadPoolExecutor(6) as pool:
        assert [c for l in pool.map(go, packs) for c in l] == []


def with_section(car, **sections):
    return dict(copy.deepcopy(CARS[car]), **sections)


@pytest.mark.parametrize("sections,rule,status", [
    # an empty list says the car has none
    (dict(gasSystems=[]), "T.6.1.1", "pass"), (dict(hydraulicPartsNotBrakes=[]), "T.6.2.1", "pass"), (dict(boltedBraceJoints=[]), "F.5.12.3", "pass"),
    # but it is no answer to a rule that asks for the thing
    (dict(structuralWelds=[]), "F.3.4.4", "fail"), (dict(engines=[]), "IC.1.1.1", "fail"), (dict(throttleControl=[]), "T.4.1", "fail"),
    (dict(throttleControl=[]), "T.4.2.5", "undetermined"), (dict(chassis=[]), "F.7.5.4", "undetermined"),
    # sections of a mechanical throttle or tube frame are not needed for T.4, IC.4 and F.7
    (dict(throttleControl={"type": "electronic"}), "T.4.2.1", "undetermined"), (dict(chassis={"type": "monocoque"}), "F.7.1.3", "undetermined"),
    (dict(otherAgentsToEngine=[{"note": "nitrous oxide"}]), "IC.5.1.3", "fail"),
    (dict(powertrain={"totalDisplacementCc": 599, "otherDriveMotors": 1}), "IC.1.1.2", "fail"),
    # words nobody foresaw leave a rule open
    (dict(steeringRackMount={"attachment": "other", "attachedTo": "frameTube"}), "V.3.2.6", "undetermined"),
    # one no settles a rule whatever else is unknown
    (dict(steeringRackMount={"attachment": "tie"}), "V.3.2.6", "fail"),
])
def test_empty_missing_and_unknown(cars, sections, rule, status):
    assert statuses(cars(with_section("plain", **sections)))[rule] == status


def with_driver(cars, **points):
    """The template is drawn in the layout, on the car's centre plane: x and z."""
    lay = copy.deepcopy(cars.layout)
    lay["driver95"].update(points)
    return lay


def test_head_and_hands_in_a_rollover(cars):
    """V.2.1.2: the hull of the frame's tube ends holds the head and hands."""
    def go(details={}, wheel_y=0, **points):
        f = copy.deepcopy(cars.frame)
        f["steeringWheel"]["center"]["y"] = wheel_y
        return statuses(cars(details, frame=f, layout=with_driver(cars, **points)))["V.2.1.2"]
    x, z = cars.layout["driver95"]["head"]
    assert go() == "pass"
    assert go(head=[x, z + 400]) == "fail"      # above the hoops
    assert go(head=[x, z + 130]) != "pass"      # its top is past the Main Hoop
    assert go(wheel_y=900) == "fail"            # hands beside the car


def test_hips_in_the_major_structure(cars):
    """T.1.3.1: the hoops' tops do not count, only what is at or below the side impact members."""
    def go(hip, width):
        sizes = [dict(CARS["plain"]["driverSizes"][1], hipWidthMm=width)]
        return statuses(cars({"driverSizes": sizes}, layout=with_driver(cars, hips=list(hip))))["T.1.3.1"]
    assert go((487.5, 230), 200) == "pass"
    assert go((487.5, -300), 200) == "fail"
    assert go((487.5, 230), 1400) == "fail"
    assert go((487.5, 230), 150) == "undetermined"   # narrower than one hip: not a measurement


# the parser

@pytest.mark.parametrize("sections,message", [
    (dict(gasBottles=[]), 'unknown key "gasBottles"'),
    (dict(sound=dict(idleDb=100)), 'unknown key "idleDb"'),
    (dict(sound=dict(idleDbc="100")), "$.sound.idleDbc: expected a number"),
    (dict(sound=dict(idleDbc=-1)), "$.sound.idleDbc: must not be negative"),
    (dict(sound=3), "$.sound: expected an object or a list of objects"),
    (dict(floor=[dict(sideGapMm=0), 1]), "$.floor[1]: expected an object"),
    (dict(powertrain=dict(otherDriveMotors=None)), "expected a number"),
    (dict(cockpitRear=dict(closedBy="wall")), 'unknown word "wall"'),
    (dict(finalDriveParts=[dict(exposed="no")]), "expected true or false"),
    (dict(format="other"), "$.format"), (dict(formatVersion=2), "$.formatVersion"),
])
def test_the_parser_refuses(cars, sections, message):
    code, obj, err = cars(dict(file({}), **sections), wrap=False)
    assert code == 3 and obj is None and message in err


def test_the_parser_refuses_a_repeated_key(cars):
    code, _, err = cars('{"format": "fsae-car-details", "formatVersion": 1, "sound": {"idleDbc": 90, "idleDbc": 120}}', wrap=False)
    assert code == 3 and "idleDbc" in err


def test_notes_are_allowed_and_not_read(cars, base):
    sections = with_section("plain")
    sections["sound"].update(id="muffler", note="measured outside", source="test day")
    sections["note"] = "made up"
    assert statuses(cars(sections)) == base["plain"]


def test_exit_codes(cars):
    assert cars({})[0] == 0
    assert cars(with_section("plain", sound=dict(idleDbc=120)))[0] == 1
    assert subprocess.run([CHECK], capture_output=True).returncode == 2


def test_a_should_only_warns(cars):
    s = statuses(cars(with_section("plain", underwear=dict(material="cotton"), externalItems=[dict(axisClearanceToDriverMm=-1)])))
    assert s["VE.3.3.2"] == s["F.5.11.6"] == "warning"


def test_the_checks_match_the_rule_list(base):
    rules = json.loads(subprocess.run([CHECK, "--rules"], capture_output=True, text=True, check=True).stdout)
    assert [r["id"] for r in rules] == list(base["plain"]) and len(rules) == 378
    assert all(r["rule"] and r["statement"] for r in rules)
