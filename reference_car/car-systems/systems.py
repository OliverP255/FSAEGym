"""Systems design of the USD 20,000 car: everything the frame, the layout boxes and the circuit do not hold.

    python3 reference_car/car-systems/systems.py        # writes systems.json next to this file

Lines and hoses, suspension links, critical fasteners, brackets, brakes, wheels, harness, throttle, fuel,
cooling, electrical, identification and equipment. Units: mm, N, MPa, kg, L, V, A, s, degrees. Axes as in the
layout: x forward, y left, z up, ground z = 0, Main Hoop x = 0. Hard points come from ../car-frame/suspension.py,
boxes from ../car-layout/layout.json. A value that is not in inputs/ is ESTIMATE; "basis" says where it is from.
A declared value is what the car must be built and bought to; inspection proves it on the real part.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "car-frame"))
import brakes as B       # noqa: E402
import steering as St    # noqa: E402
import suspension as S   # noqa: E402

sys.path.insert(0, HERE)
import link_loads as LL   # noqa: E402

SIDES = (("L", 1), ("R", -1))


def r1(p):
    return [round(float(c), 1) for c in p]


def side(p, s):
    return [p[0], s * p[1], p[2]]


# ---------------------------------------------------------------- lines, hoses and cables
def lines():
    out = []

    def add(id, system, od, idm, construction, path, **kw):
        out.append(dict(id=id, system=system, odMm=od, idMm=idm, construction=construction, path=[r1(p) for p in path],
                        securedToVehicle=True, **kw))
    hard = dict(construction="steelTube", fittings="threaded", basis="3/16 in steel brake tube, 37 degree flares")
    flex = dict(construction="stainlessBraidedPtfe", fittings="threaded", basis="-3 braided PTFE brake hose")
    add("brake front main", "brakeFront", 4.8, 3.4, path=[(1602, 35, 175), (1602, 100, 175)], **hard)
    for n, s in SIDES:
        y0 = 100
        add(f"brake front {n} hard", "brakeFront", 4.8, 3.4, **hard,
            path=([(1602, y0, 175), (1602, 130, 175)] if s > 0 else [(1602, y0, 175), (1602, y0, 200), (1602, -130, 200)]) + [(1300, 182 * s, 250)])
        add(f"brake front {n} hose", "brakeFront", 6.5, 3.2, **flex, path=[(1300, 182 * s, 250), (1235, 380 * s, 280), (1242.5, 525 * s, 260.2), (1242.5, 569.1 * s, 260.2)])      # to the banjo's hose end
    add("brake rear main", "brakeRear", 4.8, 3.4, **hard, path=[
        (1602, -35, 160), (1590, 120, 130), (1270, 178, 100), (900, 225, 85), (600, 245, 85), (200, 262, 90), (-40, 268, 105),
        (-420, 245, 135), (-640, 235, 125), (-640, 235, 170)],
        grommets=[{"firewall": "firewall seat back", "at": [175.5, 262.4, 90.7]}, {"firewall": "firewall main hoop", "at": [-20.5, 267.5, 103.8]}])
    add("brake rear cross", "brakeRear", 4.8, 3.4, **hard, path=[
        (-640, 235, 170), (-640, 235, 362), (-640, -235, 362), (-640, -235, 180)])
    for n, s in SIDES:
        z = 170 if s > 0 else 180
        add(f"brake rear {n} hose", "brakeRear", 6.5, 3.2, **flex, path=[(-640, 235 * s, z), (-640, 270 * s, z), (-605, 400 * s, 205), (-597.5, 505 * s, 260.2), (-597.5, 549.1 * s, 260.2)])
    an6 = dict(construction="metalBraidedHose", fittings="threaded", basis="AN-6 stainless braided fuel hose, reusable threaded ends")
    # the pump canister joins the tank by an O-ring spigot, without a hose; the regulator's two ports face up
    add("fuel return from regulator", "fuelReturn", 14.0, 8.7, path=[(9, 188, 160), (9, 188, 300), (76, 192, 300), (90, 192, 300), (90, 150, 300)], **an6)
    add("fuel supply to rail", "fuelSupply", 14.0, 8.7, **an6, path=[   # behind the ECU; above the side impact tubes before it leaves the bay (F.9.1.1.a)
        (9, 209, 160), (9, 209, 383), (-52, 209, 383), (-52, 209, 600), (-200, 160, 600), (-212, 135, 505)],
        grommets=[{"firewall": "firewall main hoop", "at": [-20.5, 209, 383]}])
    add("fuel tank vent", "fuelVent", 11.0, 6.0, construction="metalBraidedHose", fittings="threaded", checkValve=True,
        exitsOutsideBodywork=True, basis="roll-over check valve at the tank top; behind the Main Hoop firewall, over the radiator, out of the side pod's outer face",
        path=[(40, 75, 356), (40, 150, 356), (40, 240, 388), (-58, 240, 388), (-58, 240, 500), (-44, 290, 510), (-200, 460, 510), (-200, 460, 480)],
        grommets=[{"firewall": "firewall main hoop", "at": [-20.5, 240, 388]}])
    hose = dict(construction="reinforcedRubberHose", fittings="beadedTube", clamps="constantTension", basis="32 mm OD coolant hose")
    add("coolant top hose", "coolant", 32.0, 25.0, path=[(-200, 335, 455), (-200, 200, 440)], **hose)
    add("coolant bottom hose", "coolant", 32.0, 25.0, path=[(-200, 335, 197), (-240, 236, 197), (-300, 222, 200)], **hose)
    add("coolant overflow", "coolant", 9.0, 6.0, construction="reinforcedRubberHose", fittings="barbed", clamps="constantTension",
        path=[(-100, 340, 490), (-100, 285, 560)], basis="radiator cap to catch can")
    add("coolant catch can vent", "coolantVent", 9.0, 6.0, construction="reinforcedRubberHose", fittings="barbed", clamps="constantTension",
        path=[(-90, 255, 600), (-90, 255, 640), (-57, 221, 640), (-57, 221, 365), (-57, 246, 305), (-57, 246, 60)], basis="can vent down to the bottom of the chassis (T.5.6.5)")
    add("engine breather", "oilVent", 16.0, 12.0, construction="reinforcedRubberHose", fittings="barbed", clamps="constantTension",
        path=[(-215, -175, 500), (-178, -250, 570), (-150, -250, 570)], basis="crankcase breather to the oil catch can; not to the intake or exhaust")
    add("throttle cable", "throttleCable", 6.0, 1.5, construction="steelBowdenCable", fittings="threaded", path=[
        (1364, -130, 232), (1230, -178, 300), (900, -232, 325), (200, -262, 325), (-86, -274.5, 305), (-50, -244, 424), (-48, -191, 640), (-110, -160, 715), (-215, -115, 715), (-218, -40, 704)],
        grommets=[{"firewall": "firewall seat back", "at": [175.5, -263.1, 323.3]}, {"firewall": "firewall main hoop", "at": [-20.5, -271.6, 309.6]}],
        basis="1.5 mm cable in a lined conduit; no bend tighter than 40 mm radius")
    add("clutch cable", "clutchCable", 6.0, 1.5, construction="steelBowdenCable", fittings="threaded", path=[
        (892, 34, 510), (864, 60, 652), (862, 165, 662), (862, 224, 606), (862, 240, 560), (862, 240, 330), (600, 254, 322), (200, 262, 325), (-62, 269, 331), (-110, 218, 345), (-300, 226, 345)],
        grommets=[{"firewall": "firewall seat back", "at": [175.5, 262.7, 325.6]}, {"firewall": "firewall main hoop", "at": [-20.5, 268, 330]}],
        basis="from the hand lever behind the wheel, round the Front Hoop")
    add("gear cable", "clutchCable", 8.0, 2.5, construction="steelBowdenCable", fittings="threaded", path=[
        (892, -34, 510), (872, -34, 661), (872, 60, 678), (878, 165, 682), (880, 226, 618), (876, 236, 560), (876, 236, 320), (600, 254, 304), (200, 262, 307), (-38, 268, 310), (-80, 268, 318), (-321, 283, 313), (-433, 228, 273), (-385, 160, 235)],
        grommets=[{"firewall": "firewall seat back", "at": [175.5, 262.7, 307.3]}, {"firewall": "firewall main hoop", "at": [-20.5, 268, 310]}],
        basis="push-pull cable from the gear lever behind the wheel to the gearbox's selector arm; selector position ESTIMATE")
    loom = dict(construction="sheathedCopperCable", fittings="connector")
    add("dash loom", "wiring", 16.0, 12.0, path=[(856, 220, 480), (840, 220, 330), (200, 230, 330), (90, 210, 330), (90, 210, 260)],
        grommets=[{"firewall": "firewall seat back", "at": [175.5, 225.5, 330]}], basis="dash, cockpit switch and BOTS circuit to the ECU", **loom)
    add("engine loom", "wiring", 16.0, 12.0, path=[(30, 230, 230), (-5, 230, 230), (-45, 230, 230), (-75, 205, 300), (-100, 190, 420), (-130, 180, 470)],
        grommets=[{"firewall": "firewall main hoop", "at": [-20.5, 230, 230]}], basis="ECU to injectors, coils and engine sensors", **loom)
    add("battery cable", "wiring", 10.0, 7.0, path=[(95, -200, 200), (95, -215, 300), (0, -245, 300), (-45, -245, 300), (-45, -275, 400), (-45, -275, 560), (-32, -335, 620)],
        grommets=[{"firewall": "firewall main hoop", "at": [-20.5, -245, 300]}], basis="battery to the primary master switch", **loom)
    add("starter cable", "wiring", 10.0, 7.0, path=[(-38, -335, 620), (-62, -262, 560), (-62, -215, 355), (-200, -250, 350), (-300, -262, 440), (-420, -200, 425)],
        basis="primary master switch to the starter relay and motor; starter position ESTIMATE", **loom)
    return out


# ---------------------------------------------------------------- suspension, steering and driveline links
def links():
    out = []
    rod = {"joint": "rodEnd", "threadMm": 9.525, "staticLoadN": 15000, "mounting": "doubleShear", "jamNut": True}
    ball = {"joint": "sphericalBearing", "threadMm": 9.525, "staticLoadN": 15000, "mounting": "doubleShear", "jamNut": False}
    gear = S.dampers()

    def add(id, system, a, b, load, end_a, end_b):
        pcr, py = LL.strength(math.dist(a, b), id)
        od, wall = LL.size(id)
        out.append(dict(id=id, system=system, **{"from": r1(a), "to": r1(b)}, odMm=od, wallMm=wall, material="4130 steel",
                        compressionN=round(-load[0]), tensionN=round(load[1]), bucklingN=round(pcr), yieldN=round(py), ends=[end_a, end_b]))
    for ax in ("front", "rear"):
        loads, geo = LL.solve(ax), dict(zip(LL.NAMES, LL.links(ax)))
        toe = ("front tie rod", "steering") if ax == "front" else ("rear toe link", "suspension")
        for n, s in SIDES:
            for leg in ("lower fore", "lower aft", "upper fore", "upper aft"):
                o, i = geo[leg]
                add(f"{ax} {leg} {n}", "suspension", side(i, s), side(o, s), loads[leg], rod, ball)
            add(f"{ax} pushrod {n}", "suspension", side(gear[ax]["A"], s), side(geo["pushrod"][1], s), loads["pushrod"], rod, rod)
            o, i = geo["toe"]
            add(f"{toe[0]} {n}", toe[1], side(i, s), side(o, s), loads["toe"], rod, rod)
    return out


# ---------------------------------------------------------------- critical fasteners (T.8)
def fasteners():
    rows = []

    def add(id, use, count, d, length, lock="prevailingTorqueNut", grade="12.9", standard="metricClass", head="socketCap", temp=60, **kw):
        rows.append(dict(id=id, use=use, count=count, diameterMm=d, lengthMm=length, gradeStandard=standard, grade=grade, head=head,
                         countersunk=False, locking=lock, lockingVisible=True, maxTemperatureC=temp,
                         threadsBeyondNut=2.5 if lock.endswith("Nut") else None, **kw))
    an = dict(standard="AN", grade="AN6", head="hex")
    add("suspension link inboard bolts", "suspension", 20, 9.525, 45, **an, shear="double")
    add("suspension outboard bearing bolts", "suspension", 8, 9.525, 50, **an, shear="double")
    add("pushrod bolts", "suspension", 8, 9.525, 45, **an, shear="double")
    add("rear toe link outboard bolts", "suspension", 2, 9.525, 45, **an, shear="double")
    add("rocker pivot bolts", "suspension", 4, 10.0, 60, grade="10.9", shear="double")
    add("damper eye bolts", "suspension", 8, 8.0, 45, grade="10.9", shear="double")
    add("tie rod bolts", "steering", 4, 9.525, 45, **an, shear="double")
    add("steering rack clamp bolts", "steering", 4, 8.0, 45, grade="10.9", shear="single")
    add("steering column joint bolts", "steering", 4, 6.0, 40, grade="10.9", shear="double")
    add("steering column bearing bolts", "steering", 4, 6.0, 30, grade="8.8", head="hex", lock="safetyWire", shear="single")
    add("brake pedal pivot bolt", "brake", 1, 10.0, 70, grade="10.9", shear="double")
    add("balance bar pivot bolt", "brake", 1, 10.0, 60, grade="10.9", shear="double")
    add("master cylinder bolts", "brake", 4, 8.0, 25, grade="8.8", shear="single")
    add("pedal box to frame bolts", "brake", 4, 8.0, 40, grade="8.8", shear="single")
    add("caliper mounting bolts", "brake", 8, 7.9375, 30, standard="SAE", grade="8", head="hex", lock="safetyWire", temp=200, shear="single")
    add("brake rotor bolts", "brake", 16, 8.0, 30, grade="10.9", lock="allMetalLockNut", temp=250, shear="single")
    add("lap belt bolts", "lapBelt", 2, 10.0, 45, grade="12.9", shear="double", shouldered=True)
    add("seat mounting bolts", "seat", 6, 8.0, 35, grade="8.8", shear="single")
    add("fuel rail bolts", "fuelRail", 4, 6.0, 25, grade="8.8", lock="safetyWire", temp=110, shear="single")
    add("intake manifold bolts", "intake", 8, 6.0, 30, grade="8.8", lock="safetyWire", temp=110, shear="single")
    metal = dict(lock="allMetalLockNut")               # sizes as drawn in ../car-drivetrain/drivetrain.py
    add("chain guard bolts", "scatterShield", 8, 6.0, 25, grade="8.8", temp=100, shear="single", **metal)
    add("engine mount bolts, rear", "engineMount", 2, 10.0, 180, grade="10.9", temp=120, shear="double", **metal)
    add("engine mount bolts, front", "engineMount", 2, 10.0, 50, grade="10.9", temp=120, shear="single", **metal)
    add("differential carrier bolts", "drivetrain", 2, 8.0, 30, grade="10.9", temp=100, shear="double", **metal)
    add("chain adjuster pinch bolts", "drivetrain", 2, 6.0, 35, grade="10.9", temp=100, shear="single", **metal)
    add("sprocket bolts", "drivetrain", 6, 9.525, 25, standard="SAE", grade="8", head="hex", temp=100, shear="single", **metal)
    add("head restraint bolts", "headRestraint", 8, 6.0, 25, grade="8.8", shear="single")
    return rows


# ---------------------------------------------------------------- harness and other brackets
def brackets():
    return [
        dict(id="lap belt tabs", use="lapBelt", count=2, beltsPerBracket=1, shear="double", platesPerBracket=2, thicknessMm=4.0, holeMm=10.2,
             edgeDistanceMm=21.0, widthMm=42.0, baseMm=42.0, armMm=15.3, material="4130 steel", yieldWeldedMPa=180.0, ultimateWeldedMPa=300.0, attachment="welded", weldedBothSides=True, requiredLoadN=15000.0,
             edgesRadiused=True, alignedWithBelt=True,
             at=[[400, 263.0, 82.4], [400, -263.0, 82.4]], onMember=["SIL_L", "SIL_R"],
             basis="two 4 mm plates per belt welded to the lower side impact tube, pointing along the belt; hole 28 mm from the tube axis"),
        dict(id="brake pedal pivot lugs", use="brakePedal", count=1, shear="double", platesPerBracket=2, thicknessMm=5.0, holeMm=10.2,
             edgeDistanceMm=21.0, widthMm=42.0, baseMm=42.0, material="steel", attachment="welded", weldedBothSides=True),
        dict(id="suspension pick-up tabs", use="suspension", count=24, shear="double", platesPerBracket=2, thicknessMm=3.0, holeMm=9.6,
             edgeDistanceMm=15.0, widthMm=30.0, baseMm=30.0, material="steel", attachment="welded", weldedBothSides=True),
    ]


# ---------------------------------------------------------------- brakes
def brakes():
    r = B.lock()
    ratio, demand = B.PEDAL_RATIO, 2000.0
    arm, plates, t, depth = B.PEDAL_ARM, 2, 5.0, 45.0        # pedal: pivot to pad centre; two steel plates
    pivot_to_rod = round(arm / ratio, 2)
    moment = demand * (arm - pivot_to_rod)              # N mm at the balance bar tube
    return dict(
        operatedBy="singlePedal", brakeByWire=False, circuits=[
            dict(id="front", axle="front", wheels=["FL", "FR"], reservoir="brake fluid reservoir (front)", masterCylinder="master cylinder (front brakes)",
                 masterCylinderBoreMm=15.875, balanceShare=round(r["bias"], 3)),
            dict(id="rear", axle="rear", wheels=["RL", "RR"], reservoir="brake fluid reservoir (rear)", masterCylinder="master cylinder (rear brakes)",
                 masterCylinderBoreMm=15.875, balanceShare=round(1 - r["bias"], 3))],
        caliper=dict(model="Wilwood GP200 120-16888", pistonDiameterMm=31.75, pistonsPerPad=1, padsPerCaliper=2, padFriction=B.MU_PAD),
        rotor=dict(diameterMm=177.8, thicknessMm=6.35, effectiveRadiusMm=round(B.R_EFF, 2), material="cast iron"),
        tyre=dict(radiusMm=S.R_TYRE, frictionCoefficient=B.MU_TYRE),
        car=dict(massKg=round(r["mass"], 1), cgHeightMm=round(r["cg_h"], 1), rearWeightFraction=round(r["rear"], 4), wheelbaseMm=r["wb"]),
        pedal=dict(material="steel", construction="fabricated", ratio=ratio, padToPivotMm=arm, pushrodToPivotMm=pivot_to_rod,
                   designForceN=demand, driverForceN=B.DRIVER_FORCE, plates=plates, plateThicknessMm=t, plateDepthMm=depth,
                   bendingMomentNmm=round(moment), pivotHeightMm=114.0, balanceBarHeightMm=150.0, padCentreHeightMm=287.0,
                   returnSprings=1),
        lineBurstMPa=80.0, hoseBurstMPa=80.0,
        overTravelSwitch=dict(type="pushPull", mechanical=True, poles=1, throws=1, latchesOff=True, driverCanReset=False, analog=True),
        light=dict(colour="red", background="black", shape="rectangular", shiningAreaCm2=45.0, ledSpacingMm=10.0, diffuser=False,
                   ledRows=3, widthMm=150.0, heightMm=30.0, switchedBy="brake pressure switch"),
        basis="brakes.py: load transfer at the tyres' road grip, friction 0.45, balance bar set to lock both axles together")


def springs():
    """The droop a wheel really has is what the spring sags with the driver seated (V.3.1.1)."""
    import mass
    total, _, rear = mass.summary(mass.items() + [("driver", *mass.DRIVER)])
    kg = {"front": total * (1 - rear), "rear": total * rear}
    return [dict(axle=a, springRateNPerMm=round(S.SPRING, 2), preloadMm=0.0, motionRatio=S.MR_TARGET[a], wheelRateNPerMm=round(r["rate"], 2),
                 axleMassWithDriverKg=round(kg[a], 1), unsprungPerCornerKg=S.UNSPRUNG, sagMm=round(r["sag"], 1), bumpMm=S.TRAVEL, rideHz=round(r["hz"], 2))
            for a, r in S.ride(kg).items()]


# ---------------------------------------------------------------- everything declared as a specification
def specs():
    return dict(
        steering=dict(actuation="mechanical", electricallyOperated=False, rigidLinkage=True, stops="rack", rackAttachment="boltedClampToWeldedPlate",
                      rackInsidePrimaryStructure=True, columnJoints="boltedMechanical", bondedJoints=False, jointsVisible=True, rearWheelSteering=False,
                      wheel=dict(quickDisconnect=True, operableWithGloves=True, perimeter="nearRound", concaveSections=False, continuousPerimeter=True, diameterMm=254.8),
                      freePlayDeg=3.0),
        suspension=dict(mountingPointsVisible=True, coversRemovable=True, springs=springs()),
        wheels=dict(rimDiameterMm=254.0, rimWidthMm=177.8, rimInnerUsableRadiusMm=122.2, retention="fourLugNuts", lugsPerWheel=4, lugNutMaterial="steel",
                    customLugBolts=False, rotorMaxRadiusMm=88.9, caliperMaxRadiusMm=107.1,
                    basis="Keizer 10 in 4-lug, 2 in outer and 5 in inner half, drawing KA-08-07-8; caliper radius from Wilwood flyer FL255 (../car-corners/front_corner.py)"),
        tyres=dict(dry=dict(model="Hoosier 18.0x6.0-10 R20 (43100R20)", tread="slick", modified=False), wet=None, warmers=False, tractionEnhancers=False,
                   pressureKPa=83.0, pressureRangeSource="manufacturer data sheet, to be obtained", rainOperation="no wet set in the budget: the car does not run in declared wet conditions"),
        cockpit=dict(accelerator=dict(returnsToZero=True, positiveStop=True, jammableMechanismCovered=True),
                     drivingPosition=dict(type="upright", backAngleFromVerticalDeg=round(math.degrees(math.atan2(S.LAY["driver95"]["hips"][0] - S.LAY["driver95"]["shoulder"][0], S.LAY["driver95"]["shoulder"][1] - S.LAY["driver95"]["hips"][1])), 1)),
                     movingPartsShielded=dict(frontDampersAndRockers="1.0 mm aluminium panels on the inside of the footwell tubes", steeringRack="1.0 mm aluminium cover", steeringColumnJoints="1.0 mm aluminium cover", shieldsRemovable=True),
                     surfaceInsulation="1.0 mm aluminium main hoop firewall with a 5 mm reflective faced insulation layer on its engine side",
                     heatShieldThicknessMm=1.0),
        firewall=dict(material="aluminium", thicknessMm=1.0, rigid=True, nonflammable=True, permeable=False, mounting="riveted and bonded flange", panelOverlapMm=20.0, jointsSealed=True,
                      sealStressed=False, passThroughSeal="grommet", sealantRating="fire rated silicone, 260 C continuous, fuel splash resistant", closedToFloor=True),
        harness=dict(points=6, specification="SFI 16.1", labelled=True, expiryYear=2028, condition="new", modified=False, lapAdjuster="tiltLock", shoulderType="separateStraps",
                     lapAttachment="boltToTab", lapPivotsFreely=True, shoulderAttachment="wrapAroundBar", antiSubmarineAttachment="wrapAroundTube",
                     antiSubmarineTube="ASB_X", antiSubmarineBeltCanTouchGround=False, touchesSeatOrStructure=False, seatOpeningsRolled=True, webbingWidthMm=76.0),
        headRestraint=dict(foam="CONFOR CF45", foamThicknessMm=50.0, widthMm=200.0, heightMm=300.0, nearVertical=True, helmetGapMm=12.6, contactToEdgeMm=90.0,
                           coverInspectionHoleMm=20.0, itemsAttached=False, clearanceToItemsMm=30.0, attachments=["top", "bottom"],
                           lateralLoadEccentricityMm=90.0, struts=dict(count=2, members=["HRS_L", "HRS_R"], odMm=25.4, wallMm=2.413, spanMm=524.6, y=[150.0, -150.0], fromZ=732.7, toZ=1257.3, material="4130 steel"),
                           plate=dict(material="6061-T6", thicknessMm=3.0, spanMm=300.0, heightMm=300.0),
                           designLoadRearwardN=900.0, designLoadLateralN=300.0),
        rollBarPadding=dict(specification="SFI 45.1", thicknessMm=13.0, covers=["MH", "MHB_L", "MHB_R", "head restraint struts"]),
        throttle=dict(actuation="cable", body="single butterfly", returnSpringsAtBody=2, tpsUsedAsSpring=False, failsClosed=True, kinkProtected=True, minimumBendRadiusMm=75.0, electronic=False),
        intake=dict(aspiration="natural", manifoldAttachment="boltedBracketToHead", supportToEngine="rigid", supportToChassis="none", restrictorDiameterMm=20.0, restrictorFixed=True, restrictorCircular=True,
                    restrictorInBarrelThrottle=False, restrictorMeasurable="throttle body comes off with four bolts", breatherRoutedToIntake=False),
        fuel=dict(type="gasoline", additives=False, tank=dict(material="aluminium", thicknessMm=2.0, rigid=True, variableCapacity=False, mounting="rubber isolated straps to two welded brackets", carriesStructuralLoad=False,
                                                                 drainProvision="drain plug at the tank bottom", fillableWithoutMoving=True, airPocketsPrevented="flat top with the filler and vent at its highest edge"),
                  filler=dict(clearTube=True, tubeMaterial="fuel rated clear polyurethane, gasoline and ethanol compatible", beadedEnds=True, heatSourceDistanceMm=60.0, levelLineBelowTopMm=18.0, levelLinePermanent=True,
                              visibleWithoutRemovingParts=True, directCanAccess=True, cap="threaded metal cap with a vented roll-over valve off", spillTray="drains outside the side panel, away from the exhaust on the right"),
                  injection=dict(type="port", pressureBar=3.5, rail="unmodified OEM", railAttachment="boltedBracket"),
                  linesShielded="inside the frame and behind the main hoop; clear of the chain and clutch"),
        cooling=dict(coolant="plainWater", additives=False, sealed=True, catchCanMaterial="aluminium", catchCanRetention="boltedBracket"),
        exhaust=dict(wrapped=False, adjustable=False, breatherConnected=False, vacuumDeviceConnected=False, silencerPacking="internal", noiseTargetDbC=dict(idle=100, other=107)),
        chainGuard=dict(material="steel", thicknessMm=2.66, solid=True, maxGapMm=2.0, fingerGuardMeshOpeningMm=10.0, fingerGuardCovers=["output sprocket", "clutch side cover"], bottomClosedOverEngine=True),
        electrical=dict(systemVoltageV=12.0, maximumVoltageV=14.8, onboardStarter=True, battery=dict(chemistry="leadAcid", type="sealed AGM", wetCell=False, positiveTerminalInsulated=True,
                                                                                                       maximumDischargeA=130.0, overcurrentTripA=100.0, inDriverCompartment=False, mounting="bolted steel tray on the lower side impact tube"),
                        masterSwitch=dict(type="rotary", rigidlyMounted=True, axis="lateral", onHorizontal=True, offMarked=True, onMarked=True, symbolAdjacent=True),
                        cockpitSwitch=dict(type="pushPull", diameterMm=40.0, symbolAdjacent=True, unobstructed=True),
                        inertiaSwitch=dict(resettable=True, rigidlyAttached=True, removableForTest=True, triggerG=[8.0, 11.0], latches=True)),
        frameDetails=dict(openTubeEndsCapped=True, holesAtLeast4mm=[], bondedPrimaryJoints=False, boltedPrimaryJoints=0, mechanicallyAttachedBraces=False, weldsGround=False, weldFillerMatched=True,
                          externalItemsOnMainHoopBraces=[], boltHoleEdgeRatioMin=1.5, tubesBesideDriverNeck=[]),
        attenuator=dict(type="standardHoneycomb", widthMm=200.0, heightMm=100.0, lengthMm=200.0, attachment="bonded", bondAreaMm2=20000.0, adhesiveReferenceMPa=20.0, peakLoadN=60000.0, bondRequiredN=38500.0,
                        plateMaterial="steel", plateThicknessMm=2.0, plateAttachment="welded", plateWeldLengthMm=30.0, plateWeldGapMm=30.0, plateWeldCount=24, bulkheadDiagonal="FB_D", objectsForwardOfPlate=["nose cone"]),
        identification=dict(number=dict(places=["front", "left", "right"], heightMm=155.0, strokeMm=20.0, spacingMm=20.0, font="block sans serif", numberColour="white", backgroundColour="black", backgroundShape="round",
                                         marginMm=30.0, extraCharacters=False, obscured=False), schoolNameHeightMm=60.0, schoolNameSides=["left", "right"], schoolNameHighContrast=True, saeLogo=["left", "right"],
                            inspectionStickerArea=dict(widthMm=250.0, heightMm=200.0, location="nose top, on the centreline"), transponder="mounted per the event FAQ"),
        jackingPoint=dict(odMm=25.4, colour="orange", exposedLengthMm=510.0, lowerArcExposedDeg=180.0, rearAccessMm=510.0),
        pushBar=dict(removable=True, attachesAt="REAR_X", people=2, canPull=True, canStop=True),
        extinguishers=dict(count=2, capacityKg=1.1, medium="dryChemical", rating="1A 10BC", gauge=True, mountedOnVehicle=False, withPushBar=1, inPaddock=1),
        camera=dict(mounts=0, helmetMounted=False),
        driverEquipment=dict(helmet=dict(standard="Snell SA2020", closedFace=True, integralVisor=True), suit=dict(standard="SFI 3.2A/5", pieces=1, layers=2), balaclava="Nomex", socks="Nomex", shoes="SFI 3.3", gloves=dict(standard="SFI 3.3", allLeather=False),
                             underwear="Nomex", armRestraints="SFI 3.3", syntheticUndergarments=False),
    )


def mass_properties():
    import mass
    return dict(driverAboard="95th", fuelFull=True, unsprungKgPerCorner=S.UNSPRUNG,
                items=[{"name": n, "kg": round(m, 3), "at": r1(c)} for n, m, c in mass.items() + [("driver", *mass.DRIVER)]],
                basis="parts list and frame tubes; ESTIMATE where the parts list gives no mass; to be confirmed by weighing")


def build():
    return dict(format="fsae-car-systems", formatVersion=1, source="systems.py", units="mm N MPa kg L V A degrees", lines=lines(), links=links(),
                fasteners=fasteners(), brackets=brackets(), brakes=brakes(), massProperties=mass_properties(), **specs())


if __name__ == "__main__":
    out = os.path.join(HERE, "systems.json")
    d = build()
    with open(out, "w") as f:
        json.dump(d, f, indent=1)
        f.write("\n")
    n = {k: len(d[k]) for k in ("lines", "links", "fasteners", "brackets")}
    print("wrote", out, n)
