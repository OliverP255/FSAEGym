"""Made-up details for the rules of RestFrame, RestTechnical and RestEquipment. They are not a real car.

REST: sections that every car of details_cars.py gets, mostly at the rules' limits. MORE: fields added to sections that other rules read too.
OTHER_WAYS: the other way to meet each rule that has more than one, by car.
"""

import copy

M8 = dict(boltStandard="metric", boltGrade=8.8, boltDiameterMm=8)
TUBE_B = dict(material="steel", inertiaMm4=8509, areaMm2=114, odMm=25.4, wallMm=1.2)
TUBE_C = dict(material="steel", inertiaMm4=6695, areaMm2=91, odMm=25.4, wallMm=1.2)
SHIELD_B = dict(protector="steelTube", **TUBE_B)
SHIELD_EQUAL = dict(protector="equivalent", bendingStiffnessNmm2=200000 * 8509, tensionYieldN=305 * 114, tensionUltimateN=365 * 114)
NO_CONTACT = dict(contact="none", airGapMm=25, metalShieldMm=0.4)
INSULATED = dict(contact="direct", insulationMm=8, airGapMm=25, reflectiveFoil=True)


def thing(kind, x, y, z, **more):
    return dict(kind=kind, rearMm=x[0], frontMm=x[1], innerMm=y[0], outerMm=y[1], bottomMm=z[0], topMm=z[1], **more)


# The T.1.1 template just fits between the firewall and the front hoop, and between the sides. The T.1.2 template just fits under the
# bodywork over the legs and between the sides there. What may come out of the cockpit is in the way.
COCKPIT = [
    thing("structure", (0, 900), (275, 400), (0, 800)), thing("structure", (900, 925), (0, 300), (600, 720)), thing("structure", (925, 1500), (175, 300), (0, 600)),
    thing("firewall", (275, 300), (0, 300), (60, 800)), thing("floor", (300, 1500), (0, 300), (80, 90)), thing("bodywork", (925, 1500), (0, 300), (440, 450)),
    thing("seat", (300, 500), (0, 200), (60, 300)), thing("steeringWheel", (650, 700), (0, 150), (450, 750)), thing("steeringColumn", (700, 1200), (0, 25), (300, 550)),
    thing("padding", (880, 900), (0, 100), (500, 700), comesOutByHandFromTheSeat=True), thing("shifter", (650, 700), (150, 200), (300, 500), comesOutWithSteeringWheel=True),
    thing("cable", (300, 1400), (275, 280), (100, 110)), thing("pedalBox", (1305, 1450), (0, 150), (60, 300)),
]

EXTINGUISHER = dict(capacityKg=0.9, medium="dryChemical", gauge="makers")
PART = dict(form="tube", greatestLoadN=1000, tensionStrengthN=1000, compressionStrengthN=1000, backup="none", jointHiddenBy="nothing")
EYE = dict(pieces=1, madeBy="harnessMaker", clipLeastGapMm=1, through="weldedInsert", threadDiameterMm=11.111)
TAB = dict(outsideEnvelopeMm=0, fixedTo="frameTube", thicknessMm=1.6, webbingTouches="nothing", planeToBeltDeg=5)
BATTERY = dict(topMm=200, shoulderBeltMountMm=700, heldBy="bolts", mountedOn="structuralTubes", suspensionLoadN=5000, tubesHoldN=5000, hotTerminalUnder="rubberBoot", hotTerminalBareMm2=0)
MASTER = dict(toMainHoopMm=160, thingsInFrontOfIt=0, insideBodySideMm=0, type="rotaryMechanical", boltedTo="frame", axisFromLevelDeg=10, axisFromAcrossDeg=10, onPositionFromLevelDeg=0, onMark="ON", offMark="OFF")
WHEEL = [(140, 0), (110, 70), (50, 100), (-50, 100), (-110, 70), (-140, 0), (-110, -70), (-50, -100), (50, -100), (110, -70)]
FUEL = dict(betweenItAndCockpit="firewall", betweenItAndHarness="firewall", tallestDriversHelmetBottomMm=900, driverHiddenUpToMm=1000, openingsInViewMm2=0)
JOINT = dict(seal="sealant", gapMm=0, loadCarriedN=0, greatestC=100, sealRatedC=100, ratedForFluidsThere=True)
REAR_BRACES = dict(mainHoopBraces="rearward", gapToHoopLineMm=50, gapToBraceLineMm=50)
RESTRAINT = dict(place="behindHead", overlapWithHelmetMm2=20000, leanDeg=10, outsideProtectionMm=0, upperMountFromTopMm=70, lowerMountFromBottomMm=70, leastRearwardStrengthN=901,
                 leastSideOrVerticalStrengthN=301, lengthwaysAdjustmentMm=100, thicknessesCarried=1, padding="SFI45.2", thicknessMm=38, widthMm=150, heightMm=280, cover="thinFlexible",
                 inspectionHoleMm=20, inspectionHoleIn="side")
SUB = dict(harnessPoints="six", mountedAt="belowGroin", rearwardOfVerticalDeg=20, mountSpacingMm=80, fixing="tab")
HELMET = dict(chinGuard="onePiece", visor="makers", label="thatStandard")
TANK = dict(wall="rigid", greatestMountLoadN=2000, mountStrengthN=2000, mountedTo="frame", loadFromChassisFlexN=0, structuralLoadN=0, leastCapacityL=7, greatestCapacityL=7)

REST = {
    # V
    "groundCases": [dict(case=c, frontAxleDropMm=f, rearAxleDropMm=r, rollDropMm=s, flexMm=1) for c, f, r, s in (("braking", 15, -10, 0), ("accelerating", -10, 15, 0), ("cornering", 0, 0, 12), ("bump", 20, 20, 0))],
    "rideHeightAccess": dict(gaugeWidthMm=30, openingWidthMm=30, reachedBy="openFloor"),
    "suspensionUnits": [dict(shockAbsorber="hydraulic", springStrokeNeededMm=40, springStrokeMm=40, damperStrokeNeededMm=40, damperStrokeMm=40)] * 4,
    "suspensionMounts": [dict(hiddenBy="nothing")],
    "sphericalJoints": [dict(system="suspension", mounting="doubleShear"), dict(system="suspension", mounting="singleShear", housingInsideMm=16, captureOutsideMm=17),
                        dict(system="steering", mounting="singleShear", housingInsideMm=16, captureOutsideMm=17)],
    "steeringParts": [dict(PART, part="steeringWheel", jointToNext="splined"), dict(PART, part="column", jointToNext="bonded", backup="pin"), dict(PART, part="rack", jointToNext="threaded"),
                      dict(PART, part="leftTieRod", jointToNext="rodEnd"), dict(PART, part="rightTieRod", jointToNext="rodEnd")],
    "frontSteeringAssist": [dict(drivenBy="enginePump")],
    "steeringStops": [dict(stopOn="rack", rackTravelAtStopMm=30, rackTravelAtLockUpMm=31, leastTireGapMm=5)] * 2,
    "steeringPlay": [dict(atSteeringWheelDeg=3), dict(atSteeringWheelDeg=3.9)],
    "rearSteering": [dict(stop="mechanical", rangeLeftDeg=3, rangeRightDeg=3, angleReadFrom="scaleOutside")],
    "quickDisconnect": dict(between="wheelAndColumn", release="pullCollar", toolsNeeded=0),
    "quickDisconnectUse": [dict(fromShoulderMm=600, armReachMm=600, releaseForceN=50, driversPullN=50, glovedFingersWidthMm=90, gripWidthMm=90)],
    "steeringWheelShape": dict(openGapMm=0),
    "steeringWheelRim": [dict(xMm=x, yMm=y) for x, y in WHEEL],
    "wheelMounts": [dict(nuts=1, retainer="pin")],
    "customWheelFasteners": [dict(greatestLoadN=10000, strengthN=10001, strengthFrom="calculation")],
    "aluminumWheelNuts": [dict(finish="hardAnodized")],
    "wetTires": [dict(groovesMadeBy="makersAgent", proof="makersDocument", treadDepthMm=2.4)],
    "tires": [dict(lastWorkedBy="maker")],
    # F
    "primaryStructureParts": [dict(construction="steelTube")],
    "bentTubes": [dict(use="bracing", odMm=25.4, wallMm=1.2, supportOdMm=25.4, supportWallMm=1.2, supportFromFarthestPointMm=12.7, supportEndsAt="chassisNode", supportFromPlaneDeg=30)],
    "holesInTubing": [dict(diameterMm=4, diameterInSESMm=4)],
    "openTubeEnds": [dict(at="elsewhere", closedBy="weldedCap")],
    "primaryStructureBolts": [dict(fastener="removableBoltAndNut")],
    "helmetPositions": [dict(REAR_BRACES, driver="95thMale"), dict(REAR_BRACES, driver="team")],
    "hoopBraceAngles": [dict(includedAngleDeg=30)] * 2,
    "upperBulkheadSupports": [dict(aboveSideImpactMm=100)] * 2,
    "frontHoopLean": dict(leanRearwardDeg=10),
    "frontHoopBraces": [dict(axisClearanceToDriverMm=10)],
    "bentShoulderBars": [dict(TUBE_C, barOdMm=25.4, leastBendRadiusMm=76.2, surface="smooth", bends=2, braces=2, bracesRunTo="mainHoop", braceAngleDeg=30)],
    "plateSides": [dict(beyondTubeCentrelineMm=0)] * 4,
    "plateAttachment": dict(method="welded", shortestWeldMm=25, longestWeldGapMm=25),
    "bulkheadOutline": dict(widthMm=400, heightMm=350),
    "aheadOfPlate": [dict(item="impactAttenuator"), dict(item="lightBodywork")],
    "boltsThroughPlate": [dict(nutOn="rear")],
    "pedalClearances": [dict(to=t, leastGapMm=25) for t in ("antiIntrusionPlate", "bulkheadStructure", "nonCrushableItems")],
    "fuelSystemParts": [dict(part="tank", outsidePrimaryStructureMm=0), dict(part="fillerNeck", outsidePrimaryStructureMm=20, aboveSideImpactMm=0)],
    "tankShields": [dict(SHIELD_B, against=s, tankUncoveredMm=0) for s in ("left", "right", "rear")],
    # T.1
    "cockpitObstacles": COCKPIT,
    "cockpitTest": dict(steeringColumnRearMm=700, rearmostPedalFaceMm=1405, pedalsFromForwardmostMm=0),
    "suspensionCovers": [dict(heldBy="screws")],
    "acceleratorTravel": dict(controls="engineThrottle", releasedPercent=0, greatestResistanceN=10, returnForceN=11, stop="solidStop", travelAtStopMm=40, travelAtPartLimitMm=41, driversPushN=800, stopStrengthN=800),
    "throttleMechanisms": [dict(cover="solidCover", largestOpeningMm=3)],
    "seatProtection": dict(lowestTubeTopMm=100, seatLowestMm=100),
    "heatPathsToDriver": [dict(NO_CONTACT), dict(INSULATED)],
    "floorPanels": [dict(material="aluminum", perforatedAreaMm2=0, gapToNextPanelMm=3)],
    "hazardSeparation": [dict(FUEL, hazard=h) for h in ("fuelSystem", "engineOil", "coolant")],
    "firewallPanels": [dict(material="aluminum", form="rigidSheet", openHolesMm2=0, playInMountsMm=0), dict(material="laminate", flameRating="UL94V0", form="rigidSheet", openHolesMm2=0, playInMountsMm=0)],
    "lithiumFirewalls": [dict(layerTowardsBattery="aluminumSheet", resistanceToGroundMilliohm=300)],
    "firewallJoints": [dict(JOINT, place="panelToPanel", overlapMm=10), dict(JOINT, place="passThrough", seal="grommet"), dict(JOINT, place="floorCloseout")],
    # T.2
    "belts": [dict(belt=b, label="makersOwn", labelShowsSpecification=True, labelShowsExpiry=True, **more) for b, more in (("lap", dict(adjuster="tiltLock", tightensBy="pullingUp")), ("shoulder", {}), ("antiSubmarine", {}))],
    "harnessTabs": [dict(TAB, belts=1, pulloutN=15000, tearoutN=15000, heldBy="welds", shear="double", widthMm=40, baseMm=40, sidesWelded=2),
                    dict(TAB, belts=2, pulloutN=30000, tearoutN=30000, heldBy="bolts", shear="double", bolts=2, **dict(M8, boltDiameterMm=6))],
    "harnessEyebolts": [dict(EYE, lockedBy="belt", threadsEngaged=10, gapUnderEyeMm=0, twistToClipDeg=0), dict(EYE, lockedBy="safetyWire")],
    "beltRuns": [dict(belt=b, offStraightLineMm=0, leastGapOnTheWayMm=1) for b in ("lap", "antiSubmarine")],
    "seatBeltHoles": [dict(edge="rolled")],
    "lapBeltPivots": [dict(pivot="shoulderedBolt", playAtBracketMm=0.2)] * 2,
    "shoulderBeltMounts": [dict(method="wrappedRoundBar"), dict(method="gussetedTab", gussets=2, tabSide="behindBar"), dict(method="eyeOnBar", eyeLoad="tension")],
    "antiSubmarineBelts": dict(SUB),
    "headRestraints": [dict(RESTRAINT)],
    "nearHeadRestraint": [dict(attachedTo="elsewhere", gapMm=25.1)],
    "helmetFit": [dict(driver=d, helmetToRestraintMm=25, contactToEdgeMm=50) for d in ("95thMale", "team")],
    "tubesNearHelmet": [dict(beyondHelmetsReachMm=0, paddingMm=12, padding="SFI45.1", barePartMm=0), dict(beyondHelmetsReachMm=1)],
    # T.3 to T.9
    "brakeSystem": dict(controls=1, circuits=2, sharedFluidPassages=0, reservoirs=2, pedalToCylinders="solidLinkage", cylindersToCalipers="fluid"),
    "wheelBrakes": [dict(gripTorqueNm=300, brakeTorqueNm=300)] * 4,
    "brakeFailures": [dict(id="front line", wheelsStillBraked=2)],
    "brakePedalLoadPath": [dict(part=p, failsAtPedalForceN=2000) for p in ("pedal", "pivot", "balanceBar", "pedalBox", "chassisMounting", "adjuster", "hydraulics")],
    "drivetrainShields": [dict(drive="chain", perforatedAreaMm2=0, uncoveredLengthMm=0, startAboveWheelBottomMm=0, endAboveWheelBottomMm=0, partsBelow=1, uncoveredBottomLengthMm=0, movesWith="sprockets",
                               chainWidthMm=10, greatestOffsetMm=1, widthMm=32),
                          dict(drive="belt", perforatedAreaMm2=0, uncoveredLengthMm=0, startAboveWheelBottomMm=-5, endAboveWheelBottomMm=-5, partsBelow=0)],
    "fingerGuards": [dict(uncoveredAreaMm2=0, holdsPushOfN=50, largestOpeningMm=11.9)],
    "engineCoolants": [dict(fluid="plainWater", additivesPercent=0)],
    "fluidSystems": [dict(greatestPressureKPa=150, heldWithoutLeakKPa=150, openJoints=0)],
    "powertrainVents": [dict(endsIn="catchCan", systemsOnThatCan=1)],
    "catchCans": [dict(keepsShapeToC=100, behindFirewallMm=0, belowShoulderMm=10, heldBy="bolts")],
    "forwardEdges": [dict(leastRadiusMm=38, leastArcFromForwardDeg=45)],
    "positiveLocks": [dict(device="safetyWire", hiddenBy="nothing")],
    "adjustableRodEnds": [dict(jamNuts=1)],
    "batteries": [dict(BATTERY, chemistry="lithium", cell="sealed", casing="metal", marking="makerAndModel", greatestCurrentA=200, datasheetCurrentA=200, greatestVoltageV=14, datasheetVoltageV=14),
                  dict(BATTERY, chemistry="leadAcid", cell="wet", container="marineNonconductive", casing="plainPlastic", marking="none")],
    "primaryMasterSwitch": dict(MASTER),
    "inertiaSwitch": dict(sensor="automotiveResettable", heldBy="bolts", heldTo="frame", connection="plug"),
    # VE
    "vehicleNumbers": [dict(place=p, hiddenAreaMm2=0, otherCharactersBeside=0) for p in ("front", "left", "right")],
    "schoolNames": [dict(place=p, name="full", hiddenAreaMm2=0, script="romanOnly", heightMm=50, contrastRatio=3) for p in ("left", "right")],
    "saeLogos": [dict(place="front", hiddenAreaMm2=0, heightMm=50)],
    "stickerArea": dict(widthMm=250, heightMm=200, obstructedAreaMm2=0, place="upperFrontOfNose", middleFromCenterlineMm=125),
    "jackingPoints": [dict(behindRearAxleMm=0, vehicleWeightN=3000, strengthN=3000, quickJackWidthMm=300, clearWidthMm=300, odMm=25.4, quickJackHookMm=25.4, hiddenFromBehindMm=0, bareArcDeg=180, bareLengthMm=280,
                           openToRearMm=300)],
    "pushBar": dict(fitsTo="rear", attachment="quickRelease", gripWidthMm=1200, gripHeightMm=800, stoppingLoadN=1000, pushStrengthN=1000, pullStrengthN=1000),
    "fireExtinguishers": [dict(EXTINGUISHER, place="paddock", ratingSystem="UL", ratingB=10), dict(EXTINGUISHER, place="pushBar", ratingSystem="EN3", ratingB=34),
                          dict(EXTINGUISHER, place="paddock", ratingSystem="AS1850", ratingA=1, ratingB=10)],
    "cameraMounts": [dict(heldBy="bolts", sharpEdges=0, cameraKg=0.5, strengthN=98.1, mountedOn="rollHoop", securingPoints=2, sidesSecured=2, tether="fitted", tetherMm=99, tetherPointToDriverMm=100)],
    "undergarments": [dict(fiber="cotton", meltingFiberPercent=0)],
    "helmets": [dict(HELMET, standard="SA2020"), dict(HELMET, standard="FIA8860", standardYear=2010), dict(HELMET, standard="FIA8859", standardYear=2015)],
    "driverSuits": [dict(pieces=1, layers=2, material="nomex", bareNeckToAnklesAndWristsMm=0, label="SFI3.2A", SFILevel=5)],
    "balaclavas": [dict(material="nomex", covers="headHairAndNeck")],
    "driverSocks": [dict(material="nomex", bareSuitToShoesMm=0)],
    "driverShoes": [dict(material="nomex", label="SFI3.3")],
    "driverGloves": [dict(material="nomex", palm="leatherOverFlameResistant")],
    "armRestraints": [dict(releasedBy="harnessBuckle", positionsWhereItSticks=0, madeBy="commercial")],
    # IC
    "lowIntakeParts": [dict(SHIELD_B, uncoveredFromSideMm=0, uncoveredFromRearMm=0)],
    "restrictor": dict(bore="circular", otherAirInletsMm2=0, material="aluminum", movingParts=0, playInMountMm=0),
    "forcedInduction": [dict(intercooler="waterToAir", throttleAlongIntakeMm=400, intercoolerAlongIntakeMm=401, heatGoesTo="ambientAir", coolantAdditivesPercent=0, greatestAreaToThrottleMm2=2825)],
    "boostValvesAndCoolers": [dict(restrictorAlongIntakeMm=100, alongIntakeMm=101, engineAlongIntakeMm=102, airLetInMm2=0)],
    "ventsToIntake": [dict(joinsAlongIntakeMm=99, restrictorAlongIntakeMm=100)],
    "throttleCables": [dict(greatestFrictionN=5, weakestReturnForceN=6, makersLeastBendRadiusMm=50, leastBendRadiusMm=50, pullOffAxisDeg=5, makersGreatestOffAxisDeg=5, gapToExhaustMm=50, gapToExhaustStreamMm=10,
                            atTheFeet="conduit")],
    "throttleFailures": [dict(part="returnSpring", holdingOpenNmm=50, stillClosingNmm=51), dict(part="cable", holdingOpenNmm=50, stillClosingNmm=51)],
    "refuelling": dict(volumeNotFilledMl=0, airPocketMl=0, spillRunsTo="groundOutside"),
    "fuelTank": dict(TANK),
    "sightTube": dict(material="fluoropolymer", visibleHeightMm=125, insideDiameterMm=6, bottomAboveTankMm=0),
    "clearFillerNecks": [dict(material="glass", hottestNeighbourC=90, shieldToHeat="metalShield", endsBeadedOrRidged=2)],
    "fuelLevelLine": dict(belowVisibleTopMm=25, madeBy="engraved"),
    "sightTubeViewers": [dict(hiddenHeightMm=0, partsToTakeOff=0, aid="none")] * 2,
    "fillerAccess": dict(clearWidthMm=250, clearDepthMm=250, clearHeightMm=350, canToOpeningMm=250, partsToTakeOff=0),
    "fuelVentLines": [dict(checkValve="fitted", valveShutsByKPa=2, invertedHeadKPa=2, valveHoldsKPa=2, endOutsideBodyworkMm=5)],
    "exhaustNeighbours": [dict(NO_CONTACT, part=p) for p in ("fuelSystem", "oilSystem", "brakeLine")] + [dict(INSULATED, part="battery")],
    "exhaustOutsideBody": [dict(guard="metalGuard", reachableAreaMm2=0, guardOutsideC=60)],
    "exhaustOutsides": [dict(outside="bareMetal")],
    "exhaustTuningDevices": [dict(setBy="hand", toolsNeeded=1)],
    "exhaustConnections": [{"from": "cylinderHead"}],
    "starter": dict(place="onVehicle", fedBy="onboardBattery", crankingTorqueNm=10, starterTorqueNm=10),
    "switchSymbols": [dict(beside=s, sign="redSparkOnWhiteEdgedBlueTriangle", toSwitchMm=160) for s in ("primaryMasterSwitch", "cockpitMainSwitch")],
    "cockpitMainSwitchUse": [dict(fromShoulderMm=600, armReachMm=600, toSteeringWheelRimMm=160, thingsInTheWay=0)],
}

NOT_WELDED = dict(alloy="6061-T6", modulusUsedMPa=69000, welded=False, wallMm=2, yieldUsedMPa=240, ultimateUsedMPa=290)
WELDED = dict(NOT_WELDED, welded=True, wallMm=3, asWeldedYieldMPa=115)
TREATED = dict(WELDED, treatmentAfterWelding="solutionAndAged", heatedByTeamAfterwards=False, treatmentRecord="facilityProcessAndFixturing")
AS_WELDED = dict(WELDED, yieldUsedMPa=115, ultimateUsedMPa=175, treatmentAfterWelding="none")
ABOVE_BRACE = dict(mount="aboveExtraBracing", mountFailsAtN=999, permittedLoadN=1000, lengthwaysGapToTubeMm=5, **TUBE_C)

# fields added to every item of a section that other rules read too
MORE = {
    "aluminumTubes": NOT_WELDED, "harnessHardware": dict(changesSinceMaker=0), "brakeLightVisibility": dict(offCenterlineMm=50), "externalItems": ABOVE_BRACE,
    "objectsAheadOfPlate": dict(forceN=5000),
}
LOW_PLANE = dict(lowPlaneAboveSideImpactMm=175, lengthInLowPlaneMm=200, widthInLowPlaneMm=200)
BONDED = dict(attachment="bonded", bondShearN=110001)

OTHER_WAYS = {
    "plain": {},
    "composite": {
        "aluminumTubes": [AS_WELDED], "externalItems": [dict(mount="tabsAtBraceNode", pivot="free", lengthwaysGapToTubeMm=5, axisClearanceToDriverMm=20)],
        "plateAttachment": dict(method="laminated", platePosition="aheadOfOuterSkin", uncoveredAreaMm2=0, shearStrengthN=120001), "plateSides": [dict(beyondTubeOutsideMm=0)] * 4,
        "bulkheadOutline": dict(widthMm=500, heightMm=350, diagonal="cornerToCorner", diagonalEndsN=30000, **SHIELD_B),
        "upperBulkheadSupports": [dict(aboveSideImpactMm=101, loadPathToMainHoop="addedMember", openPanelsInPath=0)] * 2,
        "frontHoopLean": dict(leanRearwardDeg=11, rearwardBraces=2, bracesEndAt="triangulatedNode"),
        "shoulderBeltMounts": [dict(method="boltedToMonocoque", testedToN=15000)] * 2, "tankShields": [dict(SHIELD_EQUAL, against=s, tankUncoveredMm=0) for s in ("left", "right", "rear")],
        "headRestraints": [dict(RESTRAINT, heightMm=279, areaMm2=23500, heightAdjustmentMm=175, lengthwaysAdjustmentMm=0, thicknessesCarried=2, upperMountFromTopMm=69, lowerMountFromBottomMm=69)],
        "steeringParts": [dict(PART, part=p, jointToNext="bolted") for p in ("steeringWheel", "column", "rack", "leftTieRod", "rightTieRod")],
    },
    "electronic": {
        "aluminumTubes": [dict(TREATED), dict(TREATED, alloy="6063-T6", yieldUsedMPa=115)], "throttleCables": [],
        "antiSubmarineBelts": dict(harnessPoints="five", aheadOfChestToGroinLineDeg=20, fixing="wrapped", beltAboveFrameBottomMm=1),
        "plateAttachment": dict(method="bolted", bolts=8, leastBoltSpacingMm=50, pulloutN=15000, boltBendingN=15000, tearoutN=15000, **M8), "plateSides": [dict(beyondTubeOutsideMm=0)] * 4,
        "bulkheadOutline": dict(widthMm=400, heightMm=351, diagonal="xBrace", diagonalEndsN=30000, **SHIELD_EQUAL),
        "helmetPositions": [dict(driver=d, mainHoopBraces="forward", gapToHoopLineMm=50, behindMainHoopMm=0) for d in ("95thMale", "team")],
        "wheelMounts": [dict(nuts=2, retainer="none")], "openTubeEnds": [dict(at="rollHoopLowerEnd", closedBy="nothing")],
        "bentTubes": [dict(use="upperSideImpact", odMm=35, wallMm=1.2, supportOdMm=25.4, supportWallMm=1.2, supportFromFarthestPointMm=12.7, supportEndsAt="chassisNode")],
        "seatProtection": dict(lowestTubeTopMm=101, seatLowestMm=100, tubeUnderLowestPoint="lengthways", **TUBE_B), "forcedInduction": [], "boostValvesAndCoolers": [], "ventsToIntake": [],
        "brakeSystem": dict(REST["brakeSystem"], reservoirs=1, sharedReservoir="OEMDivided"), "heatPathsToDriver": [dict(INSULATED)], "lithiumFirewalls": [], "throttleMechanisms": [],
        "batteries": [dict(BATTERY, chemistry="leadAcid", cell="wet", place="outsideDriverCompartment"), dict(BATTERY, chemistry="lithium", cell="dry", casing="plainPlastic", builtAs="commercialOEMReplacement",
                      marking="makerAndModel", greatestCurrentA=200, datasheetCurrentA=200, greatestVoltageV=14, datasheetVoltageV=14)],
        "fireExtinguishers": [dict(EXTINGUISHER, place="paddock", ratingSystem="AS1850", ratingB=20)], "onboardFireSystems": [dict(madeBy="commercial")],
        "cameraMounts": [dict(heldBy="metalClamp", sharpEdges=0, cameraKg=0.25, strengthN=49.05, mountedOn="frame", securingPoints=1, sidesSecured=1, tether="none")],
        "driverSuits": [dict(pieces=1, layers=2, material="nomex", bareNeckToAnklesAndWristsMm=0, label="FIA8856-2018")], "lowIntakeParts": [dict(SHIELD_EQUAL, uncoveredFromSideMm=0, uncoveredFromRearMm=0)],
        "fuelTank": dict(TANK, wall="flexible", container="rigid", tankOutsideContainerMm=0), "clearFillerNecks": [dict(material="glass", hottestNeighbourC=60, endsBeadedOrRidged=2)],
        "exhaustTuningDevices": [dict(setBy="engineController", toolsNeeded=0)], "wetTires": [dict(groovesMadeBy="makersMold", treadDepthMm=2.4)],
    },
    "other": {
        "plateAttachment": dict(method="bonded", bulkheadOpenings=0, unbondedAreaMm2=0, shearStrengthN=120001, peelStrengthN=120001), "plateSides": [dict(beyondTubeOutsideMm=0)] * 4,
        "antiSubmarineBelts": dict(harnessPoints="six", mountedAt="nearLapAnchors", toLapAnchorMm=160, route="underDriverAndRoundGroin", fixing="bolt"),
        "forcedInduction": [dict(intercooler="airToAir", throttleAlongIntakeMm=400, intercoolerAlongIntakeMm=401, heatGoesTo="ambientAir", greatestAreaToThrottleMm2=2825)],
        "harnessTabs": [dict(TAB, belts=1, pulloutN=15000, tearoutN=15000, heldBy="bolts", shear="double", bolts=2, boltStandard="SAE", boltGrade=5, boltDiameterMm=6.35)],
    },
    "third": {
        "plateAttachment": dict(method="bolted", bolts=8, leastBoltSpacingMm=50, pulloutN=15000, boltBendingN=15000, tearoutN=14999, attenuatorAttachmentN=100000, totalTearoutN=100001, **M8),
        "forcedInduction": [dict(intercooler="none", greatestAreaToThrottleMm2=2825)],
    },
}


def extend(cars):
    """The cars with the sections of this file."""
    custom = copy.deepcopy(cars["composite"]["impactAttenuator"])   # of foam in two segments, welded: F.8.5.2 wants foam bonded
    bolted = copy.deepcopy(cars["plain"]["impactAttenuator"])
    support = copy.deepcopy(cars["plain"]["aluminumTubes"][0])
    for name, car in cars.items():
        car.update(copy.deepcopy(REST))
        for sect, fields in MORE.items():
            items = car.get(sect, [])
            for item in items if isinstance(items, list) else [items]:
                item.update({k: v for k, v in copy.deepcopy(fields).items() if k not in item})
        for base in {"other": ["composite"], "third": ["electronic"]}.get(name, []) + [name]:
            car.update(copy.deepcopy(OTHER_WAYS[base]))
        car["aluminumTubes"] = [dict(support, **tube) for tube in car["aluminumTubes"]]
        car["impactAttenuator"].update(LOW_PLANE)
    cars["plain"]["impactAttenuator"] = dict(type="standardFoam", modified=False, peakForceN=95000, attachment="bonded", bondShearN=95001, unbondedFaceMm2=0)
    cars["plain"]["antiIntrusionPlate"].update(thicknessMm=1.5, section="solid")
    cars["composite"]["impactAttenuator"].update(core="composite", segments=1)
    cars["electronic"]["impactAttenuator"] = dict(dict(custom, attachment="bonded", peakForceN=95000), bondShearN=95001, unbondedFaceMm2=0, **LOW_PLANE)
    cars["electronic"]["antiIntrusionPlate"] = dict(material="aluminum", thicknessMm=4, section="solid")
    cars["other"]["impactAttenuator"].update(BONDED, bondAreaCountedMm2=20000, preCrushedAreaMm2=20000)
    cars["third"]["impactAttenuator"] = dict({k: v for k, v in custom.items() if k not in ("shortestWeldMm", "longestWeldGapMm", "allSegmentsBonded", "core", "segments", "attachment", "peakForceN")}, core="other", segments=1, peakForceN=95000, **LOW_PLANE,
                                             **{k: v for k, v in bolted.items() if k not in ("type", "modified", "peakForceN")})
    return cars
