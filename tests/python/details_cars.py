"""Made-up sets of design details for the tests of details-check. They are not a real car.

PLAIN: a tube frame, a mechanical throttle, port injection, with one of each optional thing.
COMPOSITE: a monocoque with composite panels, and a custom attenuator and composite plate.
ELECTRONIC: an electronic throttle, and direct injection.
OTHER: the other way to meet each rule that has two.
"""

import copy

import details_rest

M8 = dict(boltStandard="metric", boltGrade=8.8, boltDiameterMm=8)
SIZE_B = dict(material="steel", inertiaMm4=8509, areaMm2=114, odMm=25.4, wallMm=1.2)
SIZE_C = dict(material="steel", inertiaMm4=6695, areaMm2=91, odMm=25.4, wallMm=1.2)
ENERGY = dict(steelEnergyJ=100, energyJ=120)


def equivalent(application, area, inertia, od, n=1):
    """Just above the steel tube it stands in for."""
    k = 1.01 * n
    return dict(application=application, tubesReplaced=n, bendingStiffnessNmm2=k * 200000 * inertia, bendingYieldNmm=k * 305 * inertia / (od / 2),
                bendingUltimateNmm=k * 365 * inertia / (od / 2), tensionYieldN=k * 305 * area, tensionUltimateN=k * 365 * area, **ENERGY)


SIDE = equivalent("sideImpact", 114, 8509, 25)
SUPPORT = equivalent("structural", 91, 6695, 25)
HOOP = equivalent("shoulderHarnessBar", 173, 11320, 25)
BENT = equivalent("bentUpperSideImpact", 126, 18015, 35)
JOINT = dict(attachment="welded", bracingTubes=1, bracedOnBothSidesByTriangles=True)
DRIVER = dict(shortestHipToPedalMm=780, longestHipToPedalMm=1010, seatWidthMm=420, shortestHarnessMm=600, longestHarnessMm=1100)

PLAIN = {
    "equivalency": [dict(SIDE, baselineMaterial="steel"), dict(HOOP, baselineMaterial="steel"), dict(BENT, baselineMaterial="steel")],
    "steelProperties": dict(youngsModulusMPa=200000, yieldMPa=305, ultimateMPa=365, weldedYieldMPa=180, weldedUltimateMPa=300),
    "weldedReinforcements": [dict(kind="insert", tubeStrengthN=30000, reinforcedStrengthN=31000, tubeInertiaMm4=8509, reinforcedInertiaMm4=9000,
                                  tubeWallMm=1.6, insertWallMm=2, insertOdMm=22, tubeOdMm=25.4, endsWelded=2)],
    "structuralWelds": [dict(id="all", afterWelding="asWelded")],
    "aluminumTubes": [SUPPORT],
    "chassisTypeJoints": [dict(M8, strengthAnyDirectionN=30000, method="bolted", removableNut=True, boltDiameterMm=None)],
    "tubeBends": [dict(id="main hoop", surface="smooth", shape="continuousCurve")],
    "segmentedBends": [dict(endCut="mitred", openEnds=0)],
    "structuralBonds": [dict(adhesiveStrengthUsedMPa=10, adhesiveStrengthOnFirstMPa=12, adhesiveStrengthOnSecondMPa=10)],
    "templatePlacement": [dict(seatFromRearmostMm=0, pedalsFromForwardmostMm=0, hipCentreToPedalFaceMm=915, hipCentreToSeatBottomMm=100,
                               shoulderCentreToSeatBackMm=100, headCircleToHeadRestraintMm=25)],
    "frontHoopPieceJoints": [JOINT],
    "frontHoopInspectionHole": dict(diameterMm=4, place="reachable"),
    "mainHoopBraceEnds": [dict(attachment="welded", loadN=20000, strengthN=21000)],
    "headRestraintMounts": [dict(attachedTo="mainHoop")],
    "engineAndSuspensionMounts": [dict(member="mainHoop", heightMm=400, highestOtherNodeMm=400)],
    "externalItems": [dict(axisClearanceToDriverMm=20)],
    "boltedBraceJoints": [
        dict(boltStandard="metric", boltGrade=9.8, boltDiameterMm=10, type="doubleLug", holeFit="close", holeMm=10, edgeDistanceMm=15, lugMaterial="steel",
             lugThicknessMm=4.5, lugWidthMm=25, lugLengthMm=28, shortestLugThatFitsMm=28, capMaterial="steel", capThicknessMm=4.5),
        dict(boltStandard="SAE", boltGrade=8, boltDiameterMm=7.9375, type="sleevedButt", holeFit="transition", sleeveLengthMm=75, sleeveShorterSideMm=37.5,
             sleevePosition="outside", sleeveFit="close", sleeveWallMm=2)],
    "bracingPlates": [dict(material="steel", thicknessMm=2)],
    "steeringProtection": dict(primaryStructureBottomMm=200, primaryStructureTopMm=260, rackMountsBottomMm=205, rackMountsTopMm=255),
    "tubesBesideNeck": [dict(guard="sheetMetal", guardAttachedTo="frame", gapUnderTubeMm=60, guardHeightMm=60)],
    "componentProtection": [dict(SIZE_C, method="triangulatedTubes", everyPanelTriangulated=True), dict(SUPPORT, method="equivalentStructure")],
    "bulkheadCorners": [dict(supportTubes=1, attachment="weldedAllRound")] * 3 + [dict(supportTubes=1, attachment="bolted", boltStandard="metric", boltGrade=8.8)],
    "sideImpactPieceJoints": [JOINT],
    "onShoulderHarnessBar": [dict(item="shoulderHarness")],
    "mainHoopBraceLowerEnds": [dict(endCut="mitred", meets="lowerSupportTube")] * 2,
    "frontImpactJoints": [dict(joint=j, transverseLoadN=5000, transverseStrengthN=6000, verticalLoadN=5000, verticalStrengthN=6000)
                          for j in ("attenuatorToPlate", "plateToBulkhead")],
    "antiIntrusionPlate": dict(material="steel"),
    "impactAttenuator": dict(type="standardFoam", modified=False, peakForceN=95000, attachment="bolted", bolts=8, leastBoltSpacingMm=50, pulloutN=15000,
                             tearoutN=15000, boltBendingN=15000, boltedTo="primaryStructure", **M8),
    "frontBodyworkMounts": [dict(mountAheadOfPlateMm=0, tabAheadOfPlateMm=25)],
    "objectsAheadOfPlate": [dict(forceFrom="calculation", forceN=5000, fastenerShearN=5000, tearoutN=7000, linkBucklingN=8000, totalForceN=100000),
                            dict(forceFrom="test", forceN=6000, testedWith="attenuatorNotAttached", totalForceN=101000)],
    "compositeStructures": [],
    "chassis": dict(type="tubeFrame"),
    "driverSizes": [dict(DRIVER, driver="5thFemale", neededHipToPedalMm=800, hipWidthMm=360, farthestControlFromShoulderMm=600, armReachMm=620, neededHarnessMm=700),
                    dict(DRIVER, driver="95thMale", neededHipToPedalMm=1000, hipWidthMm=400, farthestControlFromShoulderMm=600, armReachMm=760, neededHarnessMm=1000)],
    "visibility": dict(highestObstructionAheadMm=700, eyeHeightMm=850, fieldOfVisionLeftDeg=100, fieldOfVisionRightDeg=100, mirrorsNeeded=True, mirrorMount="rigid",
                       mirrorAdjustmentLocks=True),
    "steeringRackMount": dict(attachment="bolted", attachedTo="weldedBracket"),
    "legStations": [dict(legsTopMm=400, tubesTopMm=420, tubesBottomMm=100, legsBottomMm=110, legsHalfWidthMm=140, tubesHalfWidthMm=150)] * 4,
    "movingPartsInFootwell": [dict(shield="metalSheet", uncoveredAreaMm2=0)],
    "controlUse": [dict(control=c, armsOutermostMm=250, sideImpactBottomMm=100, armsLowestMm=300) for c in ("steering", "gearChange", "cockpitMainSwitch")],
    "hotParts": [dict(surfaceC=300, distanceFromDriversReachMm=0, insulatedSurfaceC=60), dict(surfaceC=300, distanceFromDriversReachMm=10)],
    "floor": dict(frontGapToPedalsMm=0, rearGapToFirewallMm=0, sideGapMm=2, largestOpeningMm=3),
    "harnessHardware": [dict(hardware="makersOwn", threading="makersPattern", makersTailMm=75, tailMm=80, makersTorqueNm=40, torqueNm=40)],
    "beltGuides": [SIZE_B],
    "harnessRuns": [dict(separatedFromHazardsBy="firewall")],
    "lapBeltFit": [dict(beltTopEdgeMm=200, hipBoneMm=220, thighTopMm=200)],
    "brakeParts": [dict(inPlaneOfDrivetrain=True, drivetrainShield="scatterShield", collisionProtection="insideFrame")],
    "brakeSmallParts": [dict(heldByASecondFastener=False, reachIfLooseMm=10, gapToMovingPartsMm=20)],
    "brakeOverTravelSwitch": dict(usualPedalTravelMm=40, switchTravelMm=60, greatestPedalTravelMm=80),
    "brakeLightVisibility": dict(hiddenAreaMm2=0, axisFromRearwardDeg=0, luminousIntensityCd=60),
    "finalDriveParts": [dict(exposed=True, shield="steel", arcNeededDeg=270, arcCoveredDeg=270, fragmentEnergyJ=100, shieldEnergyJ=100)],
    "beltDrives": [dict(shieldMaterial="aluminumAlloy", shieldThicknessMm=3, beltWidthMm=20, shieldWidthMm=34, centreOffsetMm=0, shieldMovesWith="pulleys")],
    "fluidOpenings": [dict(closure="open", fluidAtOpeningTilted45LeftMm=-5, fluidAtOpeningTilted45RightMm=-5), dict(closure="sealed")],
    "leakPaths": [dict(drainsTo="outside", pocketVolumeMl=0, separatedFromDriverBy="firewall")],
    "absorbentsAndOpenTrays": [dict(compartment="engine", bottomMm=2000), dict(compartment="nose")],
    "poweredAirDevices": [dict(drawsAirFrom="radiator", blowsAirTo="rear")],
    "bodyworkOpenings": [dict(opening="cockpitOpening"), dict(opening="frontSuspension", gapRoundPartMm=25)],
    "transponder": [dict(typeOnEventList=True, needsPower=True, wiredToSupply=True, heightMm=400, greatestHeightMm=600, leastGapToMetalMm=50, gapToMetalMm=60, orientation="asSpecified")],
    "underwear": dict(material="fireRetardant", trousers="long", sleeves="long"),
    "throttleControl": dict(type="mechanical"),
    "gasSystems": [dict(gas="air", cylinderMadeBy="commercial", greatestPressureBar=200, cylinderRatedBar=300, certifiedBy="accreditedLaboratory", marking="stamp", regulatorMountedOn="cylinder",
                        reliefPressureBar=250, reliefAdjustable=False, lineRatedBar=200, fittingRatedBar=200, heatProtection="insulated", cylinderGreatestC=50, cylinderRatedC=60,
                        gapToExhaustMm=25, cylinderMaterial="composite", exhaustShieldMm=0.4, mounting="boltedBand", sideViewGapToDriverMm=50, topMm=300, axisClearanceToDriverMm=100,
                        leastDepthInsideFrameEnvelopeMm=10, inPlaneOfRotatingParts=False, shieldMaterial="aluminum", shieldThicknessMm=1, shieldGapMm=25)],
    "hydraulicPartsNotBrakes": [dict(pressureKPa=5000, lineOfSightToDriverMm=0, lineOfSightToOutsideMm=0, shieldMaterial="steel", shieldThicknessMm=1)],
    "engines": [dict(kind="piston", strokes=4, displacementCc=599)],
    "powertrain": dict(totalDisplacementCc=599, otherDriveMotors=0),
    "restrictorAccess": dict(restrictorMm=20, clearPathMm=20, partsRemovedWith="handTools"),
    "otherAgentsToEngine": [],
    "tankDrain": dict(by="drainPlug", fuelLeftL=0.1),
    "fuelCap": dict(lock="threaded", invertedHeadKPa=3, holdsKPa=30),
    "fuelVents": [dict(valve="none", ventOpeningMm=600, surfaceAtVentCorneringMm=590, surfaceAtVentAcceleratingMm=590, surfaceAtVentBrakingMm=590), dict(valve="rolloverValve")],
    "fuelLineRuns": [{"heldBy": "clamp", "heldTo": "frame", "longestFreeLengthMm": 300, "inPlaneOfRotatingParts": False, "collisionProtection": "insideFrame", "class": "low",
                      "linePressureBar": 4, "afterBoostPump": False}],
    "fuelInjection": [dict(pressureBar=4, into="port")],
    "exhaustOutlets": [dict(points="rearward")],
    "cockpitRear": dict(closedBy="firewall"),
    "sound": dict(idleDbc=103, greatestDbc=110, testSpeedRpm=11000, measuredUpToRpm=11000),
}
del PLAIN["chassisTypeJoints"][0]["boltDiameterMm"]

PLY = dict(unidirectionalPlies=1, unidirectionalPliesOutermost=0, unidirectionalPliesNextToCore=0, testedDirectionOffNormalDeg=2, monocoqueTaperDeg=3,
           bendingTestDirectionDeg=0, weakestDirectionRatio=0.5)
PLATES = dict(method="mechanical", plateThicknessMm=2, platesParallelToTubeSides=2, sidesGusseted=2)
PART_N = {k: 30000 for k in ("laminateStrengthN", "bracketStrengthN", "backingPlateStrengthN", "insertStrengthN", "bearingStrengthN", "weldStrengthN")}
MOUNT = dict(PART_N, strengthAnyDirectionN=45000, bolts=2, placesPerSide=2, place="top", laminateShearFrom="perimeterShearTest", backingMaterial="steel", backingThicknessMm=2,
             plateShape="nearOval", cutouts=0, holeMm=8, edgeDistanceMm=12, core="solidEnclosedInsert", laminateToSideImpact="continuousWithCore", **M8)

COMPOSITE = dict(copy.deepcopy(PLAIN), **{
    "chassis": dict(type="monocoque"),
    "compositeStructures": [SIDE],
    "compositeSummary": dict(plySchedulesInRegulatedRegions=1),
    "laminateTests": [dict(engravedDateAndName=True, resultsYear=2027, monocoqueYear=2027, comparisonTestDay=10, testDay=11, panelWidthMm=275, panelLengthMm=500, topSkinAreaMm2=300,
                           bottomSkinAreaMm2=300, edges="bare", shape="flat", panelCoreMm=20, thinnestCoreUsedMm=10, thickestCoreUsedMm=20, deflectionUsedMm=50, energyFrom="integral")],
    "comparisonTest": dict(SIZE_B, tubes=2, displacementMm=19, energyUpToMm=19, energyFrom="integral", derivedModulusMPa=170000),
    "bendingFixture": dict(sameForBothTests=True, applicatorMaterial="metal", applicatorRadiusMm=50, supportSpanMm=400, supportShape="round", sampleWidthMm=275, applicatorWidthMm=300,
                           betweenApplicatorAndSample="nothing"),
    "perimeterShearTests": [dict(punchMm=25, punchShape="flat", sampleWidthMm=100, sampleLengthMm=100, sampleCoreMm=20, usedCoreMm=20, sampleSkinMm=1, usedSkinMm=1, sameMaterialsAndProcess=True,
                                 fixtureHoleMm=32, holeOffsetMm=0, clamped=False, filletMm=1, skinStrengthReadAt="firstPeak", region=r, greatestForceN=f)
                            for r, f in (("frontBulkheadSupport", 4000), ("sideImpact", 7500))],
    "lapJoints": [dict(skinUltimateMPa=400, skinSectionMm2=100, bondShearMPa=20, smallestBondAreaMm2=2100, sampleSkinMm=1, usedSkinMm=1, sameMaterialsAndProcess=True, bondAreas=1,
                       pulledInShear=True, pulledInPeel=True)],
    "plySchedules": [PLY],
    "equivalenceCalculations": [dict(flatPanelRequired=True, about="laminateNeutralAxis", sameLaminateAsChassis=True, geometry="flat"), dict(flatPanelRequired=False, geometry="actual")],
    "monocoqueZones": [dict(equivalent("sideImpact", 114, 8509, 25, 3), zone="sideImpactZone", construction="composite", propertiesFrom="laminateTests", verticalSideImpact=False, inspectionHoleMm=4,
                            holeStressMPa=50, zoneGreatestStressMPa=100)],
    "monocoqueCorners": [dict(fill="core")],
    "monocoqueSeams": [dict(joint="scarf", adhesive="structural", seamLengthMm=2000, bondedLengthMm=2000)],
    "coreJoints": dict(joints=6, joinedWithCoreSplice=6),
    "monocoqueBulkhead": dict(stiffnessAboutVerticalNmm2=200000 * 8509, stiffnessAboutLateralNmm2=200000 * 8509, sectionLegMm=25, supportsAntiIntrusionPlate=True, perimeterShearNPerMm=316),
    "monocoqueBulkheadSupport": dict(stiffnessNmm2=6 * 200000 * 6695, verticalSideStiffnessNmm2=200000 * 6695, perimeterShearN=4000, shearFrom="physicalTest"),
    "frontHoopToMonocoque": [PLATES, dict(method="fullyLaminated", coreRoundHoop="tightAllRound", equivalentMounts=6, laminatePath="outerSkinRoundHoopToOuterSkin", inspectionGapMm=25)],
    "hoopBendsAndNodes": [dict(hoop=h, topCentre=False, aboveMonocoque=False, distanceToAttachmentMm=25, attachmentStrengthN=30000) for h in ("front", "main")],
    "monocoqueSideImpact": dict(zoneHeightMm=290, floorShare=0.5, zoneRearXMm=-100, mainHoopXMm=0, frontHoopXMm=800, zoneFrontXMm=800, verticalStiffnessNmm2=2 * 200000 * 8509,
                                verticalTensionYieldN=2 * 305 * 114, verticalTensionUltimateN=2 * 365 * 114, openingsBelow345Mm=0, floorCalculatedAs="flatPanel", perimeterShearN=7500,
                                shearFrom="physicalTest"),
    "mainHoopToMonocoque": [dict(PLATES, plateMaterial="steel")],
    "monocoqueAttachments": [dict(MOUNT, joins="mainHoop"), dict(MOUNT, joins="tubeFrame", distanceToNodeMm=25, brackets="twoPerpendicular"),
                             dict(MOUNT, joins="mainHoopBracing", bolts=1, boltDiameterMm=10, boltOnTubeCentreline=True, strengthAnyDirectionN=30000)],
    "harnessInMonocoque": [dict(belt="lap", strengthN=15000, distanceToOtherBeltMountMm=125, strengthFrom="physicalTest", sameLayupAndBracket=True, fixtureEdgeToLoadMm=125, testAngleDeg=90,
                                nearFreeEdge=False),
                           dict(belt="shoulder", strengthN=15000, pairStrengthN=30000, strengthFrom="physicalTest", sameLayupAndBracket=True, fixtureEdgeToLoadMm=125, testAngleDeg=60,
                                installedAngleDeg=50, sampleLengthMm=300, builtSectionLengthMm=300, sampleWidthMm=200, builtSectionWidthMm=200, panelHeightMm=200, nearFreeEdge=True,
                                freeEdgeSupportedInTest=False)],
    "antiIntrusionPlate": dict(material="composite", strengthN=120000, loadedWidthMm=200, loadedHeightMm=100, strengthFrom="physicalTest", testYear=2027, baselineStrengthN=1, fixtureStrengthN=1,
                               baselineStiffnessNPerMm=1, fixtureStiffnessNPerMm=1),
    "objectsAheadOfPlate": [],
    "impactAttenuator": dict(type="custom", core="foam", peakForceN=110000, testsPassed=1, lengthMm=200, leastHeightInFirst200Mm=100, leastWidthInFirst200Mm=200, segments=2, allSegmentsBonded=True,
                             attachment="welded", shortestWeldMm=26, longestWeldGapMm=26, testMassKg=300, testSpeedMPerS=7, averageG=20, peakG=40, energyJ=7351, testYear=2027,
                             testedWithCarAttachment=True, testFixture="representativeSection", baselineStrengthN=1, fixtureStrengthN=1, baselineStiffnessNPerMm=1, fixtureStiffnessNPerMm=1,
                             clearanceBehindPlateMm=50, platePermanentDeflectionMm=25, testType="dynamic", testPlace="dedicatedFacility", supervisedBy="faculty", averageFrom="rawData",
                             peakFilter="CFC60", rawPeakG=41),
})

ANALOGUE = dict(signal="analogue", pullResistor="pullDown", openCircuitV=0, shortCircuitV=5, validFromV=0.5, validToV=4.5)
DIGITAL = dict(signal="digitalBus", detectsSensorFailure=True, detectsOutOfRange=True, detectsCorruptMessage=True, detectsLostMessage=True, timeoutMs=50)
SENSOR = dict(supply="own", ground="own", inspectionAccess="ownConnector")
LINE = PLAIN["fuelLineRuns"][0]

ELECTRONIC = dict(copy.deepcopy(PLAIN), **{
    "throttleControl": dict(type="electronic"),
    "acceleratorPedal": dict(worksSensors=True, returnSprings=2, countsSensorSprings=False, greatestReturnForceNeededN=5, weakestSpringForceN=10),
    "pedalSensors": [dict(SENSOR, openCircuitReadsPercent=0, **ANALOGUE), dict(SENSOR, pullResistor="pullUp", openCircuitReadsPercent=0, **DIGITAL), dict(SENSOR, openCircuitReadsPercent=0, **ANALOGUE)],
    "pedalSensorPairs": [dict(slopeDifference=0.5, offsetDifferenceV=0, leastDifferenceAbove10Percent=10)],
    "throttlePlausibility": dict(pedalSensorLimitPercent=10, pedalSensorDelayMs=100, pedalSensorAction="throttlePowerOff", votesWithTwoPedalSensors=True, pedalVoteLimitPercent=10,
                                 sensorFailureTreatedAsImplausible=True, throttleSensorLimitPercent=10, throttleSensorDelayMs=100, throttleSensorAction="throttlePowerOff",
                                 votesWithTwoThrottleSensors=True, throttleVoteLimitPercent=10, brakingThrottleLimitPercent=10, brakingThrottleDelayMs=1000,
                                 brakingThrottleAction="throttlePowerOff", brakingFuelCutDelayMs=1000, brakingCutsFuelAndIgnition=True, targetLimitPercent=10, targetDelayMs=1000,
                                 targetAction="throttlePowerOff", targetFuelCutDelayMs=1000, targetCutsFuelAndIgnition=True, errorCanBeSimulated=True, shutdownHeldMs=1000,
                                 shutdownReleasedAtPercent=2),
    "torqueCommandStages": [dict(detectsCorruptMessage=True, detectsLostMessage=True)],
    "brakeSensors": [dict(measures="brakePressure", inspectionAccess="ownConnector", otherConnectionsAffected=0, failureDelayMs=100, failureAction="throttlePowerOff", **s) for s in (ANALOGUE, DIGITAL)],
    "electronicThrottle": dict(unpoweredOpeningPercent=2, idleOpeningPercent=3, returnEnergySources=2, returnSprings=1, countsSensorSprings=False, greatestReturnTorqueNeededNm=0.1,
                               weakestSpringTorqueNm=0.2, blipsOnDownshift=True, blipNeedsDownshift=True, blipMs=200, blipOpeningPercent=30, plausibilityChecksCutBlip=True),
    "throttleSensors": [dict(SENSOR, measures="throttle", readsClosedPercent=0, readsWideOpenPercent=100, separateSensor=True, otherConnectionsAffected=0, **s) for s in (ANALOGUE, DIGITAL, ANALOGUE)],
    "brakePlausibilityDevice": dict(circuit="standalone", besidesThePlausibilityChecks=True, programmableParts=0, sensorSignals="direct", watchesHardBraking=True, throttleLimitPercent=10,
                                    bothDelayMs=1000, brakeSignalLossMs=100, throttleSignalLossMs=100, whenTripped="opensShutdownCircuit", resetBy="primaryMasterSwitch",
                                    suppliedFrom="primaryMasterSwitchOnly", contactWithoutPower="open", inspectionAccess="ownConnector", brakeSignalSeparable=True, throttleSignalSeparable=True,
                                    powerSeparable=True),
    "fuelInjection": [dict(pressureBar=150, into="cylinder")],
    "fuelLineRuns": [dict(LINE, construction="metalBraidedHose", fittings="threaded"),
                     dict(LINE, **{"class": "high"}, linePressureBar=150, afterBoostPump=True, construction="stainlessRigid", elastomericSeals=0, greatestFasteningPitchMm=100, heldTo="engine")],
    "highPressureFuel": dict(railHeldTo="cylinderHead", railHeldBy="bracketAndBolts", boltStandard="metric", boltGrade=8.8, railLoadN=500, railStrengthN=5000, pumpHeldTo="cylinderHead",
                             pumpMount="rigid", regulator="external", regulatorPlace="parallelToBoostPump"),
})

PROTECTOR = dict(primaryStructureBottomMm=230, primaryStructureTopMm=240, rackMountsBottomMm=205, rackMountsTopMm=255, protectorTopMm=255, protectorBottomMm=205, chassisWidthThereMm=300,
                 protectorWidthMm=300, attachment="bolted", boltsPerAttachment=2, attachmentStrengthN=30000, **M8)
OTHER = dict(copy.deepcopy(COMPOSITE), **{
    "chassisTypeJoints": [dict(strengthAnyDirectionN=30000, method="bonded", adhesiveStrengthUsedMPa=10, adhesiveStrengthOnFirstMPa=11, adhesiveStrengthOnSecondMPa=10)],
    "steeringProtection": dict(PROTECTOR, protector="steelTube", **SIZE_C),
    "antiIntrusionPlate": dict(material="composite", strengthN=120000, loadedWidthMm=200, loadedHeightMm=100, strengthFrom="laminateTests", bendingStrengthN=120000, perimeterShearStrengthN=120000),
    "impactAttenuator": dict(COMPOSITE["impactAttenuator"], core="honeycomb", panelsBetweenSegments=1),
    "lapJoints": [dict(COMPOSITE["lapJoints"][0], bondAreas=2, areasPerpendicular=True)],
    "monocoqueAttachments": [dict(MOUNT, joins="frontHoop", placesPerSide=3, place="middle", heightShareOfMonocoque=0.5, strengthAnyDirectionN=30000, backingMaterial="aluminum",
                                  steel2mmStiffnessNmm2=100, backingStiffnessNmm2=100, steel2mmStrengthN=20000)],
})
THIRD = dict(copy.deepcopy(ELECTRONIC), **{
    "steeringProtection": dict(PROTECTOR, protector="equivalent", bendingStiffnessNmm2=200000 * 6695, tensionYieldN=305 * 91, tensionUltimateN=365 * 91),
    "antiIntrusionPlate": dict(material="composite", strengthN=120000, loadedWidthMm=200, loadedHeightMm=100, strengthFrom="physicalTest", testYear=2027, chassisSectionTestedMm=50),
    "gasSystems": [dict({k: v for k, v in PLAIN["gasSystems"][0].items() if k != "exhaustShieldMm"}, reflectiveFoil=True, exhaustInsulationMm=8, inPlaneOfRotatingParts=True,
                        drivetrainShield="scatterShield")],
    "throttleSensors": [dict(s, supply="shared", detectsSupplyOffset=True) for s in ELECTRONIC["throttleSensors"][:2]],
    "fuelLineRuns": [dict(LINE, construction="reinforcedRubberHose", abrasionProtected=True, inPlaneOfRotatingParts=True, drivetrainShield="scatterShield")],
})

CARS = details_rest.extend({"plain": PLAIN, "composite": COMPOSITE, "electronic": ELECTRONIC, "other": OTHER, "third": THIRD})


def file(sections):
    return dict(sections, format="fsae-car-details", formatVersion=1)
