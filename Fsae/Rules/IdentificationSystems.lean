import Fsae.Rules.SightLines
import Fsae.Rules.Stability

/-!
# Attenuator mounting, frame details, identification, equipment and driver gear (`systems.json`)

`listed` compares a declared text with the names a rule accepts; any other text is undetermined, not a fail.
-/

namespace Fsae

abbrev attenuatorOf (d : Design) : AttenuatorSpec := (sys d).attenuator
abbrev frameOf (d : Design) : FrameSpec := (sys d).frameDetails
abbrev identityOf (d : Design) : IdentitySpec := (sys d).identity
abbrev equipmentOf (d : Design) : EquipmentSpec := (sys d).equipment

def textStr (o : Option String) : String := o.getD "not given"
def listStr : Option (List String) → String
  | none => "not given" | some [] => "none" | some l => ", ".intercalate l
def listed (id stmt what : String) (get : Design → Option String) (names : List String) : CheckEntry :=
  sysEntry id stmt what (fun d => Given (get d) fun s => s ∈ names) (fun _ => False) fun d => textStr (get d)

/-! ## Anti Intrusion Plate and Impact Attenuator -/

def L_F_8_2_3 : CheckEntry := sysEntry "F.8.2.3"
  ("the Anti Intrusion Plate is welded to the Front Bulkhead (plateAttachment) with welds of at least 25 mm (plateWeldLengthMm) and " ++
   "gaps no longer than the welds (plateWeldGapMm, 0 if continuous); other methods and the SES need evidence") "Anti Intrusion Plate"
  (fun d => (attenuatorOf d).plateFixing = some .welded ∧ Given (attenuatorOf d).weldLengthMm fun w => 25 ≤ w ∧ Given (attenuatorOf d).weldGapMm fun g => g ≤ w)
  (fun d => (attenuatorOf d).plateFixing = some .welded ∧ Given (attenuatorOf d).weldLengthMm fun w => w < 25 ∨ Given (attenuatorOf d).weldGapMm fun g => w < g)
  fun d => s!"welds {optStr (attenuatorOf d).weldLengthMm} mm, gaps {optStr (attenuatorOf d).weldGapMm} mm"
def L_F_8_4_3_a : CheckEntry := evidenceEntry "F.8.4.3.a" "the bulkhead diagonal's attachments carry 30 kN in any direction: evidence (its geometry is in layout-check)"

def StandardIA (d : Design) : Prop := (attenuatorOf d).kind ∈ [some .standardHoneycomb, some .standardFoam]
instance : DecidablePred StandardIA := fun d => by unfold StandardIA; infer_instance
def L_F_8_5_2 : CheckEntry := sysEntry "F.8.5.2" "a standard Impact Attenuator is bonded; any other attachment of one fails, and a custom one needs evidence" "Impact Attenuator"
  (fun d => StandardIA d ∧ (attenuatorOf d).fixing = some .bonded)
  (fun d => StandardIA d ∧ (attenuatorOf d).fixing ≠ none ∧ (attenuatorOf d).fixing ≠ some .bonded)
  fun d => if (attenuatorOf d).fixing = some .bonded then "bonded" else "not bonded, or not given"
def L_F_8_5_3_a : CheckEntry := evidenceEntry "F.8.5.3.a" "the bonding meets F.5.5: evidence"

/-- Shear the bond must exceed (N). -/
def bondNeeds (d : Design) : Option Rat := match (attenuatorOf d).kind with
  | some .standardHoneycomb => some 38500
  | some .standardFoam => some 95000
  | _ => none
/-- Area (mm²) of the attenuator box's rear face. -/
def attenuatorFaces (d : Design) : List Rat := (partsWith d .impactAttenuator).map fun p => (p.max.y - p.min.y) * (p.max.z - p.min.z)
/-- Bond strength in shear, at half the adhesive's reference value (F.5.5.3). -/
def bondN (area mpa : Rat) : Rat := area * mpa / 2
def BondHolds (d : Design) : Prop :=
  Given (bondNeeds d) fun n => Given (attenuatorOf d).bondAreaMm2 fun a => Given (attenuatorOf d).adhesiveMPa fun s =>
    n < bondN a s ∧ attenuatorFaces d ≠ [] ∧ ∀ f ∈ attenuatorFaces d, a ≤ f
def BondWeak (d : Design) : Prop :=
  Given (bondNeeds d) fun n => Given (attenuatorOf d).bondAreaMm2 fun a => Given (attenuatorOf d).adhesiveMPa fun s => bondN a s ≤ n
instance : DecidablePred BondHolds := fun d => by unfold BondHolds; infer_instance
instance : DecidablePred BondWeak := fun d => by unfold BondWeak; infer_instance
def L_F_8_5_3_b : CheckEntry := sysEntry "F.8.5.3.b"
  ("calculated: bondAreaMm2 (no more than the attenuator box's rear face) x adhesiveReferenceMPa x 0.5 (F.5.5.3) is over 38.5 kN for a " ++
   "Standard Honeycomb attenuator, 95 kN for Standard Foam; the adhesive's value for the two materials needs evidence") "bond"
  BondHolds BondWeak fun d => match (attenuatorOf d).bondAreaMm2, (attenuatorOf d).adhesiveMPa with
    | some a, some s => s!"{fmt3 (bondN a s)} N, needs over {optStr (bondNeeds d)} N; box face {", ".intercalate ((attenuatorFaces d).map fmt3)} mm²"
    | _, _ => "area or adhesive not given"
def L_F_8_5_3_c : CheckEntry := kindEntry "F.8.5.3.c" "the attenuator is honeycomb, so the rule for foam does not apply; otherwise evidence" "bond"
  (fun d => (attenuatorOf d).kind = some .standardHoneycomb) "honeycomb" "not declared honeycomb"
def L_F_8_5_3_d : CheckEntry := evidenceEntry "F.8.5.3.d" "only the pre-crushed area of a honeycomb attenuator counts as bonded: evidence"

/-- Boxes that reach ahead of the Anti Intrusion Plate, other than the attenuator and bodywork. -/
def aheadOfPlate (d : Design) : List Part := d.parts.filter fun p =>
  !([PartRole.antiIntrusionPlate, .impactAttenuator, .bodywork].contains p.role) &&
    (partsWith d .antiIntrusionPlate).any fun a => decide (a.max.x < p.max.x)
def L_F_8_7_1 : CheckEntry := sysEntry "F.8.7.1"
  ("no box but the attenuator and bodywork reaches ahead of the Anti Intrusion Plate, and objectsForwardOfPlate names nothing but nose " ++
   "cone or bodywork, so nothing adds to the attenuator's peak load; otherwise the calculation needs evidence. That the nose is light " ++
   "needs evidence") "items ahead of the plate"
  (fun d => partsWith d .antiIntrusionPlate ≠ [] ∧ StandardIA d ∧ aheadOfPlate d = [] ∧
    Given (attenuatorOf d).objectsForward fun l => ∀ x ∈ l, x ∈ ["nose cone", "bodywork"])
  (fun _ => False) fun d => s!"drawn: {if (aheadOfPlate d).isEmpty then "none" else ", ".intercalate ((aheadOfPlate d).map (·.name)).eraseDups}; declared: {listStr (attenuatorOf d).objectsForward}"

/-! ## Frame details -/

def L_F_5_3_1 : CheckEntry := kindEntry "F.5.3.1" "holesAtLeast4mm is empty: there is no hole for the SES to include; otherwise evidence" "regulated tubing"
  (fun d => (frameOf d).holes = some []) "no holes of 4 mm or more" "holes listed, or not given"
def L_F_5_3_3 : CheckEntry := declaredEntry "F.5.3.3" "the open ends of regulated tubing are not declared uncapped (openTubeEndsCapped false)" "regulated tubing"
  fun d => (frameOf d).openEndsCapped = some false
def L_F_5_5_1 : CheckEntry := evidenceEntry "F.5.5.1" "the adhesive and its strength suit both materials: evidence"
def L_F_5_5_2 : CheckEntry := evidenceEntry "F.5.5.2" "adhesive, age, expiry, preparation and equivalency are in the SES: evidence"
def NoExternal (d : Design) : Prop := (frameOf d).externalItems = some []
instance : DecidablePred NoExternal := fun d => by unfold NoExternal; infer_instance
def externalEntry (id : String) : CheckEntry := kindEntry id
  "externalItemsOnMainHoopBraces is empty: no External Item is mounted on the Main Hoop or its braces; otherwise evidence" "External Items" NoExternal "none" "items listed, or not given"
def L_F_5_11_2 : CheckEntry := externalEntry "F.5.11.2"
def L_F_5_11_4 : CheckEntry := evidenceEntry "F.5.11.4" "no engine or suspension mount is on the span of the Main Hoop or its braces above other nodes: evidence"
def L_F_5_11_5 : CheckEntry := externalEntry "F.5.11.5"
def L_F_5_11_6 : CheckEntry := evidenceEntry "F.5.11.6" "External Items do not point at the driver: evidence"

/-! ## VE.1 identification -/

def hasAll (o : Option (List String)) (xs : List String) : Prop := Given o fun l => ∀ x ∈ xs, x ∈ l
instance (o : Option (List String)) (xs : List String) : Decidable (hasAll o xs) := by unfold hasAll; infer_instance
def lacks (o : Option (List String)) (xs : List String) : Prop := Given o fun l => ¬∀ x ∈ xs, x ∈ l
instance (o : Option (List String)) (xs : List String) : Decidable (lacks o xs) := by unfold lacks; infer_instance

def L_VE_1_1_1_a : CheckEntry := sysEntry "VE.1.1.1.a" "the vehicle number is on the front, left and right (number.places)" "vehicle number"
  (fun d => hasAll (identityOf d).places ["front", "left", "right"]) (fun d => lacks (identityOf d).places ["front", "left", "right"]) fun d => listStr (identityOf d).places
def L_VE_1_1_1_b : CheckEntry := numEntry "VE.1.1.1.b" "the numbers are at least 150 mm high" "vehicle number" "mm" (fun d => (identityOf d).heightMm) fun x => 150 ≤ x
def L_VE_1_1_1_c : CheckEntry := listed "VE.1.1.1.c" "the font is \"block sans serif\"" "vehicle number" (fun d => (identityOf d).font) ["block sans serif"]
def L_VE_1_1_1_d : CheckEntry := sysEntry "VE.1.1.1.d" "the stroke and the spacing between numbers are at least 18 mm" "vehicle number"
  (fun d => (Given (identityOf d).strokeMm fun x => 18 ≤ x) ∧ Given (identityOf d).spacingMm fun x => 18 ≤ x)
  (fun d => (Given (identityOf d).strokeMm fun x => x < 18) ∨ Given (identityOf d).spacingMm fun x => x < 18)
  fun d => s!"stroke {optStr (identityOf d).strokeMm} mm, spacing {optStr (identityOf d).spacingMm} mm"
def TwoTone (d : Design) : Prop :=
  ((identityOf d).colour = some "white" ∧ (identityOf d).background = some "black") ∨ ((identityOf d).colour = some "black" ∧ (identityOf d).background = some "white")
instance : DecidablePred TwoTone := fun d => by unfold TwoTone; infer_instance
def L_VE_1_1_1_e : CheckEntry := sysEntry "VE.1.1.1.e" "the numbers are white on black or black on white" "vehicle number" TwoTone
  (fun d => (identityOf d).colour ≠ none ∧ (identityOf d).background ≠ none ∧ ¬TwoTone d) fun d => s!"{textStr (identityOf d).colour} on {textStr (identityOf d).background}"
def L_VE_1_1_1_f : CheckEntry := listed "VE.1.1.1.f" "the background is round, oval, square or rectangular" "vehicle number" (fun d => (identityOf d).shape) ["round", "oval", "square", "rectangular"]
def L_VE_1_1_1_g : CheckEntry := numEntry "VE.1.1.1.g" "the numbers are at least 25 mm from the edge of the background" "vehicle number" "mm" (fun d => (identityOf d).marginMm) fun x => 25 ≤ x
def L_VE_1_1_1_h : CheckEntry := declaredEntry "VE.1.1.1.h" "the numbers are not declared obscured" "vehicle number" fun d => (identityOf d).obscured = some true
def L_VE_1_1_2 : CheckEntry := declaredEntry "VE.1.1.2" "no extra letters or numerals are declared beside the number" "vehicle number" fun d => (identityOf d).extraCharacters = some true
def L_VE_1_2_a : CheckEntry := evidenceEntry "VE.1.2.a" "the school's name, or a unique, recognized abbreviation, is shown: evidence"
def L_VE_1_2_b : CheckEntry := sysEntry "VE.1.2.b" "the school name is at least 50 mm high on the left and right sides" "school name"
  (fun d => (Given (identityOf d).nameHeightMm fun x => 50 ≤ x) ∧ hasAll (identityOf d).nameSides ["left", "right"])
  (fun d => (Given (identityOf d).nameHeightMm fun x => x < 50) ∨ lacks (identityOf d).nameSides ["left", "right"])
  fun d => s!"{optStr (identityOf d).nameHeightMm} mm, {listStr (identityOf d).nameSides}"
def L_VE_1_2_c : CheckEntry := declaredEntry "VE.1.2.c" "the school name's background is not declared of low contrast" "school name" fun d => (identityOf d).nameContrast = some false
def L_VE_1_3 : CheckEntry := sysEntry "VE.1.3" "the SAE logo is on the front, or on both the left and right sides; that the place is prominent needs evidence" "SAE logo"
  (fun d => hasAll (identityOf d).logo ["front"] ∨ hasAll (identityOf d).logo ["left", "right"])
  (fun d => lacks (identityOf d).logo ["front"] ∧ lacks (identityOf d).logo ["left", "right"]) fun d => listStr (identityOf d).logo
def L_VE_1_4 : CheckEntry := sysEntry "VE.1.4" "the inspection sticker's area is at least 250 mm wide and 200 mm high; its place and clearness need evidence" "inspection sticker"
  (fun d => (Given (identityOf d).stickerWidthMm fun x => 250 ≤ x) ∧ Given (identityOf d).stickerHeightMm fun x => 200 ≤ x)
  (fun d => (Given (identityOf d).stickerWidthMm fun x => x < 250) ∨ Given (identityOf d).stickerHeightMm fun x => x < 200)
  fun d => s!"{optStr (identityOf d).stickerWidthMm} x {optStr (identityOf d).stickerHeightMm} mm"
def L_VE_1_5_1 : CheckEntry := evidenceEntry "VE.1.5.1" "the transponder or RFID tag works and is properly mounted: evidence"

/-! ## VE.2 equipment -/

def L_VE_2_1_1 : CheckEntry := kindEntry "VE.2.1.1" "the layout has a box tagged jackingPoint (its geometry is in layout-check)" "Jacking Point"
  (fun d => partsWith d .jackingPoint ≠ []) "listed" "none listed"
def L_VE_2_1_2_a : CheckEntry := evidenceEntry "VE.2.1.2.a" "the Jacking Point supports the car and fits the Quick Jacks: evidence"
def L_VE_2_1_2_b : CheckEntry := evidenceEntry "VE.2.1.2.b" "the Jacking Point is visible from 1 m behind the car: evidence"
def L_VE_2_1_2_c : CheckEntry := sysEntry "VE.2.1.2.c" "the Jacking Point is orange (jackingPoint.colour)" "Jacking Point"
  (fun d => (identityOf d).jackColour = some "orange") (fun d => (identityOf d).jackColour ≠ none ∧ (identityOf d).jackColour ≠ some "orange") fun d => textStr (identityOf d).jackColour
def L_VE_2_2_a : CheckEntry := declaredEntry "VE.2.2.a" "the push bar is not declared fixed to the car, or for fewer than two people" "push bar"
  fun d => (equipmentOf d).pushRemovable = some false ∨ Given (equipmentOf d).pushPeople fun n => n < 2
def L_VE_2_2_b : CheckEntry := declaredEntry "VE.2.2.b" "the push bar is not declared unable to stop the car or pull it back" "push bar"
  fun d => (equipmentOf d).pushStops = some false ∨ (equipmentOf d).pushPulls = some false
def L_VE_2_3_1 : CheckEntry := sysEntry "VE.2.3.1" "there are at least two fire extinguishers, one in the paddock and one with the push bar; an on board system in place of the second needs evidence" "fire extinguishers"
  (fun d => (Given (equipmentOf d).extinguishers fun n => 2 ≤ n) ∧ (Given (equipmentOf d).withPushBar fun n => 1 ≤ n) ∧ Given (equipmentOf d).inPaddock fun n => 1 ≤ n)
  (fun d => Given (equipmentOf d).extinguishers fun n => n < 1)
  fun d => s!"{optStr (equipmentOf d).extinguishers}: push bar {optStr (equipmentOf d).withPushBar}, paddock {optStr (equipmentOf d).inPaddock}"
def L_VE_2_3_2 : CheckEntry := declaredEntry "VE.2.3.2" "no hand held extinguisher is declared mounted on the vehicle" "fire extinguishers" fun d => (equipmentOf d).onVehicle = some true
def L_VE_2_3_3_a : CheckEntry := numEntry "VE.2.3.3.a" "each extinguisher holds at least 0.9 kg" "fire extinguishers" "kg" (fun d => (equipmentOf d).capacityKg) fun x => 9 / 10 ≤ x
def L_VE_2_3_3_b : CheckEntry := sysEntry "VE.2.3.3.b" "the medium is dryChemical or dryPowder; AFFF and halon fail" "fire extinguishers"
  (fun d => (equipmentOf d).medium ∈ [some "dryChemical", some "dryPowder"]) (fun d => (equipmentOf d).medium ∈ [some "AFFF", some "halon"]) fun d => textStr (equipmentOf d).medium
def L_VE_2_3_3_c : CheckEntry := declaredEntry "VE.2.3.3.c" "the extinguishers are not declared without a gauge" "fire extinguishers" fun d => (equipmentOf d).gauge = some false
def L_VE_2_3_3_d : CheckEntry := listed "VE.2.3.3.d" "the rating is one of the minimum ratings named; a larger one needs evidence" "fire extinguishers"
  (fun d => (equipmentOf d).rating) ["10BC", "1A 10BC", "34B", "5A 34B", "20BE", "1A 10BE"]
def NoCamera (d : Design) : Prop := (equipmentOf d).cameraMounts = some 0
instance : DecidablePred NoCamera := fun d => by unfold NoCamera; infer_instance
def cameraEntry (id : String) : CheckEntry := kindEntry id "camera.mounts is 0: there is no camera mount; otherwise evidence" "cameras" NoCamera "none" "mounts listed, or not given"
def L_VE_2_5_1 : CheckEntry := cameraEntry "VE.2.5.1"
def L_VE_2_5_2 : CheckEntry := cameraEntry "VE.2.5.2"
def L_VE_2_5_3 : CheckEntry := declaredEntry "VE.2.5.3" "no helmet camera or mount is declared" "cameras" fun d => (equipmentOf d).helmetCamera = some true
def L_VE_2_5_4 : CheckEntry := cameraEntry "VE.2.5.4"
def L_VE_2_5_5 : CheckEntry := cameraEntry "VE.2.5.5"

/-! ## T.2.9 and VE.3 driver -/

def L_T_2_9 : CheckEntry := sysEntry "T.2.9" "the roll bar padding meets SFI 45.1 or FIA 8857-2001 and is at least 12 mm thick; where the helmet can touch needs evidence"
  "roll bar padding" (fun d => (Given (equipmentOf d).paddingMm fun x => 12 ≤ x) ∧ (equipmentOf d).padding ∈ [some "SFI 45.1", some "FIA 8857-2001"])
  (fun d => Given (equipmentOf d).paddingMm fun x => x < 12) fun d => s!"{textStr (equipmentOf d).padding}, {optStr (equipmentOf d).paddingMm} mm"
def L_VE_3_1_1 : CheckEntry := evidenceEntry "VE.3.1.1" "the driver equipment is in good condition and fits: evidence"
def L_VE_3_1_3 : CheckEntry := declaredEntry "VE.3.1.3" "no synthetic undergarments are declared" "driver equipment" fun d => (equipmentOf d).synthetics = some true
def L_VE_3_2_1 : CheckEntry := declaredEntry "VE.3.2.1" "the helmet is not declared open faced or without its integrated visor" "helmet"
  fun d => (equipmentOf d).helmetClosed = some false ∨ (equipmentOf d).helmetVisor = some false
def L_VE_3_2_2 : CheckEntry := listed "VE.3.2.2" "the helmet's standard is one the rule names, written \"Snell SA2020\", \"SFI 31.1/2015\" or \"FIA 8860-2010\"; a newer FIA issue needs evidence" "helmet"
  (fun d => (equipmentOf d).helmet) (["K2015", "K2020", "M2015", "M2020D", "M2020R", "M2025D", "M2025R", "SA2015", "SA2020", "SA2025"].map ("Snell " ++ ·) ++
    ["SFI 31.1/2015", "SFI 41.1/2015", "FIA 8860-2010", "FIA 8859-2015"])
def suits : List String := ["SFI 3.2A/5", "SFI 3.2A/10", "SFI 3.2A/15", "SFI 3.2A/20", "SFI 3.4/5", "SFI 3.4/10", "SFI 3.4/15", "SFI 3.4/20",
  "FIA 1986", "FIA 8856-2000", "FIA 8856-2018"]
def L_VE_3_3_1 : CheckEntry := sysEntry "VE.3.3.1" "the suit is one piece, of at least two layers, to an SFI 3.2A or 3.4 rating of 5 or more, or FIA 1986, 8856-2000 or 8856-2018" "driver suit"
  (fun d => (equipmentOf d).suitPieces = some 1 ∧ (Given (equipmentOf d).suitLayers fun n => 2 ≤ n) ∧ Given (equipmentOf d).suit fun s => s ∈ suits)
  (fun d => (Given (equipmentOf d).suitPieces fun n => n ≠ 1) ∨ Given (equipmentOf d).suitLayers fun n => n < 2)
  fun d => s!"{textStr (equipmentOf d).suit}, {optStr (equipmentOf d).suitPieces} piece, {optStr (equipmentOf d).suitLayers} layers"
/-- Flame Resistant Materials that VE.3.1.2 names. -/
def flameResistant : List String := ["Carbon X", "Indura", "Nomex", "PBI", "Polybenzimidazole", "Proban"]
def L_VE_3_3_3 : CheckEntry := listed "VE.3.3.3" "the balaclava is of a Flame Resistant Material that VE.3.1.2 names" "balaclava" (fun d => (equipmentOf d).balaclava) flameResistant
def L_VE_3_3_4 : CheckEntry := listed "VE.3.3.4" "the socks are of a Flame Resistant Material that VE.3.1.2 names" "socks" (fun d => (equipmentOf d).socks) flameResistant
def L_VE_3_3_5 : CheckEntry := listed "VE.3.3.5" "the shoes meet SFI 3.3, FIA 8856-2000 or FIA 8856-2018" "shoes" (fun d => (equipmentOf d).shoes) ["SFI 3.3", "FIA 8856-2000", "FIA 8856-2018"]
def L_VE_3_3_6 : CheckEntry := declaredEntry "VE.3.3.6" "the gloves are not declared all leather" "gloves" fun d => (equipmentOf d).leatherGloves = some true
def L_VE_3_3_7_a : CheckEntry := evidenceEntry "VE.3.3.7.a" "the driver can release the arm restraints and get out unassisted: evidence"
def L_VE_3_3_7_b : CheckEntry := listed "VE.3.3.7.b" "the arm restraints are certified to SFI 3.3" "arm restraints" (fun d => (equipmentOf d).armRestraints) ["SFI 3.3"]

def identificationChecks : List CheckEntry := [
  L_F_8_2_3, L_F_8_4_3_a, L_F_8_5_2, L_F_8_5_3_a, L_F_8_5_3_b, L_F_8_5_3_c, L_F_8_5_3_d, L_F_8_7_1, L_F_5_3_1, L_F_5_3_3, L_F_5_5_1, L_F_5_5_2,
  L_F_5_11_2, L_F_5_11_4, L_F_5_11_5, L_F_5_11_6,
  L_VE_1_1_1_a, L_VE_1_1_1_b, L_VE_1_1_1_c, L_VE_1_1_1_d, L_VE_1_1_1_e, L_VE_1_1_1_f, L_VE_1_1_1_g, L_VE_1_1_1_h, L_VE_1_1_2, L_VE_1_2_a, L_VE_1_2_b,
  L_VE_1_2_c, L_VE_1_3, L_VE_1_4, L_VE_1_5_1, L_VE_2_1_1, L_VE_2_1_2_a, L_VE_2_1_2_b, L_VE_2_1_2_c, L_VE_2_2_a, L_VE_2_2_b, L_VE_2_3_1, L_VE_2_3_2,
  L_VE_2_3_3_a, L_VE_2_3_3_b, L_VE_2_3_3_c, L_VE_2_3_3_d, L_VE_2_5_1, L_VE_2_5_2, L_VE_2_5_3, L_VE_2_5_4, L_VE_2_5_5,
  L_T_2_9, L_VE_3_1_1, L_VE_3_1_3, L_VE_3_2_1, L_VE_3_2_2, L_VE_3_3_1, L_VE_3_3_3, L_VE_3_3_4, L_VE_3_3_5, L_VE_3_3_6, L_VE_3_3_7_a, L_VE_3_3_7_b]

/-- Every check `systems-check` runs. Each has a proof (`FsaeProofs/Verified.lean`, `systems_checks_verified`). -/
def systemsChecks : List CheckEntry :=
  lineChecks ++ fastenerChecks ++ brakeSpecChecks ++ driverChecks ++ powertrainChecks ++ identificationChecks ++ sightChecks ++ stabilityChecks

end Fsae
