import Fsae.Rules.IdentificationSystems
import FsaeProofs.Rules.PowertrainSystems

/-!
# Attenuator mounting, identification, equipment and driver gear: statements and proofs

The conditions are defined once in `Fsae/Rules/IdentificationSystems.lean` and decided exactly.
-/

namespace Fsae

def L_F_8_2_3.Spec : Design → Prop := fun d => (attenuatorOf d).plateFixing = some .welded ∧ Given (attenuatorOf d).weldLengthMm fun w => 25 ≤ w ∧ Given (attenuatorOf d).weldGapMm fun g => g ≤ w
theorem L_F_8_2_3.decides (d : Design) : Decides (L_F_8_2_3.decide d) (L_F_8_2_3.Spec d) := sys_decides d
def L_F_8_4_3_a.Spec (_ : Design) : Prop := True
theorem L_F_8_4_3_a.decides (d : Design) : Decides (L_F_8_4_3_a.decide d) (L_F_8_4_3_a.Spec d) := Decides.unknown _
def L_F_8_5_2.Spec : Design → Prop := fun d => StandardIA d ∧ (attenuatorOf d).fixing = some .bonded
theorem L_F_8_5_2.decides (d : Design) : Decides (L_F_8_5_2.decide d) (L_F_8_5_2.Spec d) := sys_decides d
def L_F_8_5_3_a.Spec (_ : Design) : Prop := True
theorem L_F_8_5_3_a.decides (d : Design) : Decides (L_F_8_5_3_a.decide d) (L_F_8_5_3_a.Spec d) := Decides.unknown _
def L_F_8_5_3_b.Spec : Design → Prop := BondHolds
theorem L_F_8_5_3_b.decides (d : Design) : Decides (L_F_8_5_3_b.decide d) (L_F_8_5_3_b.Spec d) := sys_decides d
def L_F_8_5_3_c.Spec : Design → Prop := fun d => (attenuatorOf d).kind = some .standardHoneycomb
theorem L_F_8_5_3_c.decides (d : Design) : Decides (L_F_8_5_3_c.decide d) (L_F_8_5_3_c.Spec d) := sys_decides d
def L_F_8_5_3_d.Spec (_ : Design) : Prop := True
theorem L_F_8_5_3_d.decides (d : Design) : Decides (L_F_8_5_3_d.decide d) (L_F_8_5_3_d.Spec d) := Decides.unknown _
def L_F_8_7_1.Spec : Design → Prop := fun d => partsWith d .antiIntrusionPlate ≠ [] ∧ StandardIA d ∧ aheadOfPlate d = [] ∧ Given (attenuatorOf d).objectsForward fun l => ∀ x ∈ l, x ∈ ["nose cone", "bodywork"]
theorem L_F_8_7_1.decides (d : Design) : Decides (L_F_8_7_1.decide d) (L_F_8_7_1.Spec d) := sys_decides d
def L_F_5_3_1.Spec : Design → Prop := fun d => (frameOf d).holes = some []
theorem L_F_5_3_1.decides (d : Design) : Decides (L_F_5_3_1.decide d) (L_F_5_3_1.Spec d) := sys_decides d
def L_F_5_3_3.Spec (d : Design) : Prop := ¬((frameOf d).openEndsCapped = some false)
theorem L_F_5_3_3.decides (d : Design) : Decides (L_F_5_3_3.decide d) (L_F_5_3_3.Spec d) := declared_decides d
def L_F_5_5_1.Spec (_ : Design) : Prop := True
theorem L_F_5_5_1.decides (d : Design) : Decides (L_F_5_5_1.decide d) (L_F_5_5_1.Spec d) := Decides.unknown _
def L_F_5_5_2.Spec (_ : Design) : Prop := True
theorem L_F_5_5_2.decides (d : Design) : Decides (L_F_5_5_2.decide d) (L_F_5_5_2.Spec d) := Decides.unknown _
def L_F_5_11_2.Spec : Design → Prop := NoExternal
theorem L_F_5_11_2.decides (d : Design) : Decides (L_F_5_11_2.decide d) (L_F_5_11_2.Spec d) := sys_decides d
def L_F_5_11_4.Spec (_ : Design) : Prop := True
theorem L_F_5_11_4.decides (d : Design) : Decides (L_F_5_11_4.decide d) (L_F_5_11_4.Spec d) := Decides.unknown _
def L_F_5_11_5.Spec : Design → Prop := NoExternal
theorem L_F_5_11_5.decides (d : Design) : Decides (L_F_5_11_5.decide d) (L_F_5_11_5.Spec d) := sys_decides d
def L_F_5_11_6.Spec (_ : Design) : Prop := True
theorem L_F_5_11_6.decides (d : Design) : Decides (L_F_5_11_6.decide d) (L_F_5_11_6.Spec d) := Decides.unknown _
def L_VE_1_1_1_a.Spec : Design → Prop := fun d => hasAll (identityOf d).places ["front", "left", "right"]
theorem L_VE_1_1_1_a.decides (d : Design) : Decides (L_VE_1_1_1_a.decide d) (L_VE_1_1_1_a.Spec d) := sys_decides d
def L_VE_1_1_1_b.Spec : Design → Prop := fun d => Given ((identityOf d).heightMm) fun x => 150 ≤ x
theorem L_VE_1_1_1_b.decides (d : Design) : Decides (L_VE_1_1_1_b.decide d) (L_VE_1_1_1_b.Spec d) := sys_decides d
def L_VE_1_1_1_c.Spec : Design → Prop := fun d => Given ((identityOf d).font) fun s => s ∈ ["block sans serif"]
theorem L_VE_1_1_1_c.decides (d : Design) : Decides (L_VE_1_1_1_c.decide d) (L_VE_1_1_1_c.Spec d) := sys_decides d
def L_VE_1_1_1_d.Spec : Design → Prop := fun d => (Given (identityOf d).strokeMm fun x => 18 ≤ x) ∧ Given (identityOf d).spacingMm fun x => 18 ≤ x
theorem L_VE_1_1_1_d.decides (d : Design) : Decides (L_VE_1_1_1_d.decide d) (L_VE_1_1_1_d.Spec d) := sys_decides d
def L_VE_1_1_1_e.Spec : Design → Prop := TwoTone
theorem L_VE_1_1_1_e.decides (d : Design) : Decides (L_VE_1_1_1_e.decide d) (L_VE_1_1_1_e.Spec d) := sys_decides d
def L_VE_1_1_1_f.Spec : Design → Prop := fun d => Given ((identityOf d).shape) fun s => s ∈ ["round", "oval", "square", "rectangular"]
theorem L_VE_1_1_1_f.decides (d : Design) : Decides (L_VE_1_1_1_f.decide d) (L_VE_1_1_1_f.Spec d) := sys_decides d
def L_VE_1_1_1_g.Spec : Design → Prop := fun d => Given ((identityOf d).marginMm) fun x => 25 ≤ x
theorem L_VE_1_1_1_g.decides (d : Design) : Decides (L_VE_1_1_1_g.decide d) (L_VE_1_1_1_g.Spec d) := sys_decides d
def L_VE_1_1_1_h.Spec (d : Design) : Prop := ¬((identityOf d).obscured = some true)
theorem L_VE_1_1_1_h.decides (d : Design) : Decides (L_VE_1_1_1_h.decide d) (L_VE_1_1_1_h.Spec d) := declared_decides d
def L_VE_1_1_2.Spec (d : Design) : Prop := ¬((identityOf d).extraCharacters = some true)
theorem L_VE_1_1_2.decides (d : Design) : Decides (L_VE_1_1_2.decide d) (L_VE_1_1_2.Spec d) := declared_decides d
def L_VE_1_2_a.Spec (_ : Design) : Prop := True
theorem L_VE_1_2_a.decides (d : Design) : Decides (L_VE_1_2_a.decide d) (L_VE_1_2_a.Spec d) := Decides.unknown _
def L_VE_1_2_b.Spec : Design → Prop := fun d => (Given (identityOf d).nameHeightMm fun x => 50 ≤ x) ∧ hasAll (identityOf d).nameSides ["left", "right"]
theorem L_VE_1_2_b.decides (d : Design) : Decides (L_VE_1_2_b.decide d) (L_VE_1_2_b.Spec d) := sys_decides d
def L_VE_1_2_c.Spec (d : Design) : Prop := ¬((identityOf d).nameContrast = some false)
theorem L_VE_1_2_c.decides (d : Design) : Decides (L_VE_1_2_c.decide d) (L_VE_1_2_c.Spec d) := declared_decides d
def L_VE_1_3.Spec : Design → Prop := fun d => hasAll (identityOf d).logo ["front"] ∨ hasAll (identityOf d).logo ["left", "right"]
theorem L_VE_1_3.decides (d : Design) : Decides (L_VE_1_3.decide d) (L_VE_1_3.Spec d) := sys_decides d
def L_VE_1_4.Spec : Design → Prop := fun d => (Given (identityOf d).stickerWidthMm fun x => 250 ≤ x) ∧ Given (identityOf d).stickerHeightMm fun x => 200 ≤ x
theorem L_VE_1_4.decides (d : Design) : Decides (L_VE_1_4.decide d) (L_VE_1_4.Spec d) := sys_decides d
def L_VE_1_5_1.Spec (_ : Design) : Prop := True
theorem L_VE_1_5_1.decides (d : Design) : Decides (L_VE_1_5_1.decide d) (L_VE_1_5_1.Spec d) := Decides.unknown _
def L_VE_2_1_1.Spec : Design → Prop := fun d => partsWith d .jackingPoint ≠ []
theorem L_VE_2_1_1.decides (d : Design) : Decides (L_VE_2_1_1.decide d) (L_VE_2_1_1.Spec d) := sys_decides d
def L_VE_2_1_2_a.Spec (_ : Design) : Prop := True
theorem L_VE_2_1_2_a.decides (d : Design) : Decides (L_VE_2_1_2_a.decide d) (L_VE_2_1_2_a.Spec d) := Decides.unknown _
def L_VE_2_1_2_b.Spec (_ : Design) : Prop := True
theorem L_VE_2_1_2_b.decides (d : Design) : Decides (L_VE_2_1_2_b.decide d) (L_VE_2_1_2_b.Spec d) := Decides.unknown _
def L_VE_2_1_2_c.Spec : Design → Prop := fun d => (identityOf d).jackColour = some "orange"
theorem L_VE_2_1_2_c.decides (d : Design) : Decides (L_VE_2_1_2_c.decide d) (L_VE_2_1_2_c.Spec d) := sys_decides d
def L_VE_2_2_a.Spec (d : Design) : Prop := ¬((equipmentOf d).pushRemovable = some false ∨ Given (equipmentOf d).pushPeople fun n => n < 2)
theorem L_VE_2_2_a.decides (d : Design) : Decides (L_VE_2_2_a.decide d) (L_VE_2_2_a.Spec d) := declared_decides d
def L_VE_2_2_b.Spec (d : Design) : Prop := ¬((equipmentOf d).pushStops = some false ∨ (equipmentOf d).pushPulls = some false)
theorem L_VE_2_2_b.decides (d : Design) : Decides (L_VE_2_2_b.decide d) (L_VE_2_2_b.Spec d) := declared_decides d
def L_VE_2_3_1.Spec : Design → Prop := fun d => (Given (equipmentOf d).extinguishers fun n => 2 ≤ n) ∧ (Given (equipmentOf d).withPushBar fun n => 1 ≤ n) ∧ Given (equipmentOf d).inPaddock fun n => 1 ≤ n
theorem L_VE_2_3_1.decides (d : Design) : Decides (L_VE_2_3_1.decide d) (L_VE_2_3_1.Spec d) := sys_decides d
def L_VE_2_3_2.Spec (d : Design) : Prop := ¬((equipmentOf d).onVehicle = some true)
theorem L_VE_2_3_2.decides (d : Design) : Decides (L_VE_2_3_2.decide d) (L_VE_2_3_2.Spec d) := declared_decides d
def L_VE_2_3_3_a.Spec : Design → Prop := fun d => Given ((equipmentOf d).capacityKg) fun x => 9 / 10 ≤ x
theorem L_VE_2_3_3_a.decides (d : Design) : Decides (L_VE_2_3_3_a.decide d) (L_VE_2_3_3_a.Spec d) := sys_decides d
def L_VE_2_3_3_b.Spec : Design → Prop := fun d => (equipmentOf d).medium ∈ [some "dryChemical", some "dryPowder"]
theorem L_VE_2_3_3_b.decides (d : Design) : Decides (L_VE_2_3_3_b.decide d) (L_VE_2_3_3_b.Spec d) := sys_decides d
def L_VE_2_3_3_c.Spec (d : Design) : Prop := ¬((equipmentOf d).gauge = some false)
theorem L_VE_2_3_3_c.decides (d : Design) : Decides (L_VE_2_3_3_c.decide d) (L_VE_2_3_3_c.Spec d) := declared_decides d
def L_VE_2_3_3_d.Spec : Design → Prop := fun d => Given ((equipmentOf d).rating) fun s => s ∈ ["10BC", "1A 10BC", "34B", "5A 34B", "20BE", "1A 10BE"]
theorem L_VE_2_3_3_d.decides (d : Design) : Decides (L_VE_2_3_3_d.decide d) (L_VE_2_3_3_d.Spec d) := sys_decides d
def L_VE_2_5_1.Spec : Design → Prop := NoCamera
theorem L_VE_2_5_1.decides (d : Design) : Decides (L_VE_2_5_1.decide d) (L_VE_2_5_1.Spec d) := sys_decides d
def L_VE_2_5_2.Spec : Design → Prop := NoCamera
theorem L_VE_2_5_2.decides (d : Design) : Decides (L_VE_2_5_2.decide d) (L_VE_2_5_2.Spec d) := sys_decides d
def L_VE_2_5_3.Spec (d : Design) : Prop := ¬((equipmentOf d).helmetCamera = some true)
theorem L_VE_2_5_3.decides (d : Design) : Decides (L_VE_2_5_3.decide d) (L_VE_2_5_3.Spec d) := declared_decides d
def L_VE_2_5_4.Spec : Design → Prop := NoCamera
theorem L_VE_2_5_4.decides (d : Design) : Decides (L_VE_2_5_4.decide d) (L_VE_2_5_4.Spec d) := sys_decides d
def L_VE_2_5_5.Spec : Design → Prop := NoCamera
theorem L_VE_2_5_5.decides (d : Design) : Decides (L_VE_2_5_5.decide d) (L_VE_2_5_5.Spec d) := sys_decides d
def L_T_2_9.Spec : Design → Prop := fun d => (Given (equipmentOf d).paddingMm fun x => 12 ≤ x) ∧ (equipmentOf d).padding ∈ [some "SFI 45.1", some "FIA 8857-2001"]
theorem L_T_2_9.decides (d : Design) : Decides (L_T_2_9.decide d) (L_T_2_9.Spec d) := sys_decides d
def L_VE_3_1_1.Spec (_ : Design) : Prop := True
theorem L_VE_3_1_1.decides (d : Design) : Decides (L_VE_3_1_1.decide d) (L_VE_3_1_1.Spec d) := Decides.unknown _
def L_VE_3_1_3.Spec (d : Design) : Prop := ¬((equipmentOf d).synthetics = some true)
theorem L_VE_3_1_3.decides (d : Design) : Decides (L_VE_3_1_3.decide d) (L_VE_3_1_3.Spec d) := declared_decides d
def L_VE_3_2_1.Spec (d : Design) : Prop := ¬((equipmentOf d).helmetClosed = some false ∨ (equipmentOf d).helmetVisor = some false)
theorem L_VE_3_2_1.decides (d : Design) : Decides (L_VE_3_2_1.decide d) (L_VE_3_2_1.Spec d) := declared_decides d
def L_VE_3_2_2.Spec : Design → Prop := fun d => Given ((equipmentOf d).helmet) fun s => s ∈ (["K2015", "K2020", "M2015", "M2020D", "M2020R", "M2025D", "M2025R", "SA2015", "SA2020", "SA2025"].map ("Snell " ++ ·) ++ ["SFI 31.1/2015", "SFI 41.1/2015", "FIA 8860-2010", "FIA 8859-2015"])
theorem L_VE_3_2_2.decides (d : Design) : Decides (L_VE_3_2_2.decide d) (L_VE_3_2_2.Spec d) := sys_decides d
def L_VE_3_3_1.Spec : Design → Prop := fun d => (equipmentOf d).suitPieces = some 1 ∧ (Given (equipmentOf d).suitLayers fun n => 2 ≤ n) ∧ Given (equipmentOf d).suit fun s => s ∈ suits
theorem L_VE_3_3_1.decides (d : Design) : Decides (L_VE_3_3_1.decide d) (L_VE_3_3_1.Spec d) := sys_decides d
def L_VE_3_3_3.Spec : Design → Prop := fun d => Given ((equipmentOf d).balaclava) fun s => s ∈ flameResistant
theorem L_VE_3_3_3.decides (d : Design) : Decides (L_VE_3_3_3.decide d) (L_VE_3_3_3.Spec d) := sys_decides d
def L_VE_3_3_4.Spec : Design → Prop := fun d => Given ((equipmentOf d).socks) fun s => s ∈ flameResistant
theorem L_VE_3_3_4.decides (d : Design) : Decides (L_VE_3_3_4.decide d) (L_VE_3_3_4.Spec d) := sys_decides d
def L_VE_3_3_5.Spec : Design → Prop := fun d => Given ((equipmentOf d).shoes) fun s => s ∈ ["SFI 3.3", "FIA 8856-2000", "FIA 8856-2018"]
theorem L_VE_3_3_5.decides (d : Design) : Decides (L_VE_3_3_5.decide d) (L_VE_3_3_5.Spec d) := sys_decides d
def L_VE_3_3_6.Spec (d : Design) : Prop := ¬((equipmentOf d).leatherGloves = some true)
theorem L_VE_3_3_6.decides (d : Design) : Decides (L_VE_3_3_6.decide d) (L_VE_3_3_6.Spec d) := declared_decides d
def L_VE_3_3_7_a.Spec (_ : Design) : Prop := True
theorem L_VE_3_3_7_a.decides (d : Design) : Decides (L_VE_3_3_7_a.decide d) (L_VE_3_3_7_a.Spec d) := Decides.unknown _
def L_VE_3_3_7_b.Spec : Design → Prop := fun d => Given ((equipmentOf d).armRestraints) fun s => s ∈ ["SFI 3.3"]
theorem L_VE_3_3_7_b.decides (d : Design) : Decides (L_VE_3_3_7_b.decide d) (L_VE_3_3_7_b.Spec d) := sys_decides d

end Fsae
