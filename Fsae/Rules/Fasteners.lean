import Fsae.Rules.Lines

/-!
# Critical Fasteners, brackets and spherical joints (`systems.json`)

Every listed fastener group is taken as critical. Each condition is one decidable proposition: a check says
yes exactly when it holds, no when a stated opposite does, and is undetermined otherwise.
-/

namespace Fsae

/-- Yes if `P`, else no if `Q`, else undetermined. -/
def propTri (P Q : Prop) [Decidable P] [Decidable Q] : Tri := if P then .yes else if Q then .no else .unknown

def onRows {α : Type} (rows : List α) (f : α → Tri) : Tri := if rows.isEmpty then .unknown else Tri.all rows f

def rowFindings {α : Type} (what : String) (rows : List α) (f : α → Finding) : List Finding :=
  if rows.isEmpty then [{ subject := what, verdict := .unknown, detail := "none listed" }] else rows.map f

def sys (d : Design) : Systems := d.systems.getD {}
def fastenersFor (d : Design) (us : List PartUse) : List Fastener := (sys d).fasteners.filter fun f => us.contains f.use

/-! ## T.8.2 -/

/-- SAE Grade 5, metric class 8.8, or better; AN and MS bolts by their specification. -/
def GradeOk (f : Fastener) : Prop :=
  (f.standard = .SAE ∧ f.grade ∈ ["5", "5.2", "7", "8", "8.2"]) ∨
    (f.standard = .metricClass ∧ f.grade ∈ ["8.8", "9.8", "10.9", "12.9"]) ∨ f.standard = .AN ∨ f.standard = .MS
def GradeLow (f : Fastener) : Prop :=
  (f.standard = .SAE ∧ f.grade ∈ ["1", "2", "4"]) ∨
    (f.standard = .metricClass ∧ f.grade ∈ ["3.6", "4.6", "4.8", "5.6", "5.8", "6.8"])
instance (f : Fastener) : Decidable (GradeOk f) := by unfold GradeOk; infer_instance
instance (f : Fastener) : Decidable (GradeLow f) := by unfold GradeLow; infer_instance

def HeadOk (f : Fastener) : Prop := f.head = .hex ∨ f.head = .socketCap
def HeadBad (f : Fastener) : Prop := f.head = .buttonHead ∨ f.head = .flatHead ∨ f.head = .torx
instance (f : Fastener) : Decidable (HeadOk f) := by unfold HeadOk; infer_instance
instance (f : Fastener) : Decidable (HeadBad f) := by unfold HeadBad; infer_instance

/-- A hex or cap head not declared countersunk. -/
def NotCountersunk (f : Fastener) : Prop := HeadOk f ∧ f.countersunk ≠ some true
def Countersunk (f : Fastener) : Prop := f.head = .flatHead ∨ f.countersunk = some true
instance (f : Fastener) : Decidable (NotCountersunk f) := by unfold NotCountersunk; infer_instance
instance (f : Fastener) : Decidable (Countersunk f) := by unfold Countersunk; infer_instance

/-- The temperature is given and at most 80 °C. -/
def Cool (f : Fastener) : Prop := ∃ t ∈ f.maxTemperatureC, t ≤ 80
instance (f : Fastener) : Decidable (Cool f) :=
  match h : f.maxTemperatureC with
  | some t => decidable_of_iff (t ≤ 80) (by simp [Cool, h])
  | none => .isFalse (by simp [Cool, h])

/-- Safety wire, cotter pin or all-metal lock nut; a prevailing torque or nylon lock nut at no more than 80 °C (a
prevailing torque nut may have a nylon insert). -/
def LockOk (f : Fastener) : Prop :=
  f.locking ∈ [.safetyWire, .cotterPin, .allMetalLockNut] ∨ (f.locking ∈ [.prevailingTorqueNut, .nylonLockNut] ∧ Cool f)
def LockBad (f : Fastener) : Prop :=
  f.locking ∈ [.lockWasher, .nylonPatchBolt, .threadLocker, .none] ∨
    (f.locking = .nylonLockNut ∧ f.maxTemperatureC ≠ none ∧ ¬Cool f)
instance (f : Fastener) : Decidable (LockOk f) := by unfold LockOk; infer_instance
instance (f : Fastener) : Decidable (LockBad f) := by unfold LockBad; infer_instance

def lockNuts : List FastenerLocking := [.prevailingTorqueNut, .nylonLockNut, .allMetalLockNut]
/-- With a lock nut, two full threads or more project from it. -/
def ThreadsOk (f : Fastener) : Prop :=
  f.locking ≠ .other ∧ (f.locking ∈ lockNuts → 2 ≤ f.threadsBeyondNut.getD 0)
def ThreadsBad (f : Fastener) : Prop :=
  f.locking ∈ lockNuts ∧ f.threadsBeyondNut ≠ none ∧ f.threadsBeyondNut.getD 0 < 2
instance (f : Fastener) : Decidable (ThreadsOk f) := by unfold ThreadsOk; infer_instance
instance (f : Fastener) : Decidable (ThreadsBad f) := by unfold ThreadsBad; infer_instance

/-- T.8.2.1 to T.8.2.5. -/
def CriticalOk (f : Fastener) : Prop := GradeOk f ∧ HeadOk f ∧ NotCountersunk f ∧ LockOk f ∧ ThreadsOk f
def CriticalBad (f : Fastener) : Prop := GradeLow f ∨ HeadBad f ∨ Countersunk f ∨ LockBad f ∨ ThreadsBad f
instance (f : Fastener) : Decidable (CriticalOk f) := by unfold CriticalOk; infer_instance
instance (f : Fastener) : Decidable (CriticalBad f) := by unfold CriticalBad; infer_instance

def standardStr : GradeStandard → String
  | .metricClass => "metric class" | .SAE => "SAE grade" | .AN => "AN" | .MS => "MS" | .other => "other"
def headStr : FastenerHead → String
  | .hex => "hex" | .socketCap => "socketCap" | .buttonHead => "buttonHead" | .flatHead => "flatHead" | .torx => "torx"
  | .other => "other"
def lockingStr : FastenerLocking → String
  | .safetyWire => "safetyWire" | .cotterPin => "cotterPin" | .prevailingTorqueNut => "prevailingTorqueNut"
  | .nylonLockNut => "nylonLockNut" | .allMetalLockNut => "allMetalLockNut" | .lockWasher => "lockWasher"
  | .nylonPatchBolt => "nylonPatchBolt" | .threadLocker => "threadLocker" | .none => "none" | .other => "other"
def optStr (o : Option Rat) : String := (o.map fmt3).getD "not given"

def fastenerStr (f : Fastener) : String :=
  s!"diameter {fmt3 f.diameterMm} mm, {standardStr f.standard} {f.grade}, head {headStr f.head}, locking {lockingStr f.locking}, " ++
  s!"{optStr f.maxTemperatureC} °C, {optStr f.threadsBeyondNut} threads beyond the nut"

def allFasteners (id stmt : String) (P Q : Fastener → Prop) [DecidablePred P] [DecidablePred Q] : CheckEntry where
  id := id
  statement := stmt
  decide d := onRows (sys d).fasteners fun f => propTri (P f) (Q f)
  explain d := rowFindings "fasteners" (sys d).fasteners fun f =>
    { subject := f.id, verdict := propTri (P f) (Q f), detail := fastenerStr f }

def L_T_8_2_1 : CheckEntry := allFasteners "T.8.2.1"
  ("every listed fastener (each is taken as critical) is SAE grade 5, 5.2, 7, 8 or 8.2, metric class 8.8, 9.8, 10.9 or " ++
   "12.9, or an AN or MS bolt; a lower grade fails, any other is undetermined") GradeOk GradeLow
def L_T_8_2_2 : CheckEntry := allFasteners "T.8.2.2"
  "every listed fastener has a hex head or a cap head with a hexagonal recess (socketCap)" HeadOk HeadBad
def L_T_8_2_3 : CheckEntry := allFasteners "T.8.2.3"
  "every listed fastener has a hex or cap head and is not declared countersunk" NotCountersunk Countersunk
def L_T_8_2_4 : CheckEntry := allFasteners "T.8.2.4"
  ("every listed fastener is locked by safety wire, cotter pin or an all-metal lock nut, or by a nylon or prevailing " ++
   "torque lock nut at no more than 80 °C (T.8.3.2); a prevailing torque nut above 80 °C is undetermined, as it may " ++
   "have a nylon insert") LockOk LockBad
def L_T_8_2_5 : CheckEntry := allFasteners "T.8.2.5"
  "every listed fastener with a lock nut has at least two full threads beyond the nut" ThreadsOk ThreadsBad

/-- Declared not visible fails; otherwise evidence. -/
def L_T_8_3_1 : CheckEntry where
  id := "T.8.3.1"
  statement := "no listed fastener's locking is declared not visible; that it is visible and does not rely on clamping " ++
    "force needs evidence"
  decide d := onRows (sys d).fasteners fun f => propTri False (f.lockingVisible = some false)
  explain d := ((sys d).fasteners.filter fun f => f.lockingVisible == some false).map fun f =>
    { subject := f.id, verdict := .no, detail := "locking declared not visible" }
def L_T_8_3_3 : CheckEntry := evidenceEntry "T.8.3.3" "prevailing torque lock nuts are as new, with a supply of replacements: evidence"

/-! ## Rules that make a fastener critical -/

/-- At least `lim`, or at least the belt manufacturer's diameter where that is given. -/
def DiameterOk (lim : Rat) (f : Fastener) : Prop := lim ≤ f.diameterMm ∨ ∃ m ∈ f.manufacturerDiameterMm, m ≤ f.diameterMm
/-- Less than `lim` and less than the manufacturer's diameter. -/
def DiameterBad (lim : Rat) (f : Fastener) : Prop := f.diameterMm < lim ∧ ∃ m ∈ f.manufacturerDiameterMm, f.diameterMm < m
instance (lim : Rat) (f : Fastener) : Decidable (DiameterOk lim f) :=
  match h : f.manufacturerDiameterMm with
  | some m => decidable_of_iff (lim ≤ f.diameterMm ∨ m ≤ f.diameterMm) (by simp [DiameterOk, h])
  | none => decidable_of_iff (lim ≤ f.diameterMm) (by simp [DiameterOk, h])
instance (lim : Rat) (f : Fastener) : Decidable (DiameterBad lim f) :=
  match h : f.manufacturerDiameterMm with
  | some m => decidable_of_iff (f.diameterMm < lim ∧ f.diameterMm < m) (by simp [DiameterBad, h])
  | none => .isFalse (by simp [DiameterBad, h])

def criticalEntry (id stmt what : String) (us : List PartUse) (lim : Rat) : CheckEntry where
  id := id
  statement := stmt
  decide d := onRows (fastenersFor d us) fun f =>
    propTri (CriticalOk f ∧ lim ≤ f.diameterMm) (CriticalBad f ∨ f.diameterMm < lim)
  explain d := rowFindings what (fastenersFor d us) fun f =>
    { subject := f.id, verdict := propTri (CriticalOk f ∧ lim ≤ f.diameterMm) (CriticalBad f ∨ f.diameterMm < lim), detail := fastenerStr f }

def L_V_3_1_4 : CheckEntry := criticalEntry "V.3.1.4"
  "every listed suspension fastener meets T.8.2.1 to T.8.2.5" "suspension fasteners" [.suspension] 0
def L_V_3_2_8 : CheckEntry := criticalEntry "V.3.2.8"
  "every listed steering fastener meets T.8.2.1 to T.8.2.5" "steering fasteners" [.steering] 0
def L_T_3_1_10 : CheckEntry := criticalEntry "T.3.1.10"
  "every listed brake system fastener (use brake or brakePedal) meets T.8.2.1 to T.8.2.5" "brake fasteners" [.brake, .brakePedal] 0
def L_IC_6_1_2_d : CheckEntry := criticalEntry "IC.6.1.2.d"
  "every listed fuel rail fastener meets T.8.2.1 to T.8.2.5" "fuel rail fasteners" [.fuelRail] 0
def S_T_5_2_9 : CheckEntry := criticalEntry "T.5.2.9"
  "every listed scatterShield fastener meets T.8.2.1 to T.8.2.5 and is at least 6 mm in diameter" "shield fasteners" [.scatterShield] 6

/-- The belt wraps around a tube or bar, so no bolt attaches it. -/
def Wraps (a : Option BeltAttachment) : Prop := a = some .wrapAroundBar ∨ a = some .wrapAroundTube
instance (a : Option BeltAttachment) : Decidable (Wraps a) := by unfold Wraps; infer_instance

def beltBoltTri (a : Option BeltAttachment) (rows : List Fastener) (lim : Rat) : Tri :=
  if rows.isEmpty then (if Wraps a then .yes else .unknown)
  else Tri.all rows fun f => propTri (CriticalOk f ∧ DiameterOk lim f) (CriticalBad f ∨ DiameterBad lim f)

def beltEntry (id belt limStr : String) (att : Systems → Option BeltAttachment) (u : PartUse) (lim : Rat) : CheckEntry where
  id := id
  statement := s!"every listed {belt} bolt meets T.8.2.1 to T.8.2.5 and is at least {limStr} in diameter, or at least " ++
    "manufacturerDiameterMm where that is given; a belt that wraps around a tube or bar has no bolt"
  decide d := beltBoltTri (att (sys d)) (fastenersFor d [u]) lim
  explain d := if (fastenersFor d [u]).isEmpty then
      [{ subject := belt, verdict := beltBoltTri (att (sys d)) [] lim,
         detail := if Wraps (att (sys d)) then "wraps around a tube: no bolt" else "no bolts listed" }]
    else (fastenersFor d [u]).map fun f =>
      { subject := f.id, verdict := propTri (CriticalOk f ∧ DiameterOk lim f) (CriticalBad f ∨ DiameterBad lim f), detail := fastenerStr f }

def L_T_2_5_8 : CheckEntry := beltEntry "T.2.5.8" "Lap Belt" "3/8 inch (9.525 mm)" (·.lapAttachment) .lapBelt (381 / 40)
def L_T_2_6_4 : CheckEntry := beltEntry "T.2.6.4" "Shoulder Belt" "3/8 inch (9.525 mm)" (·.shoulderAttachment) .shoulderBelt (381 / 40)
def L_T_2_7_5 : CheckEntry := beltEntry "T.2.7.5" "Anti-Submarine Belt" "5/16 inch (7.9375 mm)" (·.antiSubmarineAttachment)
  .antiSubmarineBelt (127 / 16)

/-! ## T.2.4.3 and T.2.4.4 harness tabs and brackets -/

def beltUses : List PartUse := [.lapBelt, .shoulderBelt, .antiSubmarineBelt]
def beltBrackets (d : Design) : List Bracket := (sys d).brackets.filter fun b => beltUses.contains b.use

/-- 15 kN for one belt, 30 kN for two (N). -/
def beltLoad (b : Bracket) : Option Rat :=
  if b.belts = some 1 then some 15000 else if b.belts = some 2 then some 30000 else none

/-- The least of three loads (N) at stress `s`: tear-out on two planes per plate of length `e`, at `k` times `s` in
shear; tension on the section at the hole; tension on the base. -/
def tabLoad (b : Bracket) (s k e : Rat) : Rat :=
  min (k * s * 2 * e * b.thicknessMm * b.plates)
    (min (s * (b.widthMm - b.holeMm) * b.thicknessMm * b.plates) (s * b.baseMm * b.thicknessMm * b.plates))

/-- At yield, with planes from the hole's edge to the free edge, and 0.577 of yield in shear. -/
def TabHolds (b : Bracket) : Prop := ∃ l ∈ beltLoad b, ∃ s ∈ b.yieldMPa, l ≤ tabLoad b s (577 / 1000) (b.edgeDistanceMm - b.holeMm / 2)
/-- Even at the ultimate stress, with planes from the hole's centre. -/
def TabFails (b : Bracket) : Prop := ∃ l ∈ beltLoad b, ∃ s ∈ b.ultimateMPa, tabLoad b s (578 / 1000) b.edgeDistanceMm < l
instance (b : Bracket) : Decidable (TabHolds b) :=
  match h : beltLoad b, h' : b.yieldMPa with
  | some l, some s => decidable_of_iff (l ≤ tabLoad b s (577 / 1000) (b.edgeDistanceMm - b.holeMm / 2)) (by simp [TabHolds, h, h'])
  | none, _ => .isFalse (by simp [TabHolds, h])
  | some _, none => .isFalse (by simp [TabHolds, h'])
instance (b : Bracket) : Decidable (TabFails b) :=
  match h : beltLoad b, h' : b.ultimateMPa with
  | some l, some s => decidable_of_iff (tabLoad b s (578 / 1000) b.edgeDistanceMm < l) (by simp [TabFails, h, h'])
  | none, _ => .isFalse (by simp [TabFails, h])
  | some _, none => .isFalse (by simp [TabFails, h'])

/-- Every belt wraps around a tube or bar. -/
def AllWrap (s : Systems) : Prop := Wraps s.lapAttachment ∧ Wraps s.shoulderAttachment ∧ Wraps s.antiSubmarineAttachment
instance (s : Systems) : Decidable (AllWrap s) := by unfold AllWrap; infer_instance

def bracketsTri (d : Design) (P Q : Bracket → Prop) [DecidablePred P] [DecidablePred Q] : Tri :=
  if (beltBrackets d).isEmpty then (if AllWrap (sys d) then .yes else .unknown)
  else Tri.all (beltBrackets d) fun b => propTri (P b) (Q b)

def bracketStr (b : Bracket) : String :=
  s!"{fmt3 b.plates} plates of {fmt3 b.thicknessMm} mm, hole {fmt3 b.holeMm}, centre to edge {fmt3 b.edgeDistanceMm}, " ++
  s!"width {fmt3 b.widthMm}, base {fmt3 b.baseMm}"

def bracketEntry (id stmt : String) (P Q : Bracket → Prop) [DecidablePred P] [DecidablePred Q] (more : Bracket → String) : CheckEntry where
  id := id
  statement := stmt
  decide d := bracketsTri d P Q
  explain d := if (beltBrackets d).isEmpty then
      [{ subject := "harness brackets", verdict := bracketsTri d P Q, detail := "none listed" }]
    else (beltBrackets d).map fun b => { subject := b.id, verdict := propTri (P b) (Q b), detail := bracketStr b ++ more b }

def tabStr (b : Bracket) : String :=
  match beltLoad b, b.yieldMPa with
  | some l, some s => s!"; holds {fmt3 (tabLoad b s (577 / 1000) (b.edgeDistanceMm - b.holeMm / 2))} N at yield, needs {fmt3 l} N"
  | none, _ => "; beltsPerBracket must be 1 or 2"
  | _, none => "; yieldWeldedMPa not given"

def L_T_2_4_3_a : CheckEntry := bracketEntry "T.2.4.3.a"
  ("every harness bracket holds 15 kN with one belt, 30 kN with two, at the as-welded yield stress: tear-out in double " ++
   "shear on two planes per plate from the hole's edge to the free edge at 0.577 of yield, tension at the hole's section, " ++
   "and tension at the base. It fails if even the ultimate stress with planes from the hole's centre is too low. Belt pull " ++
   "out of the plate's plane, the weld and the tube wall need evidence") TabHolds TabFails tabStr

def L_T_2_4_3_b : CheckEntry := bracketEntry "T.2.4.3.b" "every plate of every harness bracket is at least 1.6 mm thick"
  (fun b => 8 / 5 ≤ b.thicknessMm) (fun b => b.thicknessMm < 8 / 5) fun _ => ""
def L_T_2_4_3_c : CheckEntry := evidenceEntry "T.2.4.3.c" "harness tabs do not abrade the webbing: evidence"
def L_T_2_4_3_d : CheckEntry := evidenceEntry "T.2.4.3.d" "the tabs' planes are aligned with the belt: evidence"

/-- Two or more bolts to the chassis. -/
def TwoBolts (b : Bracket) : Prop := ∃ n ∈ b.boltCount, 2 ≤ n
instance (b : Bracket) : Decidable (TwoBolts b) :=
  match h : b.boltCount with
  | some n => decidable_of_iff (2 ≤ n) (by simp [TwoBolts, h])
  | none => .isFalse (by simp [TwoBolts, h])

/-- The bolts listed with use `harnessBracket` are critical and at least 6 mm. -/
def BracketBoltsOk (d : Design) : Prop :=
  fastenersFor d [.harnessBracket] ≠ [] ∧ ∀ f ∈ fastenersFor d [.harnessBracket], CriticalOk f ∧ 6 ≤ f.diameterMm
instance (d : Design) : Decidable (BracketBoltsOk d) := by unfold BracketBoltsOk; infer_instance

def L_T_2_4_4_a : CheckEntry where
  id := "T.2.4.4.a"
  statement := "every harness bracket is welded to the chassis, or bolted with at least two bolts, every fastener of use " ++
    "harnessBracket meeting T.8.2.1 to T.8.2.5 and being at least 6 mm in diameter"
  decide d := bracketsTri d (fun b => b.attachment = .welded ∨ (b.attachment = .bolted ∧ TwoBolts b ∧ BracketBoltsOk d))
    (fun b => b.attachment = .bolted ∧ b.boltCount ≠ none ∧ ¬TwoBolts b)
  explain d := (beltBrackets d).map fun b =>
    { subject := b.id,
      verdict := propTri (b.attachment = .welded ∨ (b.attachment = .bolted ∧ TwoBolts b ∧ BracketBoltsOk d))
        (b.attachment = .bolted ∧ b.boltCount ≠ none ∧ ¬TwoBolts b),
      detail := if b.attachment = .welded then "welded" else s!"not welded; boltCount {optStr b.boltCount}" }

def L_T_2_4_4_b : CheckEntry := bracketEntry "T.2.4.4.b"
  "every welded harness bracket's base is at least as long as the tab is wide (widthMm, its outer diameter)"
  (fun b => b.attachment = .bolted ∨ (b.attachment = .welded ∧ b.widthMm ≤ b.baseMm))
  (fun b => b.attachment = .welded ∧ b.baseMm < b.widthMm) fun _ => ""

def L_T_2_4_4_c : CheckEntry := bracketEntry "T.2.4.4.c"
  "every harness bracket is in double shear or bolted to the chassis; a welded single shear tab must have the weld on both sides (declared not: fails), which needs evidence"
  (fun b => b.shear = .double ∨ b.attachment = .bolted) (fun b => b.shear = .single ∧ b.attachment = .welded ∧ b.weldedBothSides = some false)
  fun b => if b.shear = .double then "; double shear" else "; single shear"

/-! ## F.5.4 fasteners in the Primary Structure -/

/-- No bolted joint in the Primary Structure is declared or listed. -/
def NoBoltedJoints (d : Design) : Prop :=
  ((sys d).boltedPrimaryJoints = some 0 ∧ fastenersFor d [.primaryStructure] = []) ∧
    (sys d).brackets.filter (fun b => b.use == .primaryStructure) = []
instance (d : Design) : Decidable (NoBoltedJoints d) := by unfold NoBoltedJoints; infer_instance

def boltedStr (d : Design) : String :=
  if NoBoltedJoints d then "no bolted joint in the Primary Structure" else s!"bolted joints declared: {optStr (sys d).boltedPrimaryJoints}"

def L_F_5_4_1 : CheckEntry where
  id := "F.5.4.1"
  statement := "the Primary Structure has no bolted joint (frameDetails.boltedPrimaryJoints is 0 and no fastener or bracket " ++
    "of use primaryStructure is listed); otherwise removable bolts and nuts need evidence"
  decide d := if NoBoltedJoints d then .yes else .unknown
  explain d := [{ subject := "bolted joints", verdict := if NoBoltedJoints d then .yes else .unknown, detail := boltedStr d }]

def L_F_5_4_2 : CheckEntry where
  id := "F.5.4.2"
  statement := "the Primary Structure has no bolted joint, as in F.5.4.1, or every fastener of use primaryStructure meets " ++
    "T.8.2.1 to T.8.2.5"
  decide d := if NoBoltedJoints d then .yes
    else onRows (fastenersFor d [.primaryStructure]) fun f => propTri (CriticalOk f) (CriticalBad f)
  explain d := if NoBoltedJoints d then [{ subject := "bolted joints", verdict := .yes, detail := boltedStr d }]
    else rowFindings "Primary Structure fasteners" (fastenersFor d [.primaryStructure]) fun f =>
      { subject := f.id, verdict := propTri (CriticalOk f) (CriticalBad f), detail := fastenerStr f }

/-- From the hole's edge to the nearest free edge, over the hole's diameter, at least 1.5. -/
def EdgeRatioOk (b : Bracket) : Prop := 3 / 2 * b.holeMm ≤ b.edgeDistanceMm - b.holeMm / 2
instance (b : Bracket) : Decidable (EdgeRatioOk b) := by unfold EdgeRatioOk; infer_instance

/-- Brackets on the Primary Structure other than suspension tabs, which F.5.4.3 excludes. -/
def structureBrackets (d : Design) : List Bracket := (sys d).brackets.filter fun b => b.use != .suspension

/-- Uses whose bolted brackets join the Primary Structure: frame, harness, seat, head restraint and brake pedal. -/
def frameJointUses : List PartUse :=
  [.primaryStructure, .lapBelt, .shoulderBelt, .antiSubmarineBelt, .harnessBracket, .brakePedal, .seat, .headRestraint]

def edgeRatioTri (b : Bracket) : Tri := propTri (EdgeRatioOk b) (b.use ∈ frameJointUses ∧ ¬EdgeRatioOk b)

def L_F_5_4_3 : CheckEntry where
  id := "F.5.4.3"
  statement := "every listed bracket except suspension tabs has e/D of at least 1.5, e from the hole's edge to the nearest " ++
    "free edge (edgeDistanceMm less half the hole) and D the hole's diameter; a smaller ratio fails for the " ++
    "uses primaryStructure, lapBelt, shoulderBelt, antiSubmarineBelt, harnessBracket, brakePedal, seat and headRestraint, and is " ++
    "undetermined for other uses, which may not be bolted connections in the Primary Structure"
  decide d := if (sys d).brackets.isEmpty && !decide (NoBoltedJoints d) then .unknown
    else Tri.all (structureBrackets d) edgeRatioTri
  explain d := (structureBrackets d).map fun b =>
    { subject := b.id, verdict := edgeRatioTri b,
      detail := s!"e = {fmt3 (b.edgeDistanceMm - b.holeMm / 2)} mm, D = {fmt3 b.holeMm} mm, 1.5 D = {fmt3 (3 / 2 * b.holeMm)} mm" }

/-! ## V.3.1.5 and T.8.4 joints -/

def linksFor (d : Design) (u : PartUse) : List SystemLink := (sys d).links.filter fun l => l.use == u
/-- Rod ends and spherical bearings, with the link's name. -/
def sphericals (ls : List SystemLink) : List (String × LinkEnd) :=
  ls.flatMap fun l => (l.ends.filter fun e => e.joint == .rodEnd || e.joint == .sphericalBearing).map fun e => (l.id, e)

/-- In double shear, or captured by a head or washer larger than the housing's inside diameter. -/
def Captured (e : LinkEnd) : Prop :=
  e.mounting = .doubleShear ∨ (e.mounting = .singleShear ∧ ∃ o ∈ e.captureOdMm, ∃ h ∈ e.housingIdMm, h < o)
def NotCaptured (e : LinkEnd) : Prop := e.mounting = .singleShear ∧ ∃ o ∈ e.captureOdMm, ∃ h ∈ e.housingIdMm, o ≤ h
instance (e : LinkEnd) : Decidable (Captured e) := by
  unfold Captured; rcases e.captureOdMm <;> rcases e.housingIdMm <;> simp <;> infer_instance
instance (e : LinkEnd) : Decidable (NotCaptured e) := by
  unfold NotCaptured; rcases e.captureOdMm <;> rcases e.housingIdMm <;> simp <;> infer_instance

def mountingStr : JointMounting → String
  | .doubleShear => "double shear" | .singleShear => "single shear" | .other => "other"

def L_V_3_1_5 : CheckEntry where
  id := "V.3.1.5"
  statement := "every rod end and spherical bearing of the listed suspension and steering links (both must be listed) is in " ++
    "double shear, or captured by a head or washer of larger outside diameter (captureOdMm) than its housing's inside " ++
    "diameter (housingIdMm); joints not listed as link ends, such as damper eyes, need evidence"
  decide d := (onRows (sphericals (linksFor d .suspension)) fun e => propTri (Captured e.2) (NotCaptured e.2)).and
    (onRows (sphericals (linksFor d .steering)) fun e => propTri (Captured e.2) (NotCaptured e.2))
  explain d := [PartUse.suspension, .steering].flatMap fun u =>
    rowFindings (if u == .suspension then "suspension links" else "steering links") (sphericals (linksFor d u)) fun e =>
      { subject := e.1, verdict := propTri (Captured e.2) (NotCaptured e.2), detail := mountingStr e.2.mounting }

def rodEnds (d : Design) : List (String × LinkEnd) := (sphericals (sys d).links).filter fun e => e.2.joint == .rodEnd

def L_T_8_4 : CheckEntry where
  id := "T.8.4"
  statement := "every rod end of every listed link is declared with a jam nut (declared without: fails); the fitted nuts need evidence"
  decide d := onRows (rodEnds d) fun e => propTri (e.2.jamNut = some true) (e.2.jamNut = some false)
  explain d := ((rodEnds d).filter fun e => e.2.jamNut != some true).map fun e =>
    { subject := e.1, verdict := propTri (e.2.jamNut = some true) (e.2.jamNut = some false), detail := "no jam nut declared" }

def fastenerChecks : List CheckEntry := [
  L_T_8_2_1, L_T_8_2_2, L_T_8_2_3, L_T_8_2_4, L_T_8_2_5, L_T_8_3_1, L_T_8_3_3, L_T_8_4, L_V_3_1_4, L_V_3_1_5, L_V_3_2_8,
  L_T_3_1_10, L_IC_6_1_2_d, S_T_5_2_9, L_T_2_4_3_a, L_T_2_4_3_b, L_T_2_4_3_c, L_T_2_4_3_d, L_T_2_4_4_a, L_T_2_4_4_b,
  L_T_2_4_4_c, L_T_2_5_8, L_T_2_6_4, L_T_2_7_5, L_F_5_4_1, L_F_5_4_2, L_F_5_4_3]

end Fsae
